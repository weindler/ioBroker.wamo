'use strict';

/*
 * Created with @iobroker/create-adapter v2.1.0
 */

// The adapter-core module gives you access to the core ioBroker functions
// you need to create an adapter
const utils = require('@iobroker/adapter-core');
const http = require('http');
const axios = require('axios').default;
const schedule = require('node-schedule');
const { AsyncLocalStorage } = require('async_hooks');
const adapterName = require('./package.json').name.split('.').pop();
// const { info } = require('console');
// const { default: axios } = require('axios');
// const { join } = require('path');
// const { nextTick } = require('process');
// const { stringify } = require('querystring');
// const { networkInterfaces } = require('os');

// my own modules
const {
	adapterChannels,
	calculatedStates,
	StatisticStates,
	DeviceParameters,
	initStates,
	alarmPeriod,
	shortPeriod,
	longPeriode,
	sensorPresence
} = require('./lib/device-parameters');

const {
	channelsRootNameFS,
	AdapterChannelsFS,
	DeviceParametersFS
} = require('./lib/device-parametersFS');

/* cron definitions for the varius cron timers.
(cron timers are for statistik data collection) */
const cron_Year = '0 0 1 1 *';
const cron_Month = '0 0 1 * *';
const cron_Week = '0 0 * * 1';
const cron_Day = '0 0 * * *';
const corn_FloorSensor_short = '*/15 * * * * *'; // Every 15 Seconds
const corn_FloorSensor_long = '*/2 * * * *'; // Every 2 minutes

const FloorSenso1_LoopTimeout = 5;
const FloorSenso2_LoopTimeout = 5;
const FloorSenso3_LoopTimeout = 5;
const FloorSenso4_LoopTimeout = 5;

const Parameter_FACTORY_Mode = 'ADM/(2)f';
const Parameter_SERVICE_Mode = 'ADM/(1)';
const Parameter_Clear_SERVICE_FACTORY_Mode = 'ADM';
const DEVICE_HTTP_MIN_GAP_MS = 300;
const DEVICE_COOLDOWN_MS = 60000;

/** Commands that must reach the device immediately: they jump the queue and ignore the communication cooldown. */
const PRIORITY_WRITE_IDS = new Set(['AB']);
/** Without water flow the short timer only reads the flow (one cheap request) and does the full read every n-th tick. */
const SHORT_IDLE_FULL_EVERY_TICKS = 5;
/** After the last flow keep full readings for this time so the final volume is captured. */
const FLOW_AFTER_RUN_MS = 2 * 60 * 1000;
/** Conductivity (and the hardness derived from it) is applied from get/ALL only once per day. */
const CND_APPLY_INTERVAL_MS = 24 * 60 * 60 * 1000;

/** Historien/Listen und Pairing nicht über get/ALL erzwingen. */
const GETALL_SKIP_APPLY_IDS = new Set(['WFL', 'STH', 'ALH', 'PAH', 'BUP', 'FSA']);
const GETALL_SENSOR_FLAG_IDS = ['PSD', 'CSD', 'TSD'];
const GETALL_PROFILE_ID_RE = /^(PA|PN|PV|PT|PF|PM|PR|PB|PW)[1-8]$/;
const ALARM_LIVE_IDS = ['ALA', 'VLV', 'AB'];

// Values for further calculations
let _WaterTemperature = 0;
let _WaterPressure = 0;
let _WaterConductivity = 0;
let _WaterConductivity_EC25 = 0;

//Reference to my own adapter
let myAdapter;

// Variable for Timer IDs
let alarm_Intervall_ID;
let short_Intervall_ID;
let long_Intervall_ID;
let very_long_Intervall_ID;
let delay_Timer_ID;
let delay_reconnection;
let timeout_axios_request;

let sensor_temperature_present = false;
let sensor_pressure_present = false;
let sensor_conductivity_present = false;

let valuesInfoMessages = true;
let moreMessages = false;
let hideTriggerMessages = false;
let apiResponseInfoMessages = false;
let allow_SERVICE_and_FACTORY_changes = false;

let interfaceBusy;
let interfaceBusyCounter = 0;
const interfaceBusyMaxBeforeReaset = 10;
let SystemLanguage;
let MainValveJammProtection_running = false;
let alarm_poll_running = false;
let short_poll_running = false;
let long_poll_running = false;
let very_long_poll_running = false;

const NetworkDevices = {
	LeakageDevice_responding: false,
	FS_1_responding: false,
	FS_2_responding: false,
	FS_3_responding: false,
	FS_4_responding: false
};

class wamo extends utils.Adapter {

	/**
	 * @param {Partial<utils.AdapterOptions>} [options={}]
	 */
	constructor(options) {
		super({
			...options,
			name: String(adapterName),
		});

		// Axios Clients
		this.syrApiClient = null;
		this.syrSaveFloor1APIClient = null;
		this.syrSaveFloor2APIClient = null;
		this.syrSaveFloor3APIClient = null;
		this.syrSaveFloor4APIClient = null;

		// Serialisation of WAMO main-device HTTP (not used for Floor Sensors)
		this._deviceJobChain = Promise.resolve();
		this._jobQueue = [];
		this._jobRunning = false;
		this._lastFlow = null;
		this._lastFlowActiveAt = 0;
		this._shortIdleTicks = 0;
		this._cndLastApplied = 0;
		this._pendingClearAdm = false;
		this._deviceJobStorage = new AsyncLocalStorage();
		this._deviceLastHttpAt = 0;
		this._userSnapshot = null;
		this._factorySnapshot = null;
		this._dpById = null;
		this._deviceCooldownUntil = 0;
		this._deviceRecoveryActive = false;
		this._deviceRecoveryProbeRunning = false;
		this._deviceRecoveryTimerId = null;
		this._isUnloading = false;

		// test
		this.on('ready', this.onReady.bind(this));
		this.on('stateChange', this.onStateChange.bind(this));
		// this.on('objectChange', this.onObjectChange.bind(this));
		// this.on('message', this.onMessage.bind(this));
		this.on('unload', this.onUnload.bind(this));
	}

	/**
	 * Is called when databases are connected and adapter received configuration.
	 */
	async onReady() {

		// avoide unused var
		if(_WaterTemperature === null){_WaterTemperature = 0;}
		if(_WaterPressure === null){_WaterPressure = 0;}
		if(_WaterConductivity === null){_WaterConductivity = 0;}
		if(_WaterConductivity_EC25 === null){_WaterConductivity_EC25 = 0;}

		// The adapters config (in the instance object everything under the attribute "native") is accessible via
		// this.config:
		moreMessages = this.config.moremessages;
		hideTriggerMessages = this.config.hidetriggerinfomessages;
		apiResponseInfoMessages = this.config.apiresponsemessages;
		valuesInfoMessages = this.config.valueinfomessages;
		delay_reconnection = this.config.reconnectingdelaytime;
		timeout_axios_request = this.config.requesttimeout;
		allow_SERVICE_and_FACTORY_changes = this.config.allow_service_and_factory_changes;
		this.log.debug('config Device IP: ' + String(this.config.device_ip));
		this.log.debug('config Device Port: ' + String(this.config.device_port));
		this.log.debug('More log messages: ' + String(this.config.moremessages));
		this.log.debug('show API response messages: ' + String(this.config.apiresponsemessages));
		this.log.debug('show value messages from device: ' + String(this.config.valueinfomessages));
		this.log.debug('Reconnection time after lost connection to the device is ' + String(this.config.reconnectingdelaytime) + ' seconds');
		this.log.debug('Timeout for axios requests is ' + String(this.config.requesttimeout) + ' seconds');
		this.log.debug('Main valve jam Protection: ' + String(this.config.regularmainvalvemovement));
		this.log.debug('Cron settings main valve jam protection ' + String(this.config.regularemovementcron));

		//=================================================================================================
		// getting system language
		//=================================================================================================
		try {
			const systemSettings = await this.getForeignObjectAsync('system.config');
			if (systemSettings != null) {
				SystemLanguage = String(systemSettings.common.language);
				this.log.debug('System language is ' + String(systemSettings.common.language));
			}
			else {
				// we set language to default english
				SystemLanguage = String('en');
				this.log.error('systemSettings objekt is null');
			}
		} catch (err) {
			// we set language to default; english
			SystemLanguage = String('en');
			this.log.error('ERROR getting system config: ' + err);
		}

		//=================================================================================================
		//===  Create the "Device" object and all channel objects										===
		//=================================================================================================
		try {
			if (this.config.device_ip != '0.0.0.0' && this.config.device_ip != ''){
				await this.initDevicesAndChanels();
			}
			else{
				this.log.warn('No "Leakage Protection Device" configured!');
			}
		} catch (err) {
			this.log.error('Error initStatesAndChanels: ' + err);
		}

		//=================================================================================================
		//===  Create the "Floorsensor.X" object and all channel objects								===
		//=================================================================================================

		try {
			if (this.config.safefloor_1_ip != '0.0.0.0' && this.config.safefloor_1_ip != '') {
				await this.initFloorsensorAndChanels(1);
			}
			if (this.config.safefloor_2_ip != '0.0.0.0' && this.config.safefloor_2_ip != '') {
				await this.initFloorsensorAndChanels(2);
			}
			if (this.config.safefloor_3_ip != '0.0.0.0' && this.config.safefloor_3_ip != '') {
				await this.initFloorsensorAndChanels(3);
			}
			if (this.config.safefloor_4_ip != '0.0.0.0' && this.config.safefloor_4_ip != '') {
				await this.initFloorsensorAndChanels(4);
			}
		} catch (err) {
			this.log.error('Error initFloorsensorAndChanels: ' + err);
		}

		//=================================================================================================
		//===  Create All state Objects in order to avoid later use of "setObjectNotExistsAsync"		===
		//=================================================================================================
		try {
			if (this.config.device_ip != '0.0.0.0' && this.config.device_ip != ''){
				await this.createAlloObjects();
			}
		} catch (err) {
			this.log.error('Error createAlloObjects: ' + err);
		}

		//=================================================================================================================
		//===  Create All state Objects for Floor Sensors in order to avoid later use of "setObjectNotExistsAsync"		===
		//=================================================================================================================
		try {
			if (this.config.safefloor_1_ip != '0.0.0.0' && this.config.safefloor_1_ip != '') {
				await this.createAlloFloorsensorObjects(1);
			}
			if (this.config.safefloor_2_ip != '0.0.0.0' && this.config.safefloor_2_ip != '') {
				await this.createAlloFloorsensorObjects(2);
			}
			if (this.config.safefloor_3_ip != '0.0.0.0' && this.config.safefloor_3_ip != '') {
				await this.createAlloFloorsensorObjects(3);
			}
			if (this.config.safefloor_4_ip != '0.0.0.0' && this.config.safefloor_4_ip != '') {
				await this.createAlloFloorsensorObjects(4);
			}
		} catch (err) {
			this.log.error('Error createAlloFloorsensorObjects: ' + err);
		}

		//=================================================================================================
		//===  Initialise additional runtime states														===
		//=================================================================================================
		if (this.config.device_ip != '0.0.0.0' && this.config.device_ip != '') {
			// Jam protection running Flag
			this.setStateAsync(DeviceParameters.JPR.statePath + '.' + DeviceParameters.JPR.id, { val: false, ack: true });
			// Jam protection activated
			this.setStateAsync(DeviceParameters.JPE.statePath + '.' + DeviceParameters.JPE.id, { val: this.config.regularmainvalvemovement, ack: true });
			// Jam protection Cron Timing
			this.setStateAsync(DeviceParameters.JPT.statePath + '.' + DeviceParameters.JPT.id, { val: this.config.regularemovementcron, ack: true });
		}
		//=================================================================================================
		// Initialize Axios Client (this client will be used to communicate with the device)			===
		//=================================================================================================
		if (this.config.device_ip != '0.0.0.0' && this.config.device_ip != '') {
			this.syrApiClient = axios.create({
				baseURL: `http://${this.config.device_ip}:${this.config.device_port}/safe-tec/`,
				timeout: timeout_axios_request * 1000,
				responseType: 'json',
				responseEncoding: 'utf8',
				httpAgent: new http.Agent({
					keepAlive: true,
					maxSockets: 1
				})
			});
		}

		//=====================================================================================================================
		// Initialize Axios Client for SafeFloor Units (this client will be used to communicate with the SafeFloor units)	===
		//=====================================================================================================================
		if (this.config.safefloor_1_ip != '0.0.0.0' && this.config.safefloor_1_ip != '') {
			this.log.info('SafeFloor Connect Unit 1 IP-Address: ' + String(this.config.safefloor_1_ip) + ':' + String(this.config.device_port));
			this.syrSaveFloor1APIClient = axios.create({
				baseURL: `http://${this.config.safefloor_1_ip}:${this.config.device_port}/floorsensor/`,
				timeout: FloorSenso1_LoopTimeout * 1000,
				responseType: 'json',
				responseEncoding: 'utf8',
				httpAgent: new http.Agent({
					keepAlive: true
				})
			});
			this.log.debug('SafeFloor Connect Unit 1 baseURL: ' + String(this.syrSaveFloor1APIClient.defaults.baseURL));
		}
		if (this.config.safefloor_2_ip != '0.0.0.0' && this.config.safefloor_2_ip != '') {
			this.log.info('SafeFloor Connect Unit 2 IP-Address: ' + String(this.config.safefloor_2_ip) + ':' + String(this.config.device_port));
			this.syrSaveFloor2APIClient = axios.create({
				baseURL: `http://${this.config.safefloor_2_ip}:${this.config.device_port}/floorsensor/`,
				timeout: FloorSenso2_LoopTimeout * 1000,
				responseType: 'json',
				responseEncoding: 'utf8',
				httpAgent: new http.Agent({
					keepAlive: true
				})
			});
			this.log.debug('SafeFloor Connect Unit 2 baseURL: ' + String(this.syrSaveFloor2APIClient.defaults.baseURL));
		}
		if (this.config.safefloor_3_ip != '0.0.0.0' && this.config.safefloor_3_ip != '') {
			this.log.info('SafeFloor Connect Unit 3 IP-Address: ' + String(this.config.safefloor_3_ip) + ':' + String(this.config.device_port));
			this.syrSaveFloor3APIClient = axios.create({
				baseURL: `http://${this.config.safefloor_3_ip}:${this.config.device_port}/floorsensor/`,
				timeout: FloorSenso3_LoopTimeout * 1000,
				responseType: 'json',
				responseEncoding: 'utf8',
				httpAgent: new http.Agent({
					keepAlive: true
				})
			});
			this.log.debug('SafeFloor Connect Unit 3 baseURL: ' + String(this.syrSaveFloor3APIClient.defaults.baseURL));
		}
		if (this.config.safefloor_4_ip != '0.0.0.0' && this.config.safefloor_4_ip != '') {
			this.log.info('SafeFloor Connect Unit 4 IP-Address: ' + String(this.config.safefloor_4_ip) + ':' + String(this.config.device_port));
			this.syrSaveFloor4APIClient = axios.create({
				baseURL: `http://${this.config.safefloor_4_ip}:${this.config.device_port}/floorsensor/`,
				timeout: FloorSenso4_LoopTimeout * 1000,
				responseType: 'json',
				responseEncoding: 'utf8',
				httpAgent: new http.Agent({
					keepAlive: true
				})
			});
			this.log.debug('SafeFloor Connect Unit 4 baseURL: ' + String(this.syrSaveFloor4APIClient.defaults.baseURL));
		}
		//=================================================================================================
		// Test if device is responding																	===
		//=================================================================================================
		if (this.syrApiClient != null) {
			try {
				while (!await this.devicePing()) {
					this.log.warn('waiting till device becomes available again ...');
					if (this._deviceRecoveryActive) {
						await this._waitForDeviceRecovery();
						break;
					}
				}
				this.log.info('Leakage protection device is present at: ' + String(this.config.device_ip) + ':' + String(this.config.device_port));
			}
			catch (err) {
				this.log.error(err);
				return;
			}
		}
		//=================================================================================================
		//===  USER + FACTORY get/ALL snapshots (Sensor, Init, Profile)								===
		//=================================================================================================
		if (this.syrApiClient != null) {
			let userSnap = null;
			let factorySnap = null;
			try {
				userSnap = await this.getUserSnapshot();
			} catch (err) {
				this.log.error('startup USER get/ALL: ' + err);
			}

			try {
				await this._ensureSensorPresence(userSnap && userSnap.data);
				await this.delay(3000);
				await this.createSensorSpecificObjects();
			} catch (err) {
				this.log.error('startup sensor presence: ' + err);
			}

			if (userSnap && userSnap.data) {
				try {
					await this.applyGetAllSnapshot(userSnap.data, { includeProfiles: true });
				} catch (err) {
					this.log.error('startup apply USER snapshot: ' + err);
				}
			}

			try {
				factorySnap = await this.getFactorySnapshot();
				await this.applyGetAllSnapshot(factorySnap.data, { includeProfiles: true });
			} catch (err) {
				this.log.error('startup FACTORY get/ALL: ' + err);
			}

			try {
				const remainingInit = this._paramsMissingFromSnapshots(
					initStates,
					userSnap && userSnap.data,
					factorySnap && factorySnap.data,
				);
				if (remainingInit.length > 0) {
					this.log.info('startup individual reads after snapshots: ' + remainingInit.map((p) => p.id).join(', '));
					await this.getData(remainingInit);
				}
			} catch (err) {
				this.log.error('startup remaining init reads: ' + err);
			}

			try {
				if (
					!this._snapshotHasUsableProfiles(userSnap && userSnap.data) &&
					!this._snapshotHasUsableProfiles(factorySnap && factorySnap.data)
				) {
					this.log.info('startup profile fallback: no usable profile keys in snapshots');
					await this.getDeviceProfilesData();
				}
			} catch (err) {
				this.log.error('startup profile fallback: ' + err);
			}
		}
		//=================================================================
		// update state: German hardnes calculation factor from settings
		//=================================================================
		if (this.syrApiClient != null) {
			await this.updateHardnesFactorObject();
		}
		//=========================
		//===  Timer starten	===
		//=========================
		try {
			await this.timerStarts();
		} catch (err) {
			this.log.error('Timer start error ... exit '  + err);
			return;
		}
		/*
		For every state in the system there has to be also an object of type state
		Here a simple template for a boolean variable named "testVariable"
		Because every adapter instance uses its own unique namespace variable names can't collide with other adapters variables
		*//*
		await this.setObjectNotExistsAsync('testVariable', {
			type: 'state',
			common: {
				name: 'testVariable',
				type: 'boolean',
				role: 'indicator',
				read: true,
				write: true,
			},
			native: {},
		});
		*/

		//==========================================
		//=== Subscribe to user changable states ===
		//==========================================
		if (this.syrApiClient != null) {
			this.subscribeStates(DeviceParameters.CLP.statePath + '.' + DeviceParameters.CLP.id);	// [CLP] Cluster Profile
			this.subscribeStates(DeviceParameters.CNF.statePath + '.' + DeviceParameters.CNF.id);	// [CNF] Conductivity factor
			this.subscribeStates(DeviceParameters.CNL.statePath + '.' + DeviceParameters.CNL.id);	// [CNL] Conductivity limit
			this.subscribeStates(DeviceParameters.DTT.statePath + '.' + DeviceParameters.DTT.id);	// [DTT] Micro-Leakage-Test start time
			this.subscribeStates(DeviceParameters.HTD.statePath + '.' + DeviceParameters.HTD.id);	// [HTD] Disable HTTPS connection (only MQTT)
			this.subscribeStates(DeviceParameters.MQT.statePath + '.' + DeviceParameters.MQT.id);	// [MQT] MQTT connection type
			this.subscribeStates(DeviceParameters.T2.statePath + '.' + DeviceParameters.T2.id);		// [T2] Max flow leakage time
			this.subscribeStates(DeviceParameters.UNI.statePath + '.' + DeviceParameters.UNI.id);	// [UNI] units
			this.subscribeStates(DeviceParameters.AB.statePath + '.' + DeviceParameters.AB.id);		// [AB] Shutoff valve
			this.subscribeStates(DeviceParameters.BPB.statePath + '.' + DeviceParameters.BPB.id);	// [BPB] Enable profile changes by button (0 = blocked, 1 = possible)
			this.subscribeStates(DeviceParameters.BSA.statePath + '.' + DeviceParameters.BSA.id);	// [BSE] Floor sensor
			this.subscribeStates(DeviceParameters.BUZ.statePath + '.' + DeviceParameters.BUZ.id);	// [BUZ] Buzzer on alarm
			this.subscribeStates(DeviceParameters.DMA.statePath + '.' + DeviceParameters.DMA.id);	// [BUZ] Buzzer on alarm
			this.subscribeStates(DeviceParameters.DRP.statePath + '.' + DeviceParameters.DRP.id);	// [DRP] Micro-Leakage-Test period
			this.subscribeStates(DeviceParameters.IDS.statePath + '.' + DeviceParameters.IDS.id);	// [IDS] Daylight saving time
			this.subscribeStates(DeviceParameters.LNG.statePath + '.' + DeviceParameters.LNG.id);	// [LNG] Language
			this.subscribeStates(DeviceParameters.TMP.statePath + '.' + DeviceParameters.TMP.id);	// [TMP] temporary protection deactivation
			this.subscribeStates(DeviceParameters.LWT.statePath + '.' + DeviceParameters.LWT.id);	// [LWT] Leakage notification (warning) threshold
			this.subscribeStates(DeviceParameters.PRF.statePath + '.' + DeviceParameters.PRF.id);	// [PRF] Selected profile
			this.subscribeStates(DeviceParameters.SMF.statePath + '.' + DeviceParameters.SMF.id);	// [SMF] Self learning minimum flow
			this.subscribeStates(DeviceParameters.FSA.statePath + '.' + DeviceParameters.FSA.id);	// [FSA] Add (Pair) Floorsensor
			this.subscribeStates(DeviceParameters.WFC.statePath + '.' + DeviceParameters.WFC.id);	// [WFC] WiFi connect (SSID)
			this.subscribeStates(DeviceParameters.WFK.statePath + '.' + DeviceParameters.WFK.id);	// [WFK] WiFi key
			this.subscribeStates(adapterChannels.DevicePofiles.path + '.*'); // ALL profile states

			// only adopt SERVICE and FACTORY events if enabled in adapter Options
			if(allow_SERVICE_and_FACTORY_changes){
				this.log.info('SERVICE and FACTORY changes are enabled!');
				this.subscribeStates(DeviceParameters.MSC.statePath + '.' + DeviceParameters.MSC.id);	// [MSC] MQTT reconnect time
				this.subscribeStates(DeviceParameters.MRT.statePath + '.' + DeviceParameters.MRT.id);	// [MRT] Maintenance (Husty) server connection
				this.subscribeStates(DeviceParameters.DTC.statePath + '.' + DeviceParameters.DTC.id);	// [DTC] MLT verification cycles
				this.subscribeStates(DeviceParameters.DST.statePath + '.' + DeviceParameters.DST.id);	// [DST] MLT test time NOPULS
				this.subscribeStates(DeviceParameters.DPL.statePath + '.' + DeviceParameters.DPL.id);	// [DPL] MLT pulses
				this.subscribeStates(DeviceParameters.DOM.statePath + '.' + DeviceParameters.DOM.id);	// [DOM] MLT test time open
				this.subscribeStates(DeviceParameters.DKI.statePath + '.' + DeviceParameters.DKI.id);	// [DKI] Safe-Tec device kind ID
				this.subscribeStates(DeviceParameters.WNS.statePath + '.' + DeviceParameters.WNS.id);	// [WNS] WiFi AP disabled
				this.subscribeStates(DeviceParameters.TYP.statePath + '.' + DeviceParameters.TYP.id);	// [TYP] Safe-Tec type
				this.subscribeStates(DeviceParameters.TTM.statePath + '.' + DeviceParameters.TTM.id);	// [TTM] Turbine no pulse max. time
				this.subscribeStates(DeviceParameters.BFT.statePath + '.' + DeviceParameters.BFT.id);	// [BFT] Button filter threshold
				this.subscribeStates(DeviceParameters.BPT.statePath + '.' + DeviceParameters.BPT.id);	// [BPT] Button proximity threshold
				this.subscribeStates(DeviceParameters.DBD.statePath + '.' + DeviceParameters.DBD.id);	// [DBD] MLT pressure drop
				this.subscribeStates(DeviceParameters.DBT.statePath + '.' + DeviceParameters.DBT.id);	// [DBT] MLT pressure drop time
				this.subscribeStates(DeviceParameters.DCM.statePath + '.' + DeviceParameters.DCM.id);	// [DCM] MLT test time close
				this.subscribeStates(DeviceParameters.RST.statePath + '.' + DeviceParameters.RST.id);	// [RST] System Restart
				this.subscribeStates(DeviceParameters.DEX.statePath + '.' + DeviceParameters.DEX.id);	// [DEX] Micro-Leakage-Test start
				this.subscribeStates(DeviceParameters.SRO.statePath + '.' + DeviceParameters.SRO.id);	// [SRO] Screen Rotation
				this.subscribeStates(DeviceParameters.CSD.statePath + '.' + DeviceParameters.CSD.id);	// [CSD] Deactivate conductivity sensor
				this.subscribeStates(DeviceParameters.TSD.statePath + '.' + DeviceParameters.TSD.id);	// [TSD] Deactivate temperature sensor
				this.subscribeStates(DeviceParameters.PSD.statePath + '.' + DeviceParameters.PSD.id);	// [PSD] Deactivate pressure sensor
				this.subscribeStates(DeviceParameters.APT.statePath + '.' + DeviceParameters.APT.id);	// [APT] WiFi AP timeout
				this.subscribeStates(DeviceParameters.ALD.statePath + '.' + DeviceParameters.ALD.id);	// [ALD] Alarm duration (signaling time)
				this.subscribeStates(DeviceParameters.SLO.statePath + '.' + DeviceParameters.SLO.id);	// [SLO] Self learning offset
				this.subscribeStates(DeviceParameters.SLP.statePath + '.' + DeviceParameters.SLP.id);	// [SLP] Self learning phase
				this.subscribeStates(DeviceParameters.SOF.statePath + '.' + DeviceParameters.SOF.id);	// [SOF] Self learning offset flow
				this.subscribeStates(DeviceParameters.UPG.statePath + '.' + DeviceParameters.UPG.id);	// [UPG] Firmware upgrade
				this.subscribeStates(DeviceParameters.P71.statePath + '.' + DeviceParameters.P71.id);	// [71] LS deactivated
				this.subscribeStates(DeviceParameters.TMZ.statePath + '.' + DeviceParameters.TMZ.id);	// [TMZ] Time zone
				this.subscribeStates(DeviceParameters.CLRALA.statePath + '.' + DeviceParameters.CLRALA.id);	// [CLRALA] Clear current alarm
			}
		}
		if(this.syrSaveFloor1APIClient != null)
		{
			this.subscribeStates(DeviceParametersFS.SLP.statePath.replace('.X.', '.1.')  + '.' + DeviceParametersFS.SLP.id); // Floor Sensor 1 [SLP] Send device to sleep
			this.subscribeStates(DeviceParametersFS.ADM2f.statePath.replace('.X.', '.1.')  + '.' + DeviceParametersFS.ADM2f.id); // Floor Sensor 1 [ADM(2)f] Set device ADMIN mode
		}
		if(this.syrSaveFloor2APIClient != null)
		{
			this.subscribeStates(DeviceParametersFS.SLP.statePath.replace('.X.', '.2.')  + '.' + DeviceParametersFS.SLP.id); // Floor Sensor 2 [SLP] Send device to sleep
			this.subscribeStates(DeviceParametersFS.ADM2f.statePath.replace('.X.', '.2.')  + '.' + DeviceParametersFS.ADM2f.id); // Floor Sensor 2 [ADM(2)f] Set device ADMIN mode
		}
		if(this.syrSaveFloor3APIClient != null)
		{
			this.subscribeStates(DeviceParametersFS.SLP.statePath.replace('.X.', '.3.')  + '.' + DeviceParametersFS.SLP.id); // Floor Sensor 3 [SLP] Send device to sleep
			this.subscribeStates(DeviceParametersFS.ADM2f.statePath.replace('.X.', '.3.')  + '.' + DeviceParametersFS.ADM2f.id); // Floor Sensor 3 [ADM(2)f] Set device ADMIN mode
		}
		if(this.syrSaveFloor4APIClient != null)
		{
			this.subscribeStates(DeviceParametersFS.SLP.statePath.replace('.X.', '.4.')  + '.' + DeviceParametersFS.SLP.id); // Floor Sensor 4 [SLP] Send device to sleep
			this.subscribeStates(DeviceParametersFS.ADM2f.statePath.replace('.X.', '.4.')  + '.' + DeviceParametersFS.ADM2f.id); // Floor Sensor 4 [ADM(2)f] Set device ADMIN mode
		}


		// reference to Adapter
		myAdapter = this;

		this.log.info('wamo adapter is running');
	}

	/**
	 * Is called when adapter shuts down - callback has to be called under any circumstances!
	 * @param {() => void} callback
	 */
	onUnload(callback) {
		this.log.debug('[onUnload(callback)] was hit');
		this._isUnloading = true;
		try {
			schedule.gracefulShutdown();
		} catch (err) {
			this.log.error('Error disabeling cron jobs' + err);
		}

		try {
			// clear all intervals
			if(alarm_Intervall_ID != null){try { clearInterval(alarm_Intervall_ID); } catch (err) { this.log.error('ERRRO clerring [Alarm Timer] interval ' + err);}}
			if(short_Intervall_ID != null){try { clearInterval(short_Intervall_ID); } catch (err) { this.log.error('ERRRO clerring [Short Timer] interval ' + err);}}
			if(long_Intervall_ID != null){try { clearInterval(long_Intervall_ID); } catch (err) { this.log.error('ERRRO clerring [Long Timer] interval ' + err);}}
			if(very_long_Intervall_ID != null){try { clearInterval(very_long_Intervall_ID); } catch (err) { this.log.error('ERRRO clerring [Very Long Timer] interval ' + err);}}

			if(delay_Timer_ID != null){try { clearTimeout(delay_Timer_ID); } catch (err) { this.log.error('ERRRO clerring [Delay Timeout] interval ' + err);}}
			if (this._deviceRecoveryTimerId != null) {
				try { this.clearTimeout(this._deviceRecoveryTimerId); } catch (err) { this.log.error('ERROR clearing [Recovery Timeout] ' + err); }
				this._deviceRecoveryTimerId = null;
			}

			callback();
		} catch (e) {
			this.log.error(e);
			callback();
		}
	}

	/**
	 * Is called if a subscribed state changes
	 * @param {string} id
	 * @param {ioBroker.State | null | undefined} state
	 */
	async onStateChange(id, state) {
		try {
			if (state) {
				this.log.debug('async onStateChange(id, state) -> if (state) hit -> id: ' + String(id) + ' state.val: ' + String(state.val) + ' state.ack: ' + String(state.ack));
				const statePrefix = this.name + '.' + String(this.instance) + '.';
				// The state was changed
				//============================================================================
				// SRO Screen Rotation
				//============================================================================
				if ((id == statePrefix + DeviceParameters.SRO.statePath + '.' + DeviceParameters.SRO.id) && state.ack == false) {
					switch (state.val) {
						case 0:
						case 90:
						case 180:
						case 270:
							try {
								await this.set_DevieParameter(DeviceParameters.SRO, String(state.val));
								this.log.info('User changed [SRO] Screen rotation to ' + String(state.val) + '°');
							}
							catch (err) {
								this.log.warn('onStateChange(id, state) -> await this.set_DevieParameter(DeviceParameters.SRO ... ERROR: ' + err);
							}
							break;
						default:
							this.log.error('Screen rotation value of ' + String(state.val) + '° is not a valid angle!');
							break;
					}
				}
				//============================================================================
				// ALD Alarm duration (signaling time)
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.ALD.statePath + '.' + DeviceParameters.ALD.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.ALD.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.ALD.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.ALD, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.ALD.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.ALD.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [ALD]: ' + err.message);
						}
					}
				}
				//============================================================================
				// BFT Button filter threshold
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.BFT.statePath + '.' + DeviceParameters.BFT.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.BFT.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.BFT.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.BFT, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.BFT.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.BFT.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [BFT]: ' + err.message);
						}
					}
				}
				//============================================================================
				// BPT Button proximity threshold
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.BPT.statePath + '.' + DeviceParameters.BPT.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.BPT.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.BPT.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.BPT, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.BPT.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.BPT.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [BPT]: ' + err.message);
						}
					}
				}
				//============================================================================
				// CLP Cluster profile
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.CLP.statePath + '.' + DeviceParameters.CLP.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.CLP.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.CLP.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.CLP, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.CLP.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.CLP.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [CLP]: ' + err.message);
						}
					}
				}
				//============================================================================
				// CNF Conductivity factor
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.CNF.statePath + '.' + DeviceParameters.CNF.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.CNF.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.CNF.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.CNF, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.CNF.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.CNF.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [CNF]: ' + err.message);
						}
					}
				}
				//============================================================================
				// CNL Conductivity limit
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.CNL.statePath + '.' + DeviceParameters.CNL.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.CNL.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.CNL.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.CNL, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.CNL.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.CNL.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [CNL]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DBD MLT pressure drop
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DBD.statePath + '.' + DeviceParameters.DBD.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DBD.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DBD.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DBD, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DBD.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DBD.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DBD]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DBT MLT pressure drop time
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DBT.statePath + '.' + DeviceParameters.DBT.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DBT.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DBT.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DBT, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DBT.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DBT.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DBT]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DCM MLT test time close
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DCM.statePath + '.' + DeviceParameters.DCM.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DCM.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DCM.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DCM, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DCM.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DCM.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DCM]: ' + err.message);
						}
					}
				}
				//============================================================================
				// TTM Turbine no pulse max. time
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.TTM.statePath + '.' + DeviceParameters.TTM.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.TTM.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.TTM.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.TTM, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.TTM.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.TTM.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [TTM]: ' + err.message);
						}
					}
				}
				//============================================================================
				// TMZ Time zone
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.TMZ.statePath + '.' + DeviceParameters.TMZ.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.TMZ.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.TMZ.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.TMZ, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.TMZ.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.TMZ.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [TMZ]: ' + err.message);
						}
					}
				}
				//============================================================================
				// WFC WiFi connect (SSID)
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.WFC.statePath + '.' + DeviceParameters.WFC.id) && (state.ack == false)) {
					if (state.val != null && String(state.val).length > 0 && String(state.val).length <= 32) {
						try {
							await this.set_DevieParameter(DeviceParameters.WFC, state.val);
							this.log.info('User changed parameter ' + DeviceParameters.WFC.id + ' to ' + String(state.val));
						} catch (err) {
							this.log.error('ERROR setting [WFC]: ' + err.message);
						}
					}
					else { this.log.error(DeviceParameters.WFC.id + ' new value [' + String(state.val) + '] is out of range! New WiFi name is empty or to longe. Max SSID length is 32 characters!'); }
				}
				//============================================================================
				// WFK WiFi key
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.WFK.statePath + '.' + DeviceParameters.WFK.id) && (state.ack == false)) {
					if (state.val != null && String(state.val).length > 0 && String(state.val).length <= 32) {
						try {
							await this.set_DevieParameter(DeviceParameters.WFK, state.val);
							this.log.info('User changed parameter ' + DeviceParameters.WFK.id + ' (WiFi key)');
						} catch (err) {
							this.log.error('ERROR setting [WFK]: ' + err.message);
						}
						// after transmitting of the WiFi key we have to clear the state object imediatly
						try {
							await this.set_DevieParameter(DeviceParameters.WFK, '');
							this.log.info('WiFi key state object  ' + DeviceParameters.WFK.id + ' cleared');
						} catch (err) {
							this.log.error('ERROR setting [WFK]: ' + err.message);
						}
					}
					else { this.log.error(DeviceParameters.WFK.id + ' new value [' + String(state.val) + '] is out of range! WiFi key is empty, to short or to longe. WIFI key 8-64 characters!'); }
				}
				//============================================================================
				// TYP Safe-Tec type
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.TYP.statePath + '.' + DeviceParameters.TYP.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.TYP.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.TYP.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.TYP, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.TYP.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.TYP.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [TYP]: ' + err.message);
						}
					}
				}
				//============================================================================
				// WNS WiFi AP disabled
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.WNS.statePath + '.' + DeviceParameters.WNS.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.WNS.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.WNS.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.WNS, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.WNS.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.WNS.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [WNS]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DKI Safe-Tec device kind ID
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DKI.statePath + '.' + DeviceParameters.DKI.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DKI.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DKI.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DKI, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DKI.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DKI.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DKI]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DOM MLT test time open
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DOM.statePath + '.' + DeviceParameters.DOM.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DOM.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DOM.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DOM, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DOM.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DOM.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DOM]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DPL MLT pulses
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DPL.statePath + '.' + DeviceParameters.DPL.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DPL.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DPL.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DPL, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DPL.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DPL.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DPL]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DST MLT test time NOPULS
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DST.statePath + '.' + DeviceParameters.DST.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DST.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DST.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DST, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DST.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DST.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DST]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DTC MLT verification cycles
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DTC.statePath + '.' + DeviceParameters.DTC.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DTC.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DTC.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DTC, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DTC.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DTC.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DTC]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DTT Micro-Leakage-Test start time
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DTT.statePath + '.' + DeviceParameters.DTT.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if(String(state.val).length == 5 && String(state.val).substring(2,3) == ':' && !isNaN(parseFloat(String(state.val).substring(0,2)))  && !isNaN(parseFloat(String(state.val).substring(3,5)))){
								await this.set_DevieParameter(DeviceParameters.DTT, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.DTT.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.DTT.id + ' new value [' + String(state.val) + '] is not a valid Time string eg "04:35"!'); }
						} catch (err) {
							this.log.error('ERROR setting [DTT]: ' + err.message);
						}
					}
				}
				//============================================================================
				// HTD Disable HTTPS connection (only MQTT)
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.HTD.statePath + '.' + DeviceParameters.HTD.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.HTD.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.HTD.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.HTD, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.HTD.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.HTD.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [HTD]: ' + err.message);
						}
					}
				}
				//============================================================================
				// MQT MQTT connection type
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.MQT.statePath + '.' + DeviceParameters.MQT.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.MQT.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.MQT.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.MQT, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.MQT.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.MQT.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [MQT]: ' + err.message);
						}
					}
				}
				//============================================================================
				// MRT MQTT reconnect time
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.MRT.statePath + '.' + DeviceParameters.MRT.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.MRT.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.MRT.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.MRT, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.MRT.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.MRT.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [MRT]: ' + err.message);
						}
					}
				}
				//============================================================================
				// MSC Maintenance (Husty) server connection
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.MSC.statePath + '.' + DeviceParameters.MSC.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.MSC.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.MSC.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.MSC, state.val);
								this.log.info('User changed parameter ' + DeviceParameters.MSC.id + ' to ' + String(state.val));
							}
							else { this.log.error(DeviceParameters.MSC.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [MSC]: ' + err.message);
						}
					}
				}
				//============================================================================
				// AB Shutoff valve AB
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.AB.statePath + '.' + DeviceParameters.AB.id) && state.ack == false) {
					switch (state.val) {
						case 1:
						case 2:
							try {
								await this.set_DevieParameter(DeviceParameters.AB, String(state.val));
								if (state.val == 1) {
									this.log.info('Command: [AB] Shutoff valve OPENED');
								}
								else {
									this.log.warn('Command: [AB] Shutoff valve CLOSED');
								}
							}
							catch (err) {
								this.log.warn('onStateChange(id, state) -> await this.set_DevieParameter(DeviceParameters.AB ... ERROR: ' + err);
							}
							break;
						default:
							this.log.error(String(state.val) + ' is not valid for ' + String(DeviceParameters.SRO.id + ' Valid values: 1=open 2=closed'));
							break;
					}
				}
				//============================================================================
				// CLRALA Clear current alarm
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.CLRALA.statePath + '.' + DeviceParameters.CLRALA.id) && state.ack == false) {
					//this.log.warn('[CLRALA] Alarm clearing event hit');
					try {
						// is state value set to true?
						if (state.val) {
							this.log.info('Command: [CLRALA] Alarm clearing and valve reopening');
							await this.clear_Alarm();
							// set the changed state [CLRALA] back to false
							await this.setStateAsync(DeviceParameters.CLRALA.statePath + '.' + DeviceParameters.CLRALA.id, { val: false, ack: true });
						}
					}
					catch (err) {
						this.log.warn('onStateChange(id, state) -> await this.clear_Alarm() ... ERROR: ' + err);
					}
				}
				//============================================================================
				// APT WiFi AP timeout changed
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.APT.statePath + '.' + DeviceParameters.APT.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.APT.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.APT.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.APT, state.val);
								if (moreMessages) { this.log.info(DeviceParameters.APT.id + ' changed to ' + String(state.val));}
							}
							else { this.log.error(DeviceParameters.APT.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [APT]: ' + err.message);
						}
					}
				}
				//============================================================================
				// BPB ButtonProfileChange
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.BPB.statePath + '.' + DeviceParameters.BPB.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.BPB.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.BPB.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.BPB, state.val);
								if (moreMessages) { this.log.info(DeviceParameters.BPB.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.BPB.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [BPB]: ' + err.message);
						}
					}
				}
				//============================================================================
				// BSA Floor Sensor
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.BSA.statePath + '.' + DeviceParameters.BSA.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.BSA.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.BSA.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.BSA, state.val);
								if (moreMessages) { this.log.info(DeviceParameters.BSA.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.BSA.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [BSA]: ' + err.message);
						}
					}
				}
				//============================================================================
				// BUZ Buzzer on alarm
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.BUZ.statePath + '.' + DeviceParameters.BUZ.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.BUZ.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.BUZ.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.BUZ, state.val);
								if (moreMessages) { this.log.info(DeviceParameters.BUZ.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.BUZ.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [BUZ]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DMA Micro-Leakage-Test
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DMA.statePath + '.' + DeviceParameters.DMA.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DMA.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DMA.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DMA, state.val);
								if (moreMessages) { this.log.info(DeviceParameters.DMA.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.DMA.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DMA]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DRP Micro-Leakage-Test period
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DRP.statePath + '.' + DeviceParameters.DRP.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.DRP.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.DRP.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.DRP, state.val);
								if (moreMessages) { this.log.info(DeviceParameters.DRP.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.DRP.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DRP]: ' + err.message);
						}
					}
				}
				//============================================================================
				// IDS Daylight saving time
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.IDS.statePath + '.' + DeviceParameters.IDS.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.IDS.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.IDS.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.IDS, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.IDS.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.IDS.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [IDS]: ' + err.message);
						}
					}
				}
				//============================================================================
				// LNG Language
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.LNG.statePath + '.' + DeviceParameters.LNG.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.LNG.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.LNG.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.LNG, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.LNG.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.LNG.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [LNG]: ' + err.message);
						}
					}
				}
				//============================================================================
				// LWT Leakage notification (warning) threshold
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.LWT.statePath + '.' + DeviceParameters.LWT.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.LWT.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.LWT.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.LWT, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.LWT.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.LWT.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [LWT]: ' + err.message);
						}
					}
				}
				//============================================================================
				// UNI Units
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.UNI.statePath + '.' + DeviceParameters.UNI.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.UNI.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.UNI.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.UNI, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.UNI.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.UNI.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [UNI]: ' + err.message);
						}
					}
				}
				//============================================================================
				// CSD Deactivate conductivity sensor
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.CSD.statePath + '.' + DeviceParameters.CSD.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.CSD.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.CSD.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.CSD, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.CSD.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.CSD.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [CSD]: ' + err.message);
						}
					}
				}
				//============================================================================
				// PSD Deactivate pressure sensor
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.PSD.statePath + '.' + DeviceParameters.PSD.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.PSD.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.PSD.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.PSD, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.PSD.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.PSD.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [PSD]: ' + err.message);
						}
					}
				}
				//============================================================================
				// TSD Deactivate temperature sensor
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.TSD.statePath + '.' + DeviceParameters.TSD.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.TSD.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.TSD.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.TSD, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.TSD.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.TSD.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [TSD]: ' + err.message);
						}
					}
				}
				//============================================================================
				// T2 Max flow leakage time
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.T2.statePath + '.' + DeviceParameters.T2.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.T2.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.T2.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.T2, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.T2.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.T2.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [T2]: ' + err.message);
						}
					}
				}
				//============================================================================
				// SLO Self learning offset
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.SLO.statePath + '.' + DeviceParameters.SLO.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.SLO.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.SLO.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.SLO, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.SLO.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.SLO.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [SLO]: ' + err.message);
						}
					}
				}
				//============================================================================
				// SLP Self learning phase
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.SLP.statePath + '.' + DeviceParameters.SLP.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.SLP.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.SLP.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.SLP, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.SLP.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.SLP.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [SLP]: ' + err.message);
						}
					}
				}
				//============================================================================
				// SMF Self learning minimum flow
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.SMF.statePath + '.' + DeviceParameters.SMF.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.SMF.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.SMF.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.SMF, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.SMF.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.SMF.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [SMF]: ' + err.message);
						}
					}
				}
				//============================================================================
				// SOF Self learning offset flow
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.SOF.statePath + '.' + DeviceParameters.SOF.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.SOF.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.SOF.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.SOF, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.SOF.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.SOF.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [SOF]: ' + err.message);
						}
					}
				}
				//============================================================================
				// 71 LS deactivated
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.P71.statePath + '.' + DeviceParameters.P71.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if ((Number(state.val) >= Number(DeviceParameters.P71.objectdefinition.common.min)) && Number(state.val) <= Number(DeviceParameters.P71.objectdefinition.common.max)) {
								await this.set_DevieParameter(DeviceParameters.P71, state.val);
								if (moreMessages) {this.log.info(DeviceParameters.P71.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.P71.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [P71]: ' + err.message);
						}
					}
				}
				//============================================================================
				// RST System restart
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.RST.statePath + '.' + DeviceParameters.RST.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if (state.val == 1) {
								this.log.warn('System restart initiated by user!');
								// send restart command (1 as number) to device
								await this.set_DevieParameter(DeviceParameters.RST, state.val);
								this.log.debug('Setting state RST (sytem restart) back to 0!');
								// set state back to 0
								await this.setStateAsync(DeviceParameters.RST.statePath + '.' + DeviceParameters.RST.id, { val: 0, ack: true });

								if (moreMessages) {this.log.info(DeviceParameters.RST.id + ' changed to ' + String(state.val)); }
							}
						} catch (err) {
							this.log.error('ERROR setting [RST]: ' + err.message);
						}
					}
				}
				//============================================================================
				// DEX Micro-Leakage-Test start
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.DEX.statePath + '.' + DeviceParameters.DEX.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							if (state.val == 1) {
								this.log.warn('MLT (Micro Leakage Test) initiated by user!');
								// send MLT command (1 as number) to device
								await this.set_DevieParameter(DeviceParameters.DEX, state.val);
								this.log.debug('Setting state DEX (MLT Start) back to 0!');
								// set state back to 0
								await this.setStateAsync(DeviceParameters.DEX.statePath + '.' + DeviceParameters.DEX.id, { val: 0, ack: true });

								if (moreMessages) {this.log.info(DeviceParameters.DEX.id + ' changed to ' + String(state.val)); }
							}
							else { this.log.error(DeviceParameters.DEX.id + ' new value [' + String(state.val) + '] is out of range!'); }
						} catch (err) {
							this.log.error('ERROR setting [DEX]: ' + err.message);
						}
					}
				}
				//============================================================================
				// UPG Firmware upgrade
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.UPG.statePath + '.' + DeviceParameters.UPG.id) && (state.ack == false)) {
					if (state.val != null) {
						try {
							const FW_available = await this.get_DeviceParameter(DeviceParameters.SFV);
							if (FW_available['getSFV'] == 1) {
								if (state.val == true) {
									this.log.warn('Firmware upgrade initiated by user!');
									// send upgrade command to device
									await this.set_DevieParameter(DeviceParameters.UPG, null);
									this.log.debug('Setting state UPG (sytem upgrade) back to false!');
									// set state back to false
									if (moreMessages) {this.log.info(DeviceParameters.UPG.id + ' changed to ' + String(state.val)); }
								}else{
									this.log.warn('To initiate a firmware upgrade you have to set UPG state to TRUE!');
								}
							}else{
								this.log.warn('Firmware upgrade NOT initiated because there is no new firmware available!');
							}
							await this.setStateAsync(DeviceParameters.UPG.statePath + '.' + DeviceParameters.UPG.id, { val: false, ack: true });
						} catch (err) {
							this.log.error('ERROR setting [UPG]: ' + err.message);
						}
					}
				}
				//============================================================================
				// TMP Leakage protection deactivation time
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.TMP.statePath + '.' + DeviceParameters.TMP.id) && state.ack == false) {
					try {
						await this.set_DevieParameter(DeviceParameters.TMP, String(state.val));
					}
					catch (err) {
						this.log.warn('onStateChange(id, state) -> await this.set_DevieParameter(DeviceParameters.TMP ... ERROR: ' + err);
					}
					const tempDisabledSeconds = parseFloat(String(state.val));
					const offTime = new Date(tempDisabledSeconds * 1000).toISOString().substring(11, 19);

					if (tempDisabledSeconds == 0) {this.log.info('Command: [TMP] Leakage protection is aktive'); }
					else { this.log.warn('Command: [TMP] Leakage protection temporary disabled for ' + offTime + ' (hh:mm:ss)'); }
				}
				//============================================================================
				// FSA Add (Pair) Floorsensor
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.FSA.statePath + '.' + DeviceParameters.FSA.id) && state.ack == false) {
					try {
						this.log.warn('Usser adding Floorsensor with serial number: ' + String(state.val) + ' to leakage protection device');
						await this.set_DevieParameter(DeviceParameters.FSA, String(state.val));
						// set readParameter flag to true to true to get Status of pairing
						DeviceParameters.FSA.readParameter = true;
					}
					catch (err) {
						this.log.warn('onStateChange(id, state) -> await this.set_DevieParameter(DeviceParameters.FSA ... ERROR: ' + err);
					}
				}
				//============================================================================
				// PRF Selected Profile
				//============================================================================
				else if ((id == statePrefix + DeviceParameters.PRF.statePath + '.' + DeviceParameters.PRF.id) && state.ack == false) {
					let profileEnabled = Object();
					let changeOK = false;
					switch (state.val) {
						case 1:
							// Profile available?
							profileEnabled = await this.getStateAsync(DeviceParameters.PA1.statePath + '.' + DeviceParameters.PA1.id);
							if ((profileEnabled != null) && parseInt(profileEnabled.val) == 1) { changeOK = true; } else { changeOK = false; }
							break;
						case 2:
							// Profile available?
							profileEnabled = await this.getStateAsync(DeviceParameters.PA2.statePath + '.' + DeviceParameters.PA2.id);
							if ((profileEnabled != null) && parseInt(profileEnabled.val) == 1) { changeOK = true; } else { changeOK = false; }
							break;
						case 3:
							// Profile available?
							profileEnabled = await this.getStateAsync(DeviceParameters.PA3.statePath + '.' + DeviceParameters.PA3.id);
							if ((profileEnabled != null) && parseInt(profileEnabled.val) == 1) { changeOK = true; } else { changeOK = false; }
							break;
						case 4:
							// Profile available?
							profileEnabled = await this.getStateAsync(DeviceParameters.PA4.statePath + '.' + DeviceParameters.PA4.id);
							if ((profileEnabled != null) && parseInt(profileEnabled.val) == 1) { changeOK = true; } else { changeOK = false; }
							break;
						case 5:
							// Profile available?
							profileEnabled = await this.getStateAsync(DeviceParameters.PA5.statePath + '.' + DeviceParameters.PA5.id);
							if ((profileEnabled != null) && parseInt(profileEnabled.val) == 1) { changeOK = true; } else { changeOK = false; }
							break;
						case 6:
							// Profile available?
							profileEnabled = await this.getStateAsync(DeviceParameters.PA6.statePath + '.' + DeviceParameters.PA6.id);
							if ((profileEnabled != null) && parseInt(profileEnabled.val) == 1) { changeOK = true; } else { changeOK = false; }
							break;
						case 7:
							// Profile available?
							profileEnabled = await this.getStateAsync(DeviceParameters.PA7.statePath + '.' + DeviceParameters.PA7.id);
							if ((profileEnabled != null) && parseInt(profileEnabled.val) == 1) { changeOK = true; } else { changeOK = false; }
							break;
						case 8:
							// Profile available?
							profileEnabled = await this.getStateAsync(DeviceParameters.PA8.statePath + '.' + DeviceParameters.PA8.id);
							if ((profileEnabled != null) && parseInt(profileEnabled.val) == 1) { changeOK = true; } else { changeOK = false; }
							break;
						default:
							this.log.error(String(state.val) + ' is not valid for ' + String(DeviceParameters.PRF.id + ' Valid values: 1...8'));
							break;
					}
					if (changeOK) {
						try {
							await this.set_DevieParameter(DeviceParameters.PRF, String(state.val));
							this.log.info('Selected profile changed to number ' + String(state.val));
						}
						catch (err) {
							this.log.warn('onStateChange(id, state) -> await this.set_DevieParameter(DeviceParameters.PRF ... ERROR: ' + err);
						}
					}
					else {
						this.log.error('You cant change to an unavailable profile! Please make profil ' + String(state.val) + ' available first.');
						// Rerstore old active Profile back to State
						// Read selected Profile from Device
						const currentAktiveProfile = await this.get_DeviceParameter(DeviceParameters.PRF);
						if (currentAktiveProfile != null) {
							// Save aktive profile from Device in state
							await this.set_DevieParameter(DeviceParameters.PRF, String(currentAktiveProfile['getPRF']));
						} else {
							this.log.debug('couldn\'t read aktive Profile Parameter');
						}
					}
				}
				//============================================================================
				// Profile(s) Parameter PAx,PNx,PBx,PFx,PMx,PRx,PTx,PVx,PWx
				//============================================================================
				else if ((id.includes('Device.Profiles.')) && (state.ack == false)) {
					try {
						// identify Profile parameter
						const currentProfileStateID = id.substring(id.lastIndexOf('.') + 1, id.length - 1);
						this.log.debug('onStateChange Profile Parameter is: ' + String(currentProfileStateID));
						// identify profile number
						const stateChangeProfileNo = parseInt(id.substring(id.length - 1));
						this.log.debug('onStateChange Profile Number is: ' + String(stateChangeProfileNo));

						// identify currentAktiveProfile
						const AktiveProfileNumber = await this.getStateAsync(DeviceParameters.PRF.statePath + '.' + DeviceParameters.PRF.id);

						switch (currentProfileStateID) {
							case 'PA':	// Available
								// Is user trying to disable the ACTIVE profile?
								if ((AktiveProfileNumber != null) && (parseInt(String(AktiveProfileNumber.val)) == stateChangeProfileNo) && (parseInt(String(state.val)) == 0)) {
									this.log.error('You can\'t disable the aktive profile! You need to select an other aktiv profile first!');

									// Restore availability parameter to 1 (on)
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PA1, 1);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PA2, 1);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PA3, 1);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PA4, 1);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PA5, 1);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PA6, 1);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PA7, 1);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PA8, 1);
											break;
									}
									this.log.warn('Restored profile ' + String(stateChangeProfileNo) + 'availability to 1 (on)');
								}
								else {
									let profAvailableState = parseInt(String(state.val));
									// do we have a legal value like 0 or 1
									// using limit of the first profile is OK since there are no diferences between profiles
									if (profAvailableState > DeviceParameters.PA1.objectdefinition.common.max) {
										profAvailableState = DeviceParameters.PA1.objectdefinition.common.max;
										this.log.warn('Profile ' + stateChangeProfileNo + ' available value \'' + String(state.val) + '\' is not valid! Profile will be set to \'available\'! ('+ String(DeviceParameters.PA1.objectdefinition.common.max) + ')');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PA1, profAvailableState);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PA2, profAvailableState);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PA3, profAvailableState);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PA4, profAvailableState);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PA5, profAvailableState);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PA6, profAvailableState);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PA7, profAvailableState);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PA8, profAvailableState);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PA');
									}

									if (profAvailableState == 0) {this.log.info('Profile ' + String(stateChangeProfileNo) + ' availability changed to \'not available\'.'); }
									else { this.log.info('Profile ' + String(stateChangeProfileNo) + ' availability changed to \'available\'.'); }
								}
								break;
							case 'PN':	// Name
								try {
									let newProfileName = String(state.val);
									if (String(state.val).length > 31) {
										newProfileName = newProfileName.substring(0, 30);
										this.log.warn('Profile name \'' + String(state.val) + '\' is to long and will be cut to \'' + String(newProfileName) + '\' Mmax. 31 characters allowed!');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PN1, newProfileName);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PN2, newProfileName);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PN3, newProfileName);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PN4, newProfileName);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PN5, newProfileName);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PN6, newProfileName);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PN7, newProfileName);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PN8, newProfileName);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PN');
									}
									this.log.info('Profile ' + String(stateChangeProfileNo) + ' name changed to \'' + String(newProfileName) + '\'');
								} catch (err) { this.log.error('at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) Profile Name change ERROR: ' + err); }
								break;
							case 'PB':	// Buzzer
								try {
									let profileBuzzer = parseFloat(String(state.val));
									// using limit of the first profile is OK since there are no diferences between profiles
									if (profileBuzzer > DeviceParameters.PB1.objectdefinition.common.max) {
										profileBuzzer = DeviceParameters.PB1.objectdefinition.common.max;
										this.log.warn('Profile ' + String(stateChangeProfileNo) + ' buzzer value \'' + String(state.val) + '\' is not valid! Buzzer will be set to \'' + String(DeviceParameters.PB1.objectdefinition.common.max) + '\'! (1)');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PB1, profileBuzzer);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PB2, profileBuzzer);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PB3, profileBuzzer);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PB4, profileBuzzer);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PB5, profileBuzzer);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PB6, profileBuzzer);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PB7, profileBuzzer);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PB8, profileBuzzer);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PB');
									}

									if (profileBuzzer == 0) {this.log.info('Profile ' + String(stateChangeProfileNo) + ' buzzer is disabled'); }
									else { this.log.info('Profile ' + String(stateChangeProfileNo) + ' buzzer is enabled'); }

								} catch (err) { this.log.error('at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) Profile buzzer change ERROR: ' + err); }
								break;
							case 'PF':	// Max flow
								try {
									let profileMaxFlow = parseInt(String(state.val));
									// using limit of the first profile is OK since there are no diferences between profiles
									if (profileMaxFlow > DeviceParameters.PF1.objectdefinition.common.max) {
										profileMaxFlow = DeviceParameters.PF1.objectdefinition.common.max;
										this.log.warn('Profile ' + String(stateChangeProfileNo) + ' Maximal flow per hour of \'' + String(state.val) + '/h\' is is to high! Max flow will be set to maximum \''+ String(DeviceParameters.PF1.objectdefinition.common.max) + ' l/h\'!');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PF1, profileMaxFlow);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PF2, profileMaxFlow);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PF3, profileMaxFlow);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PF4, profileMaxFlow);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PF5, profileMaxFlow);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PF6, profileMaxFlow);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PF7, profileMaxFlow);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PF8, profileMaxFlow);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PF');
									}

									if (profileMaxFlow == 0) {this.log.info('Profile ' + String(stateChangeProfileNo) + ' max Flow per hour is disabled'); }
									else {this.log.info('Profile ' + String(stateChangeProfileNo) + ' max Flow per hour changed to \'' + String(profileMaxFlow) + 'l/h\''); }

								} catch (err) { this.log.error('at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) Profile max flow change ERROR: ' + err); }
								break;
							case 'PM':	// Micro leak detection
								try {
									let profileMicroLeak = parseInt(String(state.val));
									// using limit of the first profile is OK since there are no diferences between profiles
									if (profileMicroLeak > DeviceParameters.PM1.objectdefinition.common.max) {
										profileMicroLeak = DeviceParameters.PM1.objectdefinition.common.max;
										this.log.warn('Profile ' + String(stateChangeProfileNo) + ' micro leak detection \'' + String(state.val) + '\' is not valid! Micro leak detection will be set to \'' + String(DeviceParameters.PM1.objectdefinition.common.max) + '\'! (1)');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PM1, profileMicroLeak);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PM2, profileMicroLeak);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PM3, profileMicroLeak);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PM4, profileMicroLeak);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PM5, profileMicroLeak);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PM6, profileMicroLeak);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PM7, profileMicroLeak);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PM8, profileMicroLeak);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PM');
									}

									if (profileMicroLeak == 0) {this.log.info('Profile ' + String(stateChangeProfileNo) + ' micro leak detection is disabled'); }
									else {this.log.info('Profile ' + String(stateChangeProfileNo) + ' micro leak detection is enabled'); }

								} catch (err) { this.log.error('at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) Profile micro leak detection change ERROR: ' + err); }
								break;
							case 'PR':	// Time back to default profile
								try {
									let profileTimeBackStandardProfile = parseInt(String(state.val));
									// using limit of the first profile is OK since there are no diferences between profiles
									if (profileTimeBackStandardProfile > DeviceParameters.PR1.objectdefinition.common.max) {
										profileTimeBackStandardProfile = DeviceParameters.PR1.objectdefinition.common.max;
										this.log.warn('Profile ' + String(stateChangeProfileNo) + ' time back to default profile of \'' + String(state.val) + ' h\' is is to high! It will be set to the maximum of \'' + String(DeviceParameters.PR1.objectdefinition.common.max) + '\' (30 days)!');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PR1, profileTimeBackStandardProfile);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PR2, profileTimeBackStandardProfile);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PR3, profileTimeBackStandardProfile);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PR4, profileTimeBackStandardProfile);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PR5, profileTimeBackStandardProfile);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PR6, profileTimeBackStandardProfile);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PR7, profileTimeBackStandardProfile);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PR8, profileTimeBackStandardProfile);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PR');
									}

									if (profileTimeBackStandardProfile == 0) {this.log.info('Profile ' + String(stateChangeProfileNo) + ' time back to default profile is disabled'); }
									else {this.log.info('Profile ' + String(stateChangeProfileNo) + ' time back to default profile is \'' + String(profileTimeBackStandardProfile) + ' h\''); }

								} catch (err) { this.log.error('at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) Profile back to default profile change ERROR: ' + err); }
								break;
							case 'PT':	// Time limit
								try {
									let profileLeakageTimeLimit = parseInt(String(state.val));
									// using limit of the first profile is OK since there are no diferences between profiles
									if (profileLeakageTimeLimit > DeviceParameters.PT1.objectdefinition.common.max) {
										profileLeakageTimeLimit = DeviceParameters.PT1.objectdefinition.common.max;
										this.log.warn('Profile ' + String(stateChangeProfileNo) + ' leakage time limit of \'' + String(state.val) + ' min\' is is to high! It will be set to the maximum of \'' + String(DeviceParameters.PT1.objectdefinition.common.max) + '\' (25 h)!');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PT1, profileLeakageTimeLimit);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PT2, profileLeakageTimeLimit);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PT3, profileLeakageTimeLimit);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PT4, profileLeakageTimeLimit);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PT5, profileLeakageTimeLimit);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PT6, profileLeakageTimeLimit);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PT7, profileLeakageTimeLimit);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PT8, profileLeakageTimeLimit);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PT');
									}

									if (profileLeakageTimeLimit == 0) {this.log.info('Profile ' + String(stateChangeProfileNo) + ' leakage time limit is disabled'); }
									else {this.log.info('Profile ' + String(stateChangeProfileNo) + ' leakage time limit is \'' + String(profileLeakageTimeLimit) + ' min\''); }

								} catch (err) { this.log.error('at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) Profile time limit change ERROR: ' + err); }
								break;
							case 'PV':	// Volume limit
								try {
									let profileLeakageVolumeLimit = parseInt(String(state.val));
									// using limit of the first profile is OK since there are no diferences between profiles
									if (profileLeakageVolumeLimit > DeviceParameters.PV1.objectdefinition.common.max) {
										profileLeakageVolumeLimit = DeviceParameters.PV1.objectdefinition.common.max;
										this.log.warn('Profile ' + String(stateChangeProfileNo) + ' leakage volume limit of \'' + String(state.val) + ' l\' is is to high! It will be set to the maximum of \'' + String(DeviceParameters.PV1.objectdefinition.common.max) + ' l\'!');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PV1, profileLeakageVolumeLimit);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PV2, profileLeakageVolumeLimit);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PV3, profileLeakageVolumeLimit);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PV4, profileLeakageVolumeLimit);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PV5, profileLeakageVolumeLimit);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PV6, profileLeakageVolumeLimit);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PV7, profileLeakageVolumeLimit);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PV8, profileLeakageVolumeLimit);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PV');
									}

									if (profileLeakageVolumeLimit == 0) {this.log.info('Profile ' + String(stateChangeProfileNo) + ' leakage volume limit is disabled'); }
									else {this.log.info('Profile ' + String(stateChangeProfileNo) + ' leakage volume limit is \'' + String(profileLeakageVolumeLimit) + ' l\''); }

								} catch (err) { this.log.error('at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) Profile volume limit change ERROR: ' + err); }
								break;
							case 'PW':	// Leakage warning
								try {
									let profileLeakageWarning = parseInt(String(state.val));
									// using limit of the first profile is OK since there are no diferences between profiles
									if (profileLeakageWarning > DeviceParameters.PW1.objectdefinition.common.max) {
										profileLeakageWarning = DeviceParameters.PW1.objectdefinition.common.max;
										this.log.warn('Profile ' + String(stateChangeProfileNo) + ' leackage warning value \'' + String(state.val) + '\' is not valid! Leackage warning will be set to \'' + String(DeviceParameters.PW1.objectdefinition.common.max) + '\'! (1)');
									}
									switch (stateChangeProfileNo) {
										case 1:
											await this.set_DevieParameter(DeviceParameters.PW1, profileLeakageWarning);
											break;
										case 2:
											await this.set_DevieParameter(DeviceParameters.PW2, profileLeakageWarning);
											break;
										case 3:
											await this.set_DevieParameter(DeviceParameters.PW3, profileLeakageWarning);
											break;
										case 4:
											await this.set_DevieParameter(DeviceParameters.PW4, profileLeakageWarning);
											break;
										case 5:
											await this.set_DevieParameter(DeviceParameters.PW5, profileLeakageWarning);
											break;
										case 6:
											await this.set_DevieParameter(DeviceParameters.PW6, profileLeakageWarning);
											break;
										case 7:
											await this.set_DevieParameter(DeviceParameters.PW7, profileLeakageWarning);
											break;
										case 8:
											await this.set_DevieParameter(DeviceParameters.PW8, profileLeakageWarning);
											break;
										default:
											this.log.error('Invalid Profile Number \'' + String(stateChangeProfileNo) + ' \' at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) -> PW');
									}

									if (profileLeakageWarning == 0) {this.log.info('Profile ' + String(stateChangeProfileNo) + ' leackage warning is disabled'); }
									else {this.log.info('Profile ' + String(stateChangeProfileNo) + ' leackage warning is enabled'); }

								} catch (err) { this.log.error('at: onStateChange... -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) Profile leackage warning ERROR: ' + err); }
								break;
							default:
						}
					} catch (err) { this.log.warn('onStateChange(id, state) -> else if((id.includes(\'Device.Profiles.\')) && (state.ack == false)) ... ERROR: ' + err); }
				}
				//############################################################################
				// Floore Sensor 1 State changes
				//############################################################################

				//============================================================================
				// Floor Sensor 1: Sleep Mode
				//============================================================================
				else if ((id == statePrefix + DeviceParametersFS.SLP.statePath.replace('.X.', '.1.') + '.' + DeviceParametersFS.SLP.id) && state.ack == false) {
					this.handle_FS_state_changes(this.syrSaveFloor1APIClient, 1, DeviceParametersFS.SLP.id);
				}
				//============================================================================
				// Floor Sensor 1: Admin Mode
				//============================================================================
				else if ((id == statePrefix + DeviceParametersFS.ADM2f.statePath.replace('.X.', '.1.') + '.' + DeviceParametersFS.ADM2f.id) && state.ack == false) {
					this.handle_FS_state_changes(this.syrSaveFloor1APIClient, 1, DeviceParametersFS.ADM2f.id);
				}

				//############################################################################
				// Unsupported State change
				//############################################################################
				else {
					this.log.debug('StateChange: ' + String(id) + ' Value: ' + String(state.val) + ' acknowledged: ' + String(state.ack));
				}

			} else {
				// The state was deleted
				this.log.debug(`state ${id} deleted`);
			}
		} catch (err) {this.log.error('Handling state chane event ' + err);}
	}


	/**
	 * Floor Sensor State Handler
	 * @param {*} FS_Number - Floor Sensor Number
	 * @param {*} FS_State_ID - State ID
	 */
	async handle_FS_state_changes(FS_Handler, FS_Number, FS_State_ID)
	{
		this.log.warn('Floor sensor state change: Floor Sensor No. ' + String(FS_Number) + ' State ID: ' + String(FS_State_ID));
		switch (FS_State_ID) {
			case DeviceParametersFS.ADM2f.id:
				this.FS_set_AMIN_Mode(FS_Handler, FS_Number);
				break;
			case DeviceParametersFS.SLP.id:
				this.FS_set_SLEEP_Mode(FS_Handler, FS_Number);
				break;

			default:
		}
	}

	_isAdmError(value) {
		if (value == null) {
			return false;
		}
		return String(value).replace(/\s+/g, ' ').trim().toUpperCase() === 'ERROR: ADM';
	}

	_deviceParameterById() {
		if (this._dpById) {
			return this._dpById;
		}
		this._dpById = Object.create(null);
		for (const key of Object.keys(DeviceParameters)) {
			const param = DeviceParameters[key];
			if (param && param.id) {
				this._dpById[param.id] = param;
			}
		}
		return this._dpById;
	}

	_snapshotHasValue(data, paramId) {
		if (!data || typeof data !== 'object') {
			return false;
		}
		const attr = 'get' + paramId;
		if (!Object.prototype.hasOwnProperty.call(data, attr)) {
			return false;
		}
		return !this._isAdmError(data[attr]);
	}

	_paramsMissingFromSnapshot(deviceParametersToGet, data) {
		return this._paramsMissingFromSnapshots(deviceParametersToGet, data, null);
	}

	_paramsMissingFromSnapshots(deviceParametersToGet, dataA, dataB) {
		const missing = [];
		for (let i = 0; i < deviceParametersToGet.length; i++) {
			const param = deviceParametersToGet[i];
			if (param.readParameter != null && param.readParameter == false) {
				continue;
			}
			if (GETALL_SKIP_APPLY_IDS.has(param.id)) {
				missing.push(param);
				continue;
			}
			if (this._snapshotHasValue(dataA, param.id) || this._snapshotHasValue(dataB, param.id)) {
				continue;
			}
			missing.push(param);
		}
		return missing;
	}

	_snapshotHasUsableProfiles(data) {
		if (!data) {
			return false;
		}
		for (let n = 1; n <= 8; n++) {
			if (this._snapshotHasValue(data, 'PA' + String(n)) || this._snapshotHasValue(data, 'PN' + String(n))) {
				return true;
			}
		}
		return false;
	}

	/**
	 * Apply PSD/CSD/TSD from snapshot if valid; individually read only the missing ones.
	 */
	async _ensureSensorPresence(snapshotData) {
		if (snapshotData) {
			await this.applyGetAllSnapshot(snapshotData, {
				onlyIds: GETALL_SENSOR_FLAG_IDS,
				includeProfiles: false,
			});
		}
		const missingPresence = [];
		for (let i = 0; i < sensorPresence.length; i++) {
			if (!this._snapshotHasValue(snapshotData, sensorPresence[i].id)) {
				missingPresence.push(sensorPresence[i]);
			}
		}
		if (missingPresence.length > 0) {
			this.log.info('sensor presence individual reads: ' + missingPresence.map((p) => p.id).join(', '));
			await this.getData(missingPresence);
		}
	}

	_isUserSnapshotFresh() {
		if (!this._userSnapshot || !this._userSnapshot.data || !this._userSnapshot.ts) {
			return false;
		}
		const intervalSec = Number(this.config.device_short_poll_interval);
		const maxAgeMs = (Number.isFinite(intervalSec) && intervalSec > 0 ? intervalSec : 60) * 1000;
		return (Date.now() - this._userSnapshot.ts) < maxAgeMs;
	}

	_validateGetAllData(data, label) {
		if (!data || typeof data !== 'object' || Array.isArray(data)) {
			throw new Error(label + ': invalid get/ALL format');
		}
		let getKeys = 0;
		for (const key of Object.keys(data)) {
			if (key.indexOf('get') === 0 && key.length > 3) {
				getKeys++;
			}
		}
		if (getKeys === 0) {
			throw new Error(label + ': get/ALL contains no get* keys');
		}
		return getKeys;
	}

	/**
	 * USER get/ALL snapshot (Queue + 300 ms Gap via deviceRequest).
	 * @returns {{ts: number, data: object}}
	 */
	async getUserSnapshot() {
		if (!this._inDeviceJob()) {
			if (this._deviceRecoveryActive) {
				throw new Error('WAMO device cooldown active');
			}
			return this.runDeviceJob(() => this.getUserSnapshot());
		}
		if (this.syrApiClient == null) {
			throw new Error('syrApiClient is not initialized!');
		}
		interfaceBusy = true;
		try {
			const deviceResponse = await this.deviceRequest('get/ALL');
			interfaceBusy = false;
			interfaceBusyCounter = 0;
			if (!deviceResponse || deviceResponse.status !== 200) {
				throw new Error('USER get/ALL HTTP ' + String(deviceResponse && deviceResponse.status));
			}
			const keyCount = this._validateGetAllData(deviceResponse.data, 'USER get/ALL');
			this._userSnapshot = { ts: Date.now(), data: deviceResponse.data };
			NetworkDevices.LeakageDevice_responding = true;
			this.setInstanceLED();
			this.log.debug('USER get/ALL snapshot keys=' + String(keyCount));
			return this._userSnapshot;
		} catch (err) {
			interfaceBusy = false;
			interfaceBusyCounter = 0;
			NetworkDevices.LeakageDevice_responding = false;
			this.setInstanceLED();
			this.log.error('USER get/ALL failed: ' + (err && err.message ? err.message : err));
			throw err;
		}
	}

	/**
	 * FACTORY get/ALL snapshot as one exclusive job: ADM → get/ALL → CLR (always).
	 * @returns {{ts: number, data: object}}
	 */
	async getFactorySnapshot() {
		if (!this._inDeviceJob()) {
			if (this._deviceRecoveryActive) {
				throw new Error('WAMO device cooldown active');
			}
			return this.runDeviceJob(() => this.getFactorySnapshot());
		}
		if (this.syrApiClient == null) {
			throw new Error('syrApiClient is not initialized!');
		}
		if (this._deviceRecoveryActive) {
			throw new Error('WAMO device cooldown active');
		}
		interfaceBusy = true;
		try {
			try {
				await this.set_FACTORY_Mode();
			} catch (err) {
				this.log.error('FACTORY snapshot: ADM could not be set: ' + (err && err.message ? err.message : err));
				throw err;
			}
			const deviceResponse = await this.deviceRequest('get/ALL');
			if (!deviceResponse || deviceResponse.status !== 200) {
				throw new Error('FACTORY get/ALL HTTP ' + String(deviceResponse && deviceResponse.status));
			}
			const keyCount = this._validateGetAllData(deviceResponse.data, 'FACTORY get/ALL');
			const snap = { ts: Date.now(), data: deviceResponse.data };
			this._factorySnapshot = snap;
			this._userSnapshot = snap;
			NetworkDevices.LeakageDevice_responding = true;
			this.setInstanceLED();
			this.log.debug('FACTORY get/ALL snapshot keys=' + String(keyCount));
			return snap;
		} catch (err) {
			NetworkDevices.LeakageDevice_responding = false;
			this.setInstanceLED();
			this.log.error('FACTORY get/ALL failed: ' + (err && err.message ? err.message : err));
			throw err;
		} finally {
			interfaceBusy = false;
			interfaceBusyCounter = 0;
			try {
				await this.clear_SERVICE_FACTORY_Mode();
			} catch (clrErr) {
				this.log.error('FACTORY snapshot CLR failed: ' + (clrErr && clrErr.message ? clrErr.message : clrErr));
			}
		}
	}

	/**
	 * Apply get/ALL JSON to existing states. No JSON-string hack.
	 * ERROR: ADM is never written. Sensor flags (PSD/CSD/TSD) first.
	 * @param {object} data
	 * @param {{onlyIds?: string[], includeProfiles?: boolean}} [options]
	 */
	async applyGetAllSnapshot(data, options) {
		const opts = options || {};
		const onlyIds = opts.onlyIds ? new Set(opts.onlyIds) : null;
		const includeProfiles = opts.includeProfiles !== false;
		if (!data || typeof data !== 'object' || Array.isArray(data)) {
			this.log.error('applyGetAllSnapshot: invalid snapshot format');
			return { applied: 0, skippedAdm: 0, failed: 0 };
		}

		const byId = this._deviceParameterById();
		const entries = [];
		for (const attr of Object.keys(data)) {
			if (attr.indexOf('get') !== 0 || attr.length < 4) {
				continue;
			}
			entries.push({ attr: attr, paramId: attr.substring(3), value: data[attr] });
		}

		const applyOne = async (entry) => {
			const paramId = entry.paramId;
			const value = entry.value;
			const attr = entry.attr;
			if (this._isAdmError(value)) {
				this.log.debug('get/ALL skip ERROR: ADM for ' + paramId);
				return 'adm';
			}
			if (GETALL_SKIP_APPLY_IDS.has(paramId)) {
				return 'skip';
			}
			if (onlyIds && !onlyIds.has(paramId)) {
				return 'skip';
			}
			if (GETALL_PROFILE_ID_RE.test(paramId)) {
				if (!includeProfiles) {
					return 'skip';
				}
				const profileNumber = parseInt(paramId.slice(-1), 10);
				const stateID = 'Device.Profiles.' + String(profileNumber) + '.' + paramId;
				const payload = {};
				payload[attr] = value;
				await this.UpdateProfileState(profileNumber, stateID, payload);
				return 'ok';
			}
			const param = byId[paramId];
			if (!param) {
				this.log.debug('get/ALL unsupported key ' + attr);
				return 'skip';
			}
			if (paramId === 'CND' && !onlyIds) {
				// conductivity / hardness change slowly: apply it only once a day (and only if the value is usable)
				const cndNumber = parseFloat(String(value).replace(',', '.'));
				if (this._cndLastApplied && (Date.now() - this._cndLastApplied) < CND_APPLY_INTERVAL_MS) {
					return 'skip';
				}
				if (Number.isFinite(cndNumber) && cndNumber > 0) {
					this._cndLastApplied = Date.now();
				}
			}
			const payload = {};
			payload[attr] = value;
			await this.updateState(param, payload);
			await this.checkIfSpecialActionAfterParameterRead(param, payload);
			return 'ok';
		};

		let applied = 0;
		let skippedAdm = 0;
		let failed = 0;
		const runList = async (list) => {
			for (let i = 0; i < list.length; i++) {
				try {
					const result = await applyOne(list[i]);
					if (result === 'ok') {
						applied++;
					} else if (result === 'adm') {
						skippedAdm++;
					}
				} catch (err) {
					failed++;
					this.log.error('applyGetAllSnapshot ' + list[i].paramId + ': ' + (err && err.message ? err.message : err));
				}
			}
		};

		const flags = [];
		const rest = [];
		for (let i = 0; i < entries.length; i++) {
			if (GETALL_SENSOR_FLAG_IDS.indexOf(entries[i].paramId) !== -1) {
				flags.push(entries[i]);
			} else {
				rest.push(entries[i]);
			}
		}
		await runList(flags);
		await runList(rest);
		this.log.debug('get/ALL apply applied=' + applied + ' skippedAdm=' + skippedAdm + ' failed=' + failed);
		return { applied: applied, skippedAdm: skippedAdm, failed: failed };
	}

	/**
	 * start all timers
	 */
	async timerStarts() {
		try {
			if(this.syrApiClient != null){
				schedule.scheduleJob(cron_Day, cron_poll_day);
				schedule.scheduleJob(cron_Week, cron_poll_week);
				schedule.scheduleJob(cron_Month, cron_poll_month);
				schedule.scheduleJob(cron_Year, cron_poll_year);
			}
			// do we have Floor Sensors?
			if (this.syrSaveFloor1APIClient != null) {
				// Floor Sensors present so initialize FloorSensors Schedule
				if(this.config.safefloor_1_keep_online){schedule.scheduleJob(corn_FloorSensor_long, cron_poll_FloorSensor_1);}
				else{schedule.scheduleJob(corn_FloorSensor_short, cron_poll_FloorSensor_1);}
			}
			if (this.syrSaveFloor2APIClient != null) {
				// Floor Sensors present so initialize FloorSensors Schedule
				if(this.config.safefloor_2_keep_online){schedule.scheduleJob(corn_FloorSensor_long, cron_poll_FloorSensor_2);}
				else{schedule.scheduleJob(corn_FloorSensor_short, cron_poll_FloorSensor_2);}
			}
			if (this.syrSaveFloor3APIClient != null) {
				// Floor Sensors present so initialize FloorSensors Schedule
				if(this.config.safefloor_3_keep_online){schedule.scheduleJob(corn_FloorSensor_long, cron_poll_FloorSensor_3);}
				else{schedule.scheduleJob(corn_FloorSensor_short, cron_poll_FloorSensor_3);}
			}
			if (this.syrSaveFloor4APIClient != null) {
				// Floor Sensors present so initialize FloorSensors Schedule
				if(this.config.safefloor_4_keep_online){schedule.scheduleJob(corn_FloorSensor_long, cron_poll_FloorSensor_4);}
				else{schedule.scheduleJob(corn_FloorSensor_short, cron_poll_FloorSensor_4);}
			}

			// Main valve jam protection active?
			if (this.config.regularmainvalvemovement) {
				// Ok we schedule it
				this.log.info('Jam protection cron job scheduled for: ' + String(this.config.regularemovementcron));
				schedule.scheduleJob(this.config.regularemovementcron, cron_poll_jam_protection);
			}
			if (moreMessages) {this.log.info('Cron timer started'); }

			if (this.syrApiClient != null) {

				// Die Timer für das Polling starten
				alarm_Intervall_ID = this.setInterval(alarm_poll, this.config.device_alarm_poll_interval * 1000);
				if (moreMessages) {this.log.info('Alarm timer initialized'); }

				try {
					await this.delay(3000); // Warten um einen Versatz zu erzeugen
				}
				catch (err) {
					// Tieout to clear?
					if (delay_Timer_ID != null) {
						try { this.clearTimeout(delay_Timer_ID); }
						catch (err) { this.log.error('Error clear Timeout ' + err); }
					}
					this.log.error('await this.delay(3000)] ERROR: ' + err);
				}
				short_Intervall_ID = this.setInterval(short_poll, this.config.device_short_poll_interval * 1000);
				if (moreMessages) {this.log.info('Short timer initialized'); }

				try {
					await this.delay(3000); // Warten um einen Versatz zu erzeugen
				}
				catch (err) {
					// Tieout to clear?
					if (delay_Timer_ID != null) {
						try { this.clearTimeout(delay_Timer_ID); }
						catch (err) { this.log.error('Error clear Timeout | ERROR: ' + err); }
					}
					this.log.error('await this.delay(3000)] ERROR: ' + err);
				}
				long_Intervall_ID = this.setInterval(long_poll, this.config.device_long_poll_interval * 1000);
				if (moreMessages) {this.log.info('Long timer initialized'); }

				try {
					await this.delay(3000); // Warten um einen Versatz zu erzeugen
				}
				catch (err) {
					// Tieout to clear?
					if (delay_Timer_ID != null) {
						try { this.clearTimeout(delay_Timer_ID); }
						catch (err) { this.log.error('Error clear Timeout | ERROR: ' + err); }
					}
					this.log.error('await this.delay(3000)] ERROR: ' + err);
				}
				very_long_Intervall_ID = this.setInterval(very_long_poll, this.config.device_very_long_poll_interval * 1000);
				if (moreMessages) {this.log.info('Very Long timer initialized'); }
			}
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * Cron action
	 * [daily]
	 */
	async alarm_cron_day_Tick() {
		try {
			if (moreMessages) {this.log.info('Cron day tick'); }

			// ================================================
			// Dayly sum reset
			// ================================================
			// here we save the sumary and the we reset it to 0
			// ================================================

			let TotalDayState = null;

			try {
				// getting saved Total state
				TotalDayState = await this.getStateAsync(StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id);
			}
			catch (err) {
				this.log.error('await this.getStateAsync(' + StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id + ') ERROR: ' + err);
			}

			// saving sum to "past" State
			if ((TotalDayState != null) && (TotalDayState.val != null)) {
				try {
					await this.setStateAsync(StatisticStates.TotalPastDay.statePath + '.' + StatisticStates.TotalPastDay.id, { val: TotalDayState.val, ack: true });
				}
				catch (err) {
					// maybe object is not existing ...
					try {
						// so let's create it ...
						await this.setObjectNotExistsAsync(StatisticStates.TotalPastDay.statePath + '.' + StatisticStates.TotalPastDay.id, Object(StatisticStates.TotalPastDay.objectdefinition));
						// and write ist again
						await this.setStateAsync(StatisticStates.TotalPastDay.statePath + '.' + StatisticStates.TotalPastDay.id, { val: TotalDayState.val, ack: true });
					}
					catch (err) {
						this.log.error('In Catch of setStateAsync ... await this.setObjectNotExistsAsync(' + StatisticStates.TotalPastDay.statePath + '.' + StatisticStates.TotalPastDay.id + ',' + StatisticStates.TotalPastDay.objectdefinition + ' ) ERROR: ' + err);
					}
					this.log.error('setStateAsync(' + StatisticStates.TotalPastDay.statePath + '.' + StatisticStates.TotalPastDay.id + ',' + '{ val: parseFloat(' + TotalDayState.val + '), ack: true }) ERROR: ' + err);
				}
			}
			// resetting sum to 0
			try {
				await this.setObjectNotExistsAsync(StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id, Object(StatisticStates.TotalDay.objectdefinition));
			}
			catch (err) {
				this.log.error('await this.setObjectNotExistsAsync(' + StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id + ',' + StatisticStates.TotalDay.objectdefinition + ' ) ERROR: ' + err);
			}
			try {
				await this.setStateAsync(StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id, { val: 0, ack: true });
			}
			catch (err) {
				this.log.error('setStateAsync(' + StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id + ',' + '{ val: 0, ack: true }) ERROR: ' + err);
			}

			return true;
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * Cron action
	 * [weekly]
	 */
	async alarm_cron_week_Tick() {
		try {
			if (moreMessages) {this.log.info('Cron week tick'); }

			// ================================================
			// Week sum reset
			// ================================================
			// here we save the sumary and the we reset it to 0
			// ================================================

			// getting saved Total state
			const TotalWeekState = await this.getStateAsync(StatisticStates.TotalWeek.statePath + '.' + StatisticStates.TotalWeek.id);

			if ((TotalWeekState != null) && (TotalWeekState.val != null)) {
				// saving sum to "past" State
				await this.setObjectNotExistsAsync(StatisticStates.TotalPastWeek.statePath + '.' + StatisticStates.TotalPastWeek.id, Object(StatisticStates.TotalPastWeek.objectdefinition));
				await this.setStateAsync(StatisticStates.TotalPastWeek.statePath + '.' + StatisticStates.TotalPastWeek.id, { val: TotalWeekState.val, ack: true });

				// resetting sum to 0
				await this.setObjectNotExistsAsync(StatisticStates.TotalWeek.statePath + '.' + StatisticStates.TotalWeek.id, Object(StatisticStates.TotalWeek.objectdefinition));
				await this.setStateAsync(StatisticStates.TotalWeek.statePath + '.' + StatisticStates.TotalWeek.id, { val: 0, ack: true });
			}
			return true;
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * Cron actioninterfaceBussy
	 * [monthly]
	 */
	async alarm_cron_month_Tick() {
		try {
			if (moreMessages) {this.log.info('Cron month tick'); }

			// ================================================
			// Month sum reset
			// ================================================
			// here we save the sumary and the we reset it to 0
			// ================================================

			// getting saved Total state
			const TotalMonthState = await this.getStateAsync(StatisticStates.TotalMonth.statePath + '.' + StatisticStates.TotalMonth.id);

			if ((TotalMonthState != null) && (TotalMonthState.val != null)) {
				// saving sum to "past" State
				await this.setObjectNotExistsAsync(StatisticStates.TotalPastMonth.statePath + '.' + StatisticStates.TotalPastMonth.id, Object(StatisticStates.TotalPastMonth.objectdefinition));
				await this.setStateAsync(StatisticStates.TotalPastMonth.statePath + '.' + StatisticStates.TotalPastMonth.id, { val: TotalMonthState.val, ack: true });

				// resetting sum to 0
				await this.setObjectNotExistsAsync(StatisticStates.TotalMonth.statePath + '.' + StatisticStates.TotalMonth.id, Object(StatisticStates.TotalMonth.objectdefinition));
				await this.setStateAsync(StatisticStates.TotalMonth.statePath + '.' + StatisticStates.TotalMonth.id, { val: 0, ack: true });
			}
			return true;
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * Cron action
	 * [yearly]
	 */
	async alarm_cron_year_Tick() {
		try {
			if (moreMessages) {this.log.info('Cron year tick'); }

			// ================================================
			// Year sum reset
			// ================================================
			// here we save the sumary and the we reset it to 0
			// ================================================

			// getting saved Total state
			const TotalYearState = await this.getStateAsync(StatisticStates.TotalYear.statePath + '.' + StatisticStates.TotalYear.id);

			if ((TotalYearState != null) && (TotalYearState.val != null)) {
				// saving sum to "past" State
				await this.setObjectNotExistsAsync(StatisticStates.TotalPastYear.statePath + '.' + StatisticStates.TotalPastYear.id, Object(StatisticStates.TotalPastYear.objectdefinition));
				await this.setStateAsync(StatisticStates.TotalPastYear.statePath + '.' + StatisticStates.TotalPastYear.id, { val: TotalYearState.val, ack: true });

				// resetting sum to 0
				await this.setObjectNotExistsAsync(StatisticStates.TotalYear.statePath + '.' + StatisticStates.TotalYear.id, Object(StatisticStates.TotalYear.objectdefinition));
				await this.setStateAsync(StatisticStates.TotalYear.statePath + '.' + StatisticStates.TotalYear.id, { val: 0, ack: true });
			}
			return true;
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * Cron action
	 * [Floor Sensor 1]
	 */
	async alarm_cron_FloorSensor_Tick_1(){
		if (this.syrSaveFloor1APIClient != null){
			// we delay the the function call randomly between 0 and 5 (4.95) seconds
			// in order to avoide collition with other maybe running instances
			const delayTime = Math.round(((Math.random() * 10000) / 2));
			this.log.debug('we delay Floor Sensor request for ' + String(delayTime) + ' ms');
			await this.delay(delayTime);
			this.alarm_cron_FloorSensors(this.syrSaveFloor1APIClient, this.config.safefloor_1_keep_online, 1);
		}
	}

	/**
	 * Cron action
	 * [Floor Sensor 2]
	 */
	async alarm_cron_FloorSensor_Tick_2() {
		await this.delay(Math.random() * 1000 / 2);
		if (this.syrSaveFloor2APIClient != null) { this.alarm_cron_FloorSensors(this.syrSaveFloor2APIClient, this.config.safefloor_2_keep_online, 2); }
	}

	/**
	 * Cron action
	 * [Floor Sensor 3]
	 */
	async alarm_cron_FloorSensor_Tick_3() {
		await this.delay(Math.random() * 1000 / 2);
		if (this.syrSaveFloor3APIClient != null) { this.alarm_cron_FloorSensors(this.syrSaveFloor3APIClient, this.config.safefloor_3_keep_online, 3); }
	}

	/**
	 * Cron action
	 * [Floor Sensor 4]
	 */
	async alarm_cron_FloorSensor_Tick_4() {
		await this.delay(Math.random() * 1000 / 2);
		if (this.syrSaveFloor4APIClient != null) { this.alarm_cron_FloorSensors(this.syrSaveFloor4APIClient, this.config.safefloor_4_keep_online, 4); }
	}

	/**
	 * This function is for polling data from FloorSensors
	 *
	 * @param {*} AxiosHandlerToUse - Axios handler we have to use for the API request
	 * @param {*} KeepFloorSensorOnline - Flag if we have to send the Floor Sensor to sleep after API request
	 * @param {*} FlooreSensNo - Number of Floor Sensor (1 ... 4)
	 */
	async alarm_cron_FloorSensors(AxiosHandlerToUse, KeepFloorSensorOnline, FlooreSensNo) {
		try {
			if(!hideTriggerMessages){this.log.info('Trigger: Floor Sensor ' + String(FlooreSensNo));}
			// Do we have this one?
			if (AxiosHandlerToUse != null) {
				try {
					// set Floor Sensor into ADMIN mode
					if(!await this.FS_set_AMIN_Mode(AxiosHandlerToUse, FlooreSensNo))
					{
						return;	// setting Admin mode failed
					}

					await this.delay(500);	// waiting 500mS to avoid Axios "socket hang up"
					// request data from Floor Sensor
					const FS_Data = await AxiosHandlerToUse.get('get/' + 'ALL');
					if (FS_Data.status === 200) {
						this.set_FloorSensorConnectionStatus(FlooreSensNo, true); // no await on purpose
						//  We got Data and handle them asyncron (so NO AWAIT the data handling process)
						this.handle_FloorSensor_Data(FS_Data.data, FlooreSensNo);

						if (!KeepFloorSensorOnline) {
							await this.delay(500);	// waiting 500mS to avoid Axios "socket hang up"
							//  We don't care if Sensor really gos to sleep and handle this asyncron (so NO AWAIT)
							this.FS_set_SLEEP_Mode(AxiosHandlerToUse, FlooreSensNo);
						}
					}
					else {
						this.set_FloorSensorConnectionStatus(FlooreSensNo, true); // no await on purpose
						this.log.warn('Floor Sensor ' + FlooreSensNo + ' API response Status: ' + String(FS_Data.status) + ' ' + String(FS_Data.statusText));
					}
				} catch (err) {
					this.set_FloorSensorConnectionStatus(FlooreSensNo, false); // no await on purpose
					// connect EHOSTUNREACH Fehler sollte nicht ausgegeben werden
					this.log.error('Floor Sensor ' + FlooreSensNo + ' API request ' + err);
				}
			}
		} catch (err) { this.log.error('[async alarm_cron_FloorSensors_Tick()] ' + err); }
	}


	async set_FloorSensorConnectionStatus(FS_Number, IsOnline){
		switch(FS_Number){
			case 1:
				NetworkDevices.FS_1_responding = IsOnline;
				break;
			case 2:
				NetworkDevices.FS_2_responding = IsOnline;
				break;
			case 3:
				NetworkDevices.FS_3_responding = IsOnline;
				break;
			case 4:
				NetworkDevices.FS_4_responding = IsOnline;
				break;
		}
		this.setInstanceLED(); // no await on purpose
	}

	/**
	 * if one of the defined network devices is connected
	 * the "Connection LED" of the instance will be set to green
	 */
	async setInstanceLED()
	{
		let ConnLED_ON = false;
		for (const key in NetworkDevices) {
			if(key){ConnLED_ON = true; break;}
		}
		try{this.setStateAsync('info.connection', { val: ConnLED_ON, ack: true }); // no await on purpose
		}
		catch (err){this.log.warn('[async set_Info_LED()] Setting instance connection indicator ' + err);}
	}

	/**
	 * This function precesses the date we got from a SafeTech Floor Sensor
	 * @param {*} FS_Data - Json Data from the Floor Sensor
	 * @param {*} num_FloorSensor - Number of the corresponding Floor Sensor
	 */
	async handle_FloorSensor_Data(FS_Data, num_FloorSensor) {
		try {
			if(!hideTriggerMessages){this.log.info('Floor Sensor No. ' + String(num_FloorSensor) + ' Data received');}
			if(moreMessages){this.log.info('JSON data of Floor Sensor No. ' + String(num_FloorSensor) + ': ' + JSON.stringify(FS_Data));}

			// iterate through all requested Parameters
			for (const key in DeviceParametersFS) {
				let ToStore;
				try {
					if(DeviceParametersFS[key].saveRawData && FS_Data[String(DeviceParametersFS[key].id)] !== undefined)
					{
						// save Raw Values to State Object
						this.setStateAsync(AdapterChannelsFS.DeviceRawData.path.replace('.X.', '.' + String(num_FloorSensor) + '.') + '.' + DeviceParametersFS[key].id, { val: '{"' + DeviceParametersFS[key].id + '":"' + String(FS_Data[String(DeviceParametersFS[key].id)]) + '"}', ack: true });
					}
				} catch (err) { this.log.error('Saving Floor Sensor RAW value to state "' + String(DeviceParametersFS[key].id) + '" has failed. ' + err); }
				try {
					// is the current device parameter present in sensor return data?
					if(FS_Data[String(DeviceParametersFS[key].id)] !== undefined){
						if(moreMessages){this.log.info('Value of "' + String(DeviceParametersFS[key].id) + '" = ' + String(FS_Data[String(DeviceParametersFS[key].id)]));}
						// converte returned value into final value
						ToStore = await this.handle_FloorSensor_Value(String(DeviceParametersFS[key].id), String(DeviceParametersFS[key].objectdefinition.common.type), String(FS_Data[DeviceParametersFS[key].id]));
						if (ToStore != null) {
							try {
								// save Values to State Object
								this.setStateAsync(DeviceParametersFS[key].statePath.replace('.X.', '.' + String(num_FloorSensor) + '.') + '.' + DeviceParametersFS[key].id, { val: ToStore, ack: true });
							} catch (err) { this.log.error('Saving Floor Sensor value to state "' + String(DeviceParametersFS[key].id) + '" has failed. ' + err); }
						} else { this.log.warn('Saving Floor Sensor value to state "' + String(DeviceParametersFS[key].id) + '" was skipped because of NULL value.'); }
					}
				} catch (err) {this.log.error('Converting Floor Sensor value "' + String(DeviceParametersFS[key].id) + '" has failed. ' + err);}
			}
		} catch (err) {this.log.error('[async handle_FloorSensor_Data(FS_Data, num_FloorSensor)] Floore Sensor: ' + String(num_FloorSensor) + ' ' + err);}
	}

	/**
	 * this function procedes the returned data from Floor Sensor and converts it
	 * into the correct format and modifies (Deviding; Multiplicating etc.) it in order
	 * to be stored in state object
	 * @param {*} FS_Value_ID - ID of device Parameter
	 * @param {*} FS_Value_Type - Type of device parameter
	 * @param {*} FS_Value - the string value extracted from Floor Sensor returned data
	 * @returns - Final value to be stored into state object or null if something went wrong
	 */
	async handle_FloorSensor_Value(FS_Value_ID, FS_Value_Type, FS_Value){
		try{
			let convertedValue = null;
			switch (FS_Value_ID) {
				case 'MIT': // ENV Minimal temperature alarm (/10)
				case 'MXT': // ENV Maximal temperature alarm (/10)
				case 'CEL': // ENV Temperature (/10)
					convertedValue = parseInt(String(FS_Value)) / 10;
					break;
				case 'BMI': // Reference point battery 0%
				case 'BMA': // Reference point battery 100%
					convertedValue = parseInt(String(FS_Value)) / 100;
					break;
				default:
					switch (FS_Value_Type) {
						case 'number': // State has number format
							convertedValue = parseInt(String(FS_Value));
							break;
						case 'string': // State has string format
							convertedValue = String(FS_Value);
							break;
						default:	// State format is not supported
							this.log.warn('Parameter: "' + String(FS_Value_ID) + '" data type "' + String(FS_Value_Type) + '" handling not implemented.');
							convertedValue = null;
					}
			}
			return convertedValue;
		}catch(err){
			this.log.error('Converting Floor Sensor value "' + String(FS_Value_ID) + '" has failed. ' + err);
			return null;
		}
	}

	/**
	 * Function saves Set Admin Result to corresponding state object
	 * @param {*} FS_Value - Arios request result data
	 * @param {*} FS_Num - Number of Floor Sensor
	 */
	async handle_FloorSensor_ADM_Result(FS_Value, FS_Num)
	{
		if(moreMessages){this.log.info('JSON Set Admin Result of Floor Sensor No. ' + String(FS_Num) + ': ' + JSON.stringify(FS_Value));}
		try {
			let stateValue = null;
			if(String(FS_Value['ADM(2)f']) == 'FACTORY'){stateValue = true;}else{stateValue = false;}
			// save Values to State Object
			this.setStateAsync(DeviceParametersFS.ADM2f.statePath.replace('.X.', '.' + String(FS_Num) + '.') + '.' + DeviceParametersFS.ADM2f.id, { val: stateValue, ack: true, expire: 30});
		} catch (err) { this.log.error('Saving Set Admin Result of Floor Sensor No. ' + String(FS_Num) + '" has failed. ' + err); }
	}

	/**
	 * Function saves Set Admin Result to corresponding state object
	 * @param {*} FS_Value - Arios request result data
	 * @param {*} FS_Num - Number of Floor Sensor
	 */
	async handle_FloorSensor_Sleep_Result(FS_Value, FS_Num)
	{
		if(moreMessages){this.log.info('[JSON] Set Sleep mode of Floor Sensor No. ' + String(FS_Num) + ': ' + JSON.stringify(FS_Value));}
		try {
			let stateValue = null;
			if(String(FS_Value['SLP']) == 'OK'){stateValue = true;}else{stateValue = false;}
			// save Values to State Object
			this.setStateAsync(DeviceParametersFS.SLP.statePath.replace('.X.', '.' + String(FS_Num) + '.') + '.' + DeviceParametersFS.SLP.id, { val: stateValue, ack: true, expire: 30});
		} catch (err) { this.log.error('Set Sleep mode Result of Floor Sensor No. ' + String(FS_Num) + '" has failed. ' + err); }
	}

	/**
	 * Puts Floor Sensor into ADMIN Mode
	 * @param {*} AxiosHandlerToUse - Axios API handler
	 * @param {*} FlooreSensNo - Number of Floor Sensor
	 * @returns TRUE if everithing went OK, or FALSE
	 */
	async FS_set_AMIN_Mode(AxiosHandlerToUse, FlooreSensNo) {
		try {
			// Set Admin Mode
			const AdminResult = await AxiosHandlerToUse.get('set/' + Parameter_FACTORY_Mode);
			if (AdminResult.status === 200) {
				this.set_FloorSensorConnectionStatus(FlooreSensNo, true); // no await on purpose
				this.handle_FloorSensor_ADM_Result(AdminResult.data, FlooreSensNo);
				return true;
			}
			this.set_FloorSensorConnectionStatus(FlooreSensNo, true); // no await on purpose
			this.log.warn('Set ADMIN mode Floor Sensor No. ' + String(FlooreSensNo) + ' returned wrong status: ' + String(AdminResult.status) + ' ' + String(AdminResult.statusText));
			return false;
		} catch (err) {
			this.set_FloorSensorConnectionStatus(FlooreSensNo, false); // no await on purpose
			if (moreMessages) { this.log.error('Set Admin command ' + err); }
			if (String(err).includes('connect EHOSTUNREACH')) {
				// device not reachable we skipp further requests against this sensor
				this.log.warn('No response from Floor Sensor No. ' + String(FlooreSensNo) + ', we skipp data request this time');
				return false;
			}
			else {
				this.log.warn('Floor Sensor ' + FlooreSensNo + ' API response Status: ' + err);
				return false;
			}
		}
	}

	/**
	 * Puts Floor Sensor into SLEEP Mode
	 * @param {*} AxiosHandlerToUse - Axios API handler
	 * @param {*} FlooreSensNo - Number of Floor Sensor
	 * @returns TRUE if everithing went OK, or FALSE
	 */
	async FS_set_SLEEP_Mode(AxiosHandlerToUse, FlooreSensNo)
	{
		this.log.warn('Sending Floor Sensor ' + String(FlooreSensNo) + ' to sleep');
		try {
			//... sending Floor Sensor to sleep
			const SleepResult = await AxiosHandlerToUse.get('set/' + 'SLP');
			if (SleepResult.status === 200) {
				this.set_FloorSensorConnectionStatus(FlooreSensNo, true); // no await on purpose
				this.handle_FloorSensor_Sleep_Result(SleepResult.data, FlooreSensNo);
				return true;
			}
			this.set_FloorSensorConnectionStatus(FlooreSensNo, true); // no await on purpose
			this.log.warn('Set SLEEP mode Floor Sensor No. ' + String(FlooreSensNo) + ' returned wrong status: ' + String(SleepResult.status) + ' ' + String(SleepResult.statusText));
			return false;
		} catch (err) {
			this.set_FloorSensorConnectionStatus(FlooreSensNo, false); // no await on purpose
			this.log.error('Sending Floor Sensor ' + FlooreSensNo + ' to sleep ' + err);
		}

		return false;
	}

	/**
	 * Cron action
	 * [jam protection]
	 */
	async alarm_corn_jam_protection_Tick() {
		try {
			const openValveCommand = false;
			const closeValveCommand = true;

			// Is Jam Protection already in progess)
			if (MainValveJammProtection_running == true) {
				this.log.warn('Valve JAM Protection is already running. We skip it this time.');
				return;
			}
			if (this._deviceRecoveryActive) {
				this.log.warn('[JAM PROTECTION] Device cooldown active - skipped');
				return;
			}

			// Do we have initialised syrApiClient?
			if (this.syrApiClient != null) {
				let currentconsumption = null;
				const max_trys = 10;
				const wait_time_between_consumption_reading = 60000;
				let trys = 0;
				let consumption_is_zero = false;

				try {
					// waiting for free interface to device
					while (interfaceBusy) {
						if (this._deviceRecoveryActive) {
							this.log.warn('[JAM PROTECTION] Device cooldown active - cancel this run');
							return;
						}
						this.log.warn('[JAM PROTECTION] Interface is bussy we wait one second ...');
						await this.delay(10000); // Wait one second till next try
					}

					while (!consumption_is_zero) {
						interfaceBusy = true;
						// get current water consumption from device
						try{
							currentconsumption = await this.deviceRequest('get/' + String(DeviceParameters.AVO.id));
							NetworkDevices.LeakageDevice_responding = true;
							this.setInstanceLED();
							interfaceBusy = false;
							// is there no water consumption?
							if (JSON.stringify(currentconsumption.data['getAVO']) == '"0mL"') {
								consumption_is_zero = true;
								break;
							}
						}
						catch (err) {
							NetworkDevices.LeakageDevice_responding = false;
							this.setInstanceLED();
							this.log.error(err);
							if (this._deviceRecoveryActive) {
								this.log.warn('[JAM PROTECTION] Device cooldown active - cancel this run');
								return;
							}
						}
						// increase request counter
						trys++;
						// did we reach maximum amount of requests?
						if (trys >= max_trys) {
							// we cancle jam protection because of ongoing water consumption
							this.log.warn('[JAM PROTECTION] Jam protection valve move was canceled because of ongoing water flow during ' + String((wait_time_between_consumption_reading * max_trys) / 1000) + ' seconds');
							return;
						}
						// Wait defined time until next device requests
						await this.delay(wait_time_between_consumption_reading);
					}

					// Looks like everything is ok, we can start Jam Protection move

					// waiting for free interface to device
					while (interfaceBusy) {
						if (this._deviceRecoveryActive) {
							this.log.warn('[JAM PROTECTION] Device cooldown active - cancel this run');
							return;
						}
						this.log.warn('[JAM PROTECTION] Interface is bussy we wait one second ...');
						await this.delay(10000); // Wait one second till next try
					}
				} finally {
					interfaceBusy = false;
					interfaceBusyCounter = 0;
				}
			} else {
				this.log.error('[JAM PROTECTION] syrApiClient is not initialised. No device requests possible -> Jam Protection wil be canceled!');
				return;
			}

			MainValveJammProtection_running = true; // set flag that jam protection is running
			// set state accordingly
			this.setStateAsync(DeviceParameters.JPR.statePath + '.' + DeviceParameters.JPR.id, { val: true, ack: true });

			this.log.info('[JAM PROTECTION] Starting');
			if(!hideTriggerMessages){this.log.info('[JAM PROTECTION] Valve operation delay to avoide disturbing running device requests');}
			await this.delay(10000); // Wait some time seconds to avoid desturbing already made Requests
			this.log.info('[JAM PROTECTION] Closing main valve');
			try {
				// Closing main valve
				if (!await this.move_main_valve(closeValveCommand)) {
					// Main valve was already closed! Maybe for a good reason So we cancel Jam Protection
					this.log.error('Jam Protection canceld because main valve is already closed');
					this.setStateAsync(DeviceParameters.JPR.statePath + '.' + DeviceParameters.JPR.id, { val: false, ack: true }); // set state accordingly
					MainValveJammProtection_running = false; // clear flag that jam protection is running
					return;
				}
			} catch (err) {
				this.log.warn('[JAM PROTECTION] closing main valve ERROR: ' + err);
				this.setStateAsync(DeviceParameters.JPR.statePath + '.' + DeviceParameters.JPR.id, { val: false, ack: true }); // set state accordingly
				MainValveJammProtection_running = false; // clear flag that jam protection is running
				return;
			}
			this.log.info('[JAM PROTECTION] Main valve is closed');
			this.log.info('[JAM PROTECTION] Opening main valve');
			try {
				// opening main valve again
				if (!await this.move_main_valve(openValveCommand)) {
					// something went wron .. we cancel the wohle action.
					this.log.error('Jam Protection canceld because main valve could not be opened again');
					this.setStateAsync(DeviceParameters.JPR.statePath + '.' + DeviceParameters.JPR.id, { val: false, ack: true }); // set state accordingly
					MainValveJammProtection_running = false; // clear flag that jam protection is running
					return;
				}
			} catch (err) {
				this.log.warn('[JAM PROTECTION] opening main valve ERROR: ' + err);
				this.setStateAsync(DeviceParameters.JPR.statePath + '.' + DeviceParameters.JPR.id, { val: false, ack: true }); // set state accordingly
				MainValveJammProtection_running = false; // clear flag that jam protection is running
				return;
			}

			MainValveJammProtection_running = false; // clear flag that jam protection is running
			// set state accordingly
			this.setStateAsync(DeviceParameters.JPR.statePath + '.' + DeviceParameters.JPR.id, { val: false, ack: true });

			this.log.info('[JAM PROTECTION] Finished');
		} catch (err) {
			MainValveJammProtection_running = false; // clear flag that jam protection is running
			// set state accordingly
			this.setStateAsync(DeviceParameters.JPR.statePath + '.' + DeviceParameters.JPR.id, { val: false, ack: true });
			throw new Error(err);
		}
	}

	/**
	 * This function Opens the main valve
	 *
	 * mainValveParameters[0] = VLV Valve State (SERVICE)
	 * 10 Closed
	 * 11 Closing
	 * 20 Open
	 * 21 Opening
	 * 30 Undefined
	 */
	async move_main_valve(close) {
		if (!this._inDeviceJob()) {
			return this.runDeviceJob(() => this.move_main_valve(close), { priority: true });
		}
		let serviceModeSet = false;
		try {
			const closedPosition = '"10"';
			const closingMove = '"11"';
			const openedPosition = '"20"';
			const openingMove = '"21"';
			const undefinedPosition = '"30"';

			const closeCommand = '2';
			const openCommand = '1';

			let valveCommand;
			let valve_state;


			// set position we want for the valve
			let valve_state_target;
			if (close) {
				valve_state_target = closedPosition;
				valveCommand = closeCommand;
			} else {
				valve_state_target = openedPosition;
				valveCommand = openCommand;
			}

			// only procede if we have a initialised ApiClient
			if (this.syrApiClient != null) {

				// enable service Mode
				this.log.debug('[JAM PROTECTION] Set service Mode');
				await this.set_SERVICE_Mode();
				serviceModeSet = true;
				if(!hideTriggerMessages){this.log.info('[JAM PROTECTION] Reading main valve State');}
				let deviceResponse = null;
				try{
					// Get current Valve Status
					deviceResponse = await this.deviceRequest('get/' + String(DeviceParameters.VLV.id));
					if (deviceResponse.status === 200) {
						NetworkDevices.LeakageDevice_responding = true;
						this.setInstanceLED();
						if (apiResponseInfoMessages) {this.log.info('[JAM PROTECTION] syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }
						valve_state = JSON.stringify(deviceResponse.data['getVLV']);
						this.log.debug('[JAM PROTECTION] Current Main valve Status = ' + String(valve_state));
					}
					else {
						NetworkDevices.LeakageDevice_responding = true;
						this.setInstanceLED();
						// no response from device
						this.log.warn('Error reading main valve position! No valid response from device. Response: ' + String(deviceResponse.status)) + ' ' + String(deviceResponse.statusText);
						return false;
					}
				} catch (err) {
					NetworkDevices.LeakageDevice_responding = false;
					this.setInstanceLED();
					this.log.error('Response: ' + err);
				}
				if (close) {
					if (valve_state == closedPosition) {
						// Main valve could be already closed for a good reason and therefore we cancel the Jam Protection
						this.log.error('[JAM PROTECTION] Main valve is already closed! Maybe for a good reason. Jam Protection canceled!');
						// clear special mode
						await this.clear_SERVICE_FACTORY_Mode();
						return false;
					}
				} else {
					if (valve_state == openedPosition) {
						if(moreMessages){this.log.info('[JAM PROTECTION] Main valve was already open');}
						// clear special mode
						await this.clear_SERVICE_FACTORY_Mode();
						return false;
					}
				}

				// we have to move the main valve
				// Procede according valve state
				if(moreMessages){this.log.info('[JAM PROTECTION] Moving main valve ...');}

				try {
					// Send moving command to Device
					await this.deviceRequest('set/' + String(DeviceParameters.AB.id + '/' + String(valveCommand)));
					NetworkDevices.LeakageDevice_responding = true;
					this.setInstanceLED();
				} catch (err) {
					NetworkDevices.LeakageDevice_responding = false;
					this.setInstanceLED();
					this.log.error('Closing valve: ' + err);
				}
				// Flags to track if info message for specific valve position was already released
				// if meassage was once published we release debug messages instead of info message
				let closedPosition_occourred = false;
				let closingMove_occourred = false;
				let openedPosition_occourred = false;
				let openingMove_occourred = false;
				let undefinedPosition_occourred = false;

				// reading position till valve reaches requested position
				while (valve_state != valve_state_target) {
					// set special mode
					await this.set_SERVICE_Mode();
					try{
					// read valve state from device
						deviceResponse = await this.deviceRequest('get/' + String(DeviceParameters.VLV.id));
						NetworkDevices.LeakageDevice_responding = true;
						this.setInstanceLED();
						// clear special mode
						await this.clear_SERVICE_FACTORY_Mode();

						// did we get a valid answer from device?
						if (deviceResponse.status === 200) {
							// extract valve position from JSON result
							valve_state = JSON.stringify(deviceResponse.data['getVLV']);
							switch (valve_state) {
								case closedPosition:
									if (!closedPosition_occourred) {
										this.log.info('[JAM PROTECTION] Main valve Status = Closed');
										closedPosition_occourred = true;
									} else {
										this.log.debug('[JAM PROTECTION] Main valve Status = Closed');
									}
									break;
								case closingMove:
									if (!closingMove_occourred) {
										if(moreMessages){this.log.info('[JAM PROTECTION] Main valve Status = Closing ...');}
										closingMove_occourred = true;
									} else {
										this.log.debug('[JAM PROTECTION] Main valve Status = Closing ...');
									}
									break;
								case openedPosition:
									if (!openedPosition_occourred) {
										this.log.info('[JAM PROTECTION] Main valve Status = Open');
										openedPosition_occourred = true;
									} else {
										this.log.debug('[JAM PROTECTION] Main valve Status = Open');
									}
									break;
								case openingMove:
									if (!openingMove_occourred) {
										if(moreMessages){this.log.info('[JAM PROTECTION] Main valve Status = Opening ...');}
										openingMove_occourred = true;
									} else {
										this.log.debug('[JAM PROTECTION] Main valve Status = Opening ...');
									}
									break;
								case undefinedPosition:
									if (!undefinedPosition_occourred) {
										this.log.warn('[JAM PROTECTION] Main valve Status = Undefined');
										undefinedPosition_occourred = true;
									} else {
										this.log.debug('[JAM PROTECTION] Main valve Status = Undefined');
									}
									break;
								default:
									this.log.error('[JAM PROTECTION] Main valve Status = Invalid return value: ' + String(valve_state));
							}
						}
						else { this.log.error('[JAM PROTECTION] Device resopns status invalid at position reading during valve movement! Response Status: ' + String(deviceResponse.status)); }
					} catch (err) {
						NetworkDevices.LeakageDevice_responding = false;
						this.setInstanceLED();
						this.log.error('Reading valve status: ' + err);
					}
				}

				// await this.delay(1000); // wait one second between requests
				if (close) { this.log.info('[JAM PROTECTION] Main valve is closed'); }
				else { this.log.info('[JAM PROTECTION] Main valve is open'); }
				return true;
			}
		} catch (err) {
			throw new Error(err);
		} finally {
			if (serviceModeSet) {
				try {
					await this.clear_SERVICE_FACTORY_Mode();
				} catch (clrErr) {
					this.log.error('[JAM PROTECTION] CLR after valve operation: ' + (clrErr && clrErr.message ? clrErr.message : clrErr));
				}
			}
		}
	}

	/**
	 * Timer action
	 * [alarm]
	 */
	async alarm_TimerTick() {
		try {
			if (this._deviceRecoveryActive) {
				this.log.debug('device cooldown active, poll skipped');
				return false;
			}
			await this._flushPendingClearAdm();
			if(!hideTriggerMessages){this.log.info('Trigger: Alarm Timer');}
			// Check if main valve protection is not runneing
			if (!MainValveJammProtection_running) {
				if (moreMessages) {this.log.info('Alarm Timer tick'); }
				if (!interfaceBusy) {
					interfaceBusyCounter = 0;
					if (this._isUserSnapshotFresh() && this._userSnapshot && this._userSnapshot.data) {
						this.log.debug('Alarm timer: apply fresh USER snapshot (ALA/VLV/AB)');
						await this.applyGetAllSnapshot(this._userSnapshot.data, {
							onlyIds: ALARM_LIVE_IDS,
							includeProfiles: false,
						});
					} else {
						await this.getData(Object(alarmPeriod));
					}
					return true;
				}
				else {
					this.log.debug('Interface bussy during ALARM TIMER data request');
					await this.interfaceBusyWatchDog();	// check if bussy flag is still plausible
					return false;
				}
			}
			else {
				this.log.warn('Alarm Timer: Device request canceled becaus jam protection is running!');
			}
		} catch (err) {
			interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
			interfaceBusy = false;	// CLEAR flag that device interface is bussy
			throw new Error(err);
		}
	}

	/**
	 * Timer action
	 * [short]
	 */
	async short_TimerTick() {
		try {
			if (this._deviceRecoveryActive) {
				this.log.debug('device cooldown active, poll skipped');
				return false;
			}
			await this._flushPendingClearAdm();
			if(!hideTriggerMessages){this.log.info('Trigger: Short Timer');}
			// Check if main valve protection is not runneing
			if (!MainValveJammProtection_running) {
				if (moreMessages) {this.log.info('Short Timer tick'); }
				if (!interfaceBusy) {
					interfaceBusyCounter = 0;
					// No water flow: only read the flow (one small request) and do the full read every n-th tick
					const flowRecently = this._lastFlow == null || this._lastFlow > 0 || (Date.now() - this._lastFlowActiveAt) < FLOW_AFTER_RUN_MS;
					if (!flowRecently) {
						this._shortIdleTicks++;
						if (this._shortIdleTicks < SHORT_IDLE_FULL_EVERY_TICKS) {
							// one get/ALL request keeps the snapshot fresh for the alarm timer; only flow and alarm values are applied
							const idleSnap = await this.getUserSnapshot();
							await this.applyGetAllSnapshot(idleSnap.data, { onlyIds: ALARM_LIVE_IDS.concat(['FLO']), includeProfiles: false });
							if (this._lastFlow > 0) {
								this._shortIdleTicks = 0;	// flow started: continue with the full read right now
							} else {
								return true;
							}
						}
					}
					this._shortIdleTicks = 0;
					const userSnap = await this.getUserSnapshot();
					await this.applyGetAllSnapshot(userSnap.data, { includeProfiles: true });
					const missingShort = this._paramsMissingFromSnapshot(shortPeriod, userSnap.data)
						.filter((p) => p.id !== DeviceParameters.P71.id && p.id !== DeviceParameters.VOL.id && p.id !== DeviceParameters.NPS.id);
					if (missingShort.length > 0) {
						await this.getData(missingShort);
					}
					let volOk = false;
					try {
						await this.getData([DeviceParameters.VOL]);
						volOk = true;
					} catch (volErr) {
						this.log.error('Short timer SERVICE get/VOL: ' + volErr);
					}
					if (volOk) {
						try {
							await this.updateStatistics();
						} catch (err) {
							this.log.error('Statistics Error: ' + err);
						}
					}
					return true;
				}
				else {
					this.log.debug('Interface bussy during SHORT TIMER data request');
					await this.interfaceBusyWatchDog();	// check if bussy flag is still plausible
					return false;
				}
			}
			else {
				this.log.warn('Short Timer: Device request canceled becaus jam protection is running!');
			}
		}
		catch (err) {
			interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
			interfaceBusy = false;	// CLEAR flag that device interface is bussy
			throw new Error(err);
		}
	}

	/**
	 * Timer action
	 * [long]
	 */
	async long_TimerTick() {
		try {
			if (this._deviceRecoveryActive) {
				this.log.debug('device cooldown active, poll skipped');
				return false;
			}
			if(!hideTriggerMessages){this.log.info('Trigger: Long Timer');}
			// Check if main valve protection is not runneing
			if (!MainValveJammProtection_running) {
				if (moreMessages) {this.log.info('Long Timer tick'); }
				if (!interfaceBusy) {
					interfaceBusyCounter = 0;
					const userData = this._userSnapshot && this._userSnapshot.data;
					const factoryData = this._factorySnapshot && this._factorySnapshot.data;
					if (userData || factoryData) {
						this.log.debug('Long timer: apply cached snapshot(s)');
						if (userData) {
							await this.applyGetAllSnapshot(userData, { includeProfiles: false });
						}
						if (factoryData) {
							const factoryOnlyIds = [];
							for (let i = 0; i < longPeriode.length; i++) {
								const id = longPeriode[i].id;
								if (!this._snapshotHasValue(userData, id) && this._snapshotHasValue(factoryData, id)) {
									factoryOnlyIds.push(id);
								}
							}
							if (factoryOnlyIds.length > 0) {
								await this.applyGetAllSnapshot(factoryData, {
									onlyIds: factoryOnlyIds,
									includeProfiles: false,
								});
							}
						}
						const missingLong = [];
						for (let i = 0; i < longPeriode.length; i++) {
							const param = longPeriode[i];
							if (param.readParameter != null && param.readParameter == false) {
								continue;
							}
							if (this._snapshotHasValue(userData, param.id) || this._snapshotHasValue(factoryData, param.id)) {
								continue;
							}
							missingLong.push(param);
						}
						if (missingLong.length > 0) {
							await this.getData(missingLong);
						}
					} else {
						await this.getData(Object(longPeriode));
					}
					return true;
				}
				else {
					this.log.debug('Interface bussy during LONG TIMER data request');
					await this.interfaceBusyWatchDog();	// check if bussy flag is still plausible
					return false;
				}
			}
			else {
				this.log.warn('Long Timer: Device request canceled becaus jam protection is running!');
			}
		} catch (err) {
			interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
			interfaceBusy = false;	// CLEAR flag that device interface is bussy
			throw new Error(err);
		}
	}

	/**
	 * Timer action
	 * [very long]
	 */
	async very_long_TimerTick() {
		try {
			if (this._deviceRecoveryActive) {
				this.log.debug('device cooldown active, poll skipped');
				return false;
			}
			if(!hideTriggerMessages){this.log.info('Trigger: Very Long Timer');}
			// Check if main valve protection is not runneing
			if (!MainValveJammProtection_running) {
				if (moreMessages) {this.log.info('Very Long Timer tick'); }
				if (!interfaceBusy) {
					interfaceBusyCounter = 0;
					if (moreMessages) {this.log.info('FACTORY get/ALL snapshot'); }
					await this.updateHardnesFactorObject();
					const factorySnap = await this.getFactorySnapshot();
					await this.applyGetAllSnapshot(factorySnap.data, { includeProfiles: true });
					const remainingInit = this._paramsMissingFromSnapshot(initStates, factorySnap.data);
					if (remainingInit.length > 0) {
						this.log.debug('Very long individual reads: ' + remainingInit.map((p) => p.id).join(', '));
						await this.getData(remainingInit);
					}
					return true;

				}
				else {
					this.log.debug('Interface bussy during VERY LONG TIMER data request');
					await this.interfaceBusyWatchDog();	// check if bussy flag is still plausible
					return false;
				}
			}
			else {
				this.log.warn('Very Long Timer: Device request canceled becaus jam protection is running!');
			}
		} catch (err) {
			interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
			interfaceBusy = false;	// CLEAR flag that device interface is bussy
			throw new Error(err);
		}
	}

	/** checks plausibility of an set InterfaceBussy flag
	 * and resets flag after defined attempts.
	*/
	async interfaceBusyWatchDog() {
		try {
			if (interfaceBusyCounter >= interfaceBusyMaxBeforeReaset) {
				// we reste interfaceBusy Flag and Counter
				interfaceBusy = false;
				interfaceBusyCounter = 0;
				this.log.warn('\'interfaceBusy\' flag reset by watch dog');
			}
			else {
				// increase interfaceBusy counter
				interfaceBusyCounter++;
			}
		}
		catch (err) {
			this.log.error('[async checkInterfaceBussyPlausibility()] Error: ' + err);
		}
	}

	/**
	 * Updates the object containing Hardnes Factor calculation
	 */
	async updateHardnesFactorObject() {
		await this.setObjectNotExistsAsync(DeviceParameters.GHARDFACTOR.statePath + '.' + DeviceParameters.GHARDFACTOR.id, Object(DeviceParameters.GHARDFACTOR.objectdefinition));
		await this.setStateAsync(DeviceParameters.GHARDFACTOR.statePath + '.' + DeviceParameters.GHARDFACTOR.id, { val: this.config.factor_german_water_hardnes, ack: true });
	}

	/** True if the device answered with an HTTP 4xx status (request rejected, retrying the same request will not help). */
	_isHttpClientError(err) {
		const msg = String(err && err.message ? err.message : err);
		return /status code 4\d\d/.test(msg);
	}

	/** True if the error only says that the device is currently in cooldown (expected, not a new failure). */
	_isCooldownError(err) {
		return err != null && String(err && err.message ? err.message : err).indexOf('WAMO device cooldown active') !== -1;
	}

	_isDeviceTransportError(err) {
		if (!err) {
			return false;
		}
		if (err.response) {
			return false;
		}
		const msg = String(err.message || err).toLowerCase();
		if (msg.indexOf('cooldown') !== -1) {
			return false;
		}
		const code = String(err.code || (err.cause && err.cause.code) || '').toUpperCase();
		const transportCodes = {
			ECONNRESET: true,
			ECONNREFUSED: true,
			ECONNABORTED: true,
			ETIMEDOUT: true,
			ESOCKETTIMEDOUT: true,
			EHOSTUNREACH: true,
			ENETUNREACH: true,
			ENOTFOUND: true,
			EAI_AGAIN: true,
			EPIPE: true,
			EHOSTDOWN: true,
			ENETDOWN: true,
			ERR_NETWORK: true,
			UND_ERR_CONNECT_TIMEOUT: true,
			UND_ERR_SOCKET: true,
			UND_ERR_HEADERS_TIMEOUT: true,
			UND_ERR_BODY_TIMEOUT: true
		};
		if (transportCodes[code]) {
			return true;
		}
		if (msg.indexOf('timeout') !== -1) {
			return true;
		}
		if (msg.indexOf('socket hang up') !== -1) {
			return true;
		}
		if (msg.indexOf('econnreset') !== -1) {
			return true;
		}
		if (msg.indexOf('econnrefused') !== -1) {
			return true;
		}
		if (msg.indexOf('ehostunreach') !== -1) {
			return true;
		}
		if (msg.indexOf('enetunreach') !== -1) {
			return true;
		}
		if (msg.indexOf('network error') !== -1) {
			return true;
		}
		if (msg.indexOf('socket disconnected') !== -1) {
			return true;
		}
		if (err.isAxiosError && err.request && !err.response) {
			return true;
		}
		return false;
	}

	_onDeviceTransportError() {
		if (this._isUnloading) {
			return;
		}
		if (this._deviceRecoveryProbeRunning) {
			return;
		}
		if (this._deviceRecoveryActive) {
			return;
		}
		this._deviceRecoveryActive = true;
		this._deviceCooldownUntil = Date.now() + DEVICE_COOLDOWN_MS;
		this.log.warn('WAMO communication error - entering 60s cooldown');
		this._scheduleRecoveryProbe();
	}

	_clearDeviceRecovery() {
		this._deviceRecoveryActive = false;
		this._deviceCooldownUntil = 0;
		if (this._deviceRecoveryTimerId != null) {
			try { this.clearTimeout(this._deviceRecoveryTimerId); } catch (err) { this.log.debug('clear recovery timer: ' + err); }
			this._deviceRecoveryTimerId = null;
		}
	}

	_extendDeviceCooldownAfterFailedProbe() {
		if (this._isUnloading) {
			return;
		}
		this._deviceRecoveryActive = true;
		this._deviceCooldownUntil = Date.now() + DEVICE_COOLDOWN_MS;
		this.log.warn('Recovery probe failed - extending cooldown by 60s');
		this._scheduleRecoveryProbe();
	}

	_scheduleRecoveryProbe() {
		if (this._isUnloading) {
			return;
		}
		if (this._deviceRecoveryTimerId != null) {
			try { this.clearTimeout(this._deviceRecoveryTimerId); } catch (err) { this.log.debug('reschedule recovery timer: ' + err); }
			this._deviceRecoveryTimerId = null;
		}
		const delayMs = Math.max(0, this._deviceCooldownUntil - Date.now());
		this._deviceRecoveryTimerId = this.setTimeout(() => {
			this._deviceRecoveryTimerId = null;
			if (this._isUnloading) {
				return;
			}
			this._runRecoveryProbe().catch((err) => {
				this.log.debug('Recovery probe error: ' + (err && err.message ? err.message : err));
			});
		}, delayMs);
	}

	async _waitForDeviceRecovery() {
		while (this._deviceRecoveryActive) {
			let waitMs = 200;
			if (Date.now() < this._deviceCooldownUntil) {
				waitMs = Math.min(1000, Math.max(50, this._deviceCooldownUntil - Date.now()));
			}
			await this.delay(waitMs);
		}
	}

	async _runRecoveryProbe() {
		if (this._isUnloading) {
			return;
		}
		if (this._deviceRecoveryProbeRunning) {
			return;
		}
		if (!this._deviceRecoveryActive) {
			return;
		}
		if (Date.now() < this._deviceCooldownUntil) {
			this._scheduleRecoveryProbe();
			return;
		}
		this._deviceRecoveryProbeRunning = true;
		try {
			if (this._isUnloading) {
				return;
			}
			const ok = await this.devicePing();
			if (this._isUnloading) {
				return;
			}
			if (ok) {
				this._clearDeviceRecovery();
				this.log.info('WAMO communication recovered');
			} else {
				this._extendDeviceCooldownAfterFailedProbe();
			}
		} catch (err) {
			if (!this._isUnloading) {
				this._extendDeviceCooldownAfterFailedProbe();
			}
			this.log.debug('Recovery probe exception: ' + (err && err.message ? err.message : err));
		} finally {
			this._deviceRecoveryProbeRunning = false;
		}
	}

	/**
	 * True only for async continuations of the currently running device job.
	 * Independent callers (other timers, onStateChange) have no store.
	 */
	_inDeviceJob() {
		return this._deviceJobStorage.getStore() != null;
	}

	/**
	 * Run an exclusive logical operation against the WAMO main device.
	 * Nested calls in the same async job context run immediately (no second lock / no deadlock).
	 * Independent callers are always queued on _deviceJobChain.
	 * A rejected job does not block later jobs.
	 * @param {() => Promise<any>} fn
	 */
	async runDeviceJob(fn, options) {
		if (this._inDeviceJob()) {
			return fn();
		}
		const priority = !!(options && options.priority);
		return new Promise((resolve, reject) => {
			const job = { fn: fn, resolve: resolve, reject: reject, priority: priority };
			if (priority) {
				// before all waiting normal jobs, behind already waiting priority jobs
				let idx = this._jobQueue.findIndex((j) => !j.priority);
				if (idx < 0) { idx = this._jobQueue.length; }
				this._jobQueue.splice(idx, 0, job);
			} else {
				this._jobQueue.push(job);
			}
			this._pumpDeviceJobs();
		});
	}

	/** Runs queued device jobs one after another. A failing job does not block later jobs. */
	async _pumpDeviceJobs() {
		if (this._jobRunning) {
			return;
		}
		this._jobRunning = true;
		try {
			while (this._jobQueue.length > 0) {
				const job = this._jobQueue.shift();
				try {
					const result = await this._deviceJobStorage.run({ priority: job.priority }, job.fn);
					job.resolve(result);
				} catch (err) {
					job.reject(err);
				}
			}
		} finally {
			this._jobRunning = false;
		}
	}

	/** True inside a job that was started with priority (valve commands). */
	_inPriorityJob() {
		const store = this._deviceJobStorage.getStore();
		return store != null && store.priority === true;
	}

	/** Priority commands are retried quickly on transport errors (socket hang up etc.). */
	async _deviceRequestRetry(path, retries) {
		let lastErr = null;
		for (let attempt = 0; attempt <= retries; attempt++) {
			try {
				return await this.deviceRequest(path);
			} catch (err) {
				lastErr = err;
				if (!this._isDeviceTransportError(err) || attempt === retries) {
					throw err;
				}
				this.log.warn('Priority command ' + path + ' failed (' + (err && err.message ? err.message : err) + '), retry ' + String(attempt + 1) + '/' + String(retries));
				await this.delay(500);
			}
		}
		throw lastErr;
	}

	/**
	 * Wait until at least DEVICE_HTTP_MIN_GAP_MS have passed since the last main-device HTTP attempt.
	 */
	async _waitDeviceHttpGap() {
		if (!this._deviceLastHttpAt) {
			return;
		}
		const elapsed = Date.now() - this._deviceLastHttpAt;
		if (elapsed < DEVICE_HTTP_MIN_GAP_MS) {
			await this.delay(DEVICE_HTTP_MIN_GAP_MS - elapsed);
		}
	}

	/**
	 * Serialised HTTP GET against syrApiClient, with a minimum gap before every attempt
	 * (success and failure). Must not be used for Floor Sensor clients.
	 * @param {string} urlPath
	 */
	async deviceRequest(urlPath) {
		const exec = async () => {
			if (this.syrApiClient == null) {
				throw new Error('syrApiClient is not initialized!');
			}
			const path = String(urlPath);
			const isProbeGet = this._deviceRecoveryProbeRunning && path === 'get/';
			const isClrAdm = path === 'clr/' + Parameter_Clear_SERVICE_FACTORY_Mode;
			if (this._deviceRecoveryActive && !isProbeGet && !isClrAdm && !this._inPriorityJob()) {
				throw new Error('WAMO device cooldown active');
			}
			await this._waitDeviceHttpGap();
			try {
				const response = await this.syrApiClient.get(urlPath);
				if (this._deviceRecoveryActive && this._inPriorityJob() && response && response.status === 200) {
					this._clearDeviceRecovery();
					this.log.info('WAMO communication recovered (priority command got through)');
				}
				return response;
			} catch (err) {
				if (this._isDeviceTransportError(err)) {
					this._onDeviceTransportError();
				}
				throw err;
			} finally {
				this._deviceLastHttpAt = Date.now();
			}
		};
		if (this._inDeviceJob()) {
			return exec();
		}
		return this.runDeviceJob(() => exec());
	}

	/**
	 * Checks if device is present by sending Request to the base url + /get
	 * if present, device returns an Error Message in json Format
	 * @returns true if device is present, false if not
	 */
	async devicePing() {
		if (!this._inDeviceJob()) {
			return this.runDeviceJob(() => this.devicePing());
		}
		interfaceBusy = true; // to informe other timer calls that the can't perfromn request and therefore have to skipp.

		if (moreMessages) {this.log.info('async devicePing() -> hit'); }
		try {
			if (this.syrApiClient != null) {
				this.log.debug('this.syrApiClientbaseURL: ' + String(this.syrApiClient.defaults.baseURL));
				this.log.debug('this.syrApiClientbaseURL: ' + String(this.syrApiClient.defaults.timeout));
				this.log.debug('this.syrApiClientbaseURL: ' + String(this.syrApiClient.defaults.responseType));

				const deviceResponse = await this.deviceRequest('get/');

				if (deviceResponse.status === 200) {
					NetworkDevices.LeakageDevice_responding = true;
					this.setInstanceLED();
					if (apiResponseInfoMessages) {this.log.info('syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }
					interfaceBusy = false; // to informe other timer calls that they can perform request to the device.
					interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
					return true;
				} else {
					NetworkDevices.LeakageDevice_responding = true;
					this.setInstanceLED();
					this.log.error('Axios response.status: ' + String(deviceResponse.status) + ' ' + String(deviceResponse.statusText));
					interfaceBusy = false;
					if (!this._deviceRecoveryActive) {
						this.log.warn('device ping delay successfull response ...');
						await this.delay(delay_reconnection * 1000);
					}
					return false;
				}
			} else {
				NetworkDevices.LeakageDevice_responding = false;
				this.setInstanceLED();
				throw new Error('syrApiClient is not initialized!');
			}
		} catch (err) {
			interfaceBusy = false;
			interfaceBusyCounter = 0;
			this.log.error(String(err));
			if (!this._deviceRecoveryActive && !this._isDeviceTransportError(err)) {
				this.log.warn('device ping delay on response error ...');
				await this.delay(delay_reconnection * 1000);
			}
			return false;
		}
	}

	/**
	* getting data from device according DeviceParameter Array
	* @param {Object[]} deviceParametersToGet - Array of DeviceParameters Objects
	*/
	async getData(deviceParametersToGet) {
		let parNumber = 0;
		try {
			// iterate through all requested Parameters
			for (let i = 0; i < deviceParametersToGet.length; i++) {
				if(deviceParametersToGet[i].readParameter != null && deviceParametersToGet[i].readParameter == false){continue;} // Skipp reading this parameter

				parNumber = i;
				let DeviceParameterReturn = null;
				let gotDeviceParameter = false;
				let readAttempts = 0;
				let skipThisParameter = false;
				while (!gotDeviceParameter && !skipThisParameter) {
					if (this._deviceRecoveryActive) {
						throw new Error('WAMO device cooldown active');
					}
					readAttempts++;
					// Read out parameter from device
					try {
						DeviceParameterReturn = await this.get_DeviceParameter(deviceParametersToGet[i]);
						gotDeviceParameter = true;
						// Data received
					}
					catch (err) {
						if (this._isCooldownError(err)) {
							this.log.debug('async getData(' + deviceParametersToGet[i].id + ') skipped: ' + err);
						} else {
							this.log.error('async getData(' + deviceParametersToGet[i].id + ', ' + this.config.device_ip + ':' + this.config.device_port + ' ERROR: ' + err);
						}
						if (this._isDeviceTransportError(err) || this._deviceRecoveryActive) {
							throw err;
						}
						// The device rejected the request (HTTP 4xx) or the parameter keeps failing:
						// retrying forever only hammers the device, so skip this parameter for this round.
						if (this._isHttpClientError(err) || readAttempts >= 3) {
							skipThisParameter = true;
							if (!this._skippedParamWarned) { this._skippedParamWarned = new Set(); }
							if (!this._skippedParamWarned.has(deviceParametersToGet[i].id)) {
								this._skippedParamWarned.add(deviceParametersToGet[i].id);
								this.log.warn('getData(' + deviceParametersToGet[i].id + ') skipped after ' + String(readAttempts) + ' attempt(s): ' + err);
							}
							break;
						}
						await this.delay(1000 * readAttempts);
						// is device available?
						while (!await this.devicePing()) {
							if (this._deviceRecoveryActive) {
								throw new Error('WAMO device cooldown active');
							}
							this.log.warn('waiting till device becomes available again ...');
						}
					}
				}
				if (skipThisParameter) { continue; }
				if (this._skippedParamWarned) { this._skippedParamWarned.delete(deviceParametersToGet[i].id); }
				// Update object states
				try {
					if (DeviceParameterReturn == null) {
						this.log.debug('Device parameter returned NULL -> skipped');
					} else {
						await this.updateState(deviceParametersToGet[i], DeviceParameterReturn);
					}
				}
				catch (err) {
					// something went wrong during state update
					this.log.error('Error [updateState] (' + deviceParametersToGet[i].id + ', ' + DeviceParameterReturn + ') within [getData] ERROR: ' + err);
				}
			}
			return true;
		} catch (err) {
			// something else and unhandled went wrong
			if (this._isCooldownError(err)) {
				this.log.debug('getData(deviceParametersToGet) aborted at ID ' + deviceParametersToGet[parNumber].id + ': ' + err);
			} else {
				this.log.error('getData(deviceParametersToGet) -> somthing else went wrong at ID ' + deviceParametersToGet[parNumber].id + '! ERROR: ' + err);
			}
			throw new Error(err);
		}
	}

	/**
	 * Creating device object and all channel objects
	 * @returns true OR error
	 */
	async initDevicesAndChanels() {
		this.log.info('creating channel objects ...');
		try {
			try {
				await this.setObjectNotExistsAsync('Device', {
					type: 'device',
					common: {
						name: 'Device'
					},
					native: {}
				});
				this.log.debug('[async initDevicesAndChanels()] Device object created');
			} catch (err) {
				this.log.error('[async initDevicesAndChanels()] ERROR Device: ]' + err);
			}

			for (const key in adapterChannels) {
				try {
					await this.setObjectNotExistsAsync(String(adapterChannels[key].path), adapterChannels[key].channel);
					this.log.debug('Channel ' + String(adapterChannels[key].path) + ' created');
				} catch (err) {
					this.log.error('[async initDevicesAndChanels()] ERROR Channel: ]' + err);
				}
			}
			return true;
		} catch (err) {
			throw new Error(err);
		}
	}


	/**
	 * Creating FloorSensor object and all channel objects
	 * @param number - number of Floor sensor
	 * @returns true OR error
	 */
	async initFloorsensorAndChanels(numberFloorSensor) {
		this.log.info('creating channel objects for FloorSensor ' + String(numberFloorSensor) + ' ...');
		try {
			try {
				await this.setObjectNotExistsAsync(channelsRootNameFS + '.' + String(numberFloorSensor), {
					type: 'device',
					common: {
						name: '1'
					},
					native: {}
				});
				this.log.debug('[async initFloorsensorAndChanels(numberFloorSensor)]' + channelsRootNameFS + '.' + String(numberFloorSensor) + ' object created');
			} catch (err) {
				this.log.error('[async initFloorsensorAndChanels(numberFloorSensor)] ERROR' + channelsRootNameFS + '.' + String(numberFloorSensor) + ' ' + err);
			}

			for (const key in AdapterChannelsFS) {
				try {
					await this.setObjectNotExistsAsync(String(AdapterChannelsFS[key].path.replace('.X.', '.' + String(numberFloorSensor) + '.')), AdapterChannelsFS[key].channel);
					this.log.debug('Channel ' + String(AdapterChannelsFS[key].path.replace('.X.', '.' + String(numberFloorSensor) + '.')) + ' created');
				} catch (err) {
					this.log.error('[async initFloorsensorAndChanels(numberFloorSensor)] ERROR Channel: ]' + err);
				}
			}
			return true;
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * Creating all object in order to avoid the function createObjectifnot exists in later states
	 * @returns true OR error
	 */
	async createAlloObjects() {
		try {
			if(moreMessages){this.log.info('creating state objects ...');}
			// Creating device parameter states
			for (const key in DeviceParameters) {
				const stateID = String(DeviceParameters[key].statePath) + '.' + String(DeviceParameters[key].id);
				try {
					// do we need to crate this object on startup?
					if (DeviceParameters[key].createOnStartup) {
						await this.setObjectNotExistsAsync(stateID, DeviceParameters[key].objectdefinition);
						this.log.debug('State: "' + stateID + '" created');
						// creating matching RAW State objects
						await this.createRawStateObject(DeviceParameters[key], adapterChannels.DeviceRawData.path);
						this.log.debug('Raw State: "' + stateID + '" created');
					}
				} catch (err) {
					this.log.error('[async createAlloObjects()] STATE: ' + stateID + ' ERROR: ' + err);
				}
			}

			// Creating calculated states
			for (const key in calculatedStates) {
				const stateID = String(calculatedStates[key].statePath) + '.' + String(calculatedStates[key].id);
				try {
					// do we need to crate this object on startup?
					if (calculatedStates[key].createOnStartup) {
						await this.setObjectNotExistsAsync(stateID, calculatedStates[key].objectdefinition);
						this.log.debug('State: "' + stateID + '" created');
					}
				} catch (err) {
					this.log.error('[async createAlloObjects()] STATE: ' + stateID + ' ERROR: ' + err);
				}
			}

			// Creating statistic states
			for (const key in StatisticStates) {
				const stateID = String(StatisticStates[key].statePath) + '.' + String(StatisticStates[key].id);
				try {
					// do we need to crate this object on startup?
					if (StatisticStates[key].createOnStartup) {
						await this.setObjectNotExistsAsync(stateID, StatisticStates[key].objectdefinition);
						this.log.debug('State: "' + stateID + '" created');
					}
				} catch (err) {
					this.log.error('[async createAlloObjects()] STATE: ' + stateID + ' ERROR: ' + err);
				}
			}

			this.log.debug('creating state objects -> done');
		}
		catch (err) { this.log.error('ERROR at async createAlloObjects(): ' + err); }
	}

	/**
	 * Creating all object in order to avoid the function createObjectifnot exists in later states
	 * @param number - number of Floor sensor
	 * @returns true OR error
	 */
	async createAlloFloorsensorObjects(numberFloorSensor) {
		try {
			if(moreMessages){this.log.info('creating Floor Sensor ' + String(numberFloorSensor) + ' state objects ...');}
			// Creating device parameter states
			for (const key in DeviceParametersFS) {
				const stateID = String(DeviceParametersFS[key].statePath.replace('.X.', '.' + String(numberFloorSensor) + '.')) + '.' + String(DeviceParametersFS[key].id);
				try {
					// do we need to crate this object on startup?
					if (DeviceParametersFS[key].createOnStartup) {
						await this.setObjectNotExistsAsync(stateID, DeviceParametersFS[key].objectdefinition);
						this.log.debug('State: "' + stateID + '" created');
						// creating matching RAW State objects
						await this.createRawStateObject(DeviceParametersFS[key], AdapterChannelsFS.DeviceRawData.path.replace('.X.', '.' + String(numberFloorSensor) + '.'));
						this.log.debug('Raw State: "' + stateID + '" created');
					}
				} catch (err) {
					this.log.error('[async createAlloFloorsensorObjects(numberFloorSensor)] STATE: ' + stateID + ' ERROR: ' + err);
				}
			}

			this.log.debug('creating state objects -> done');
		}
		catch (err) { this.log.error('ERROR at async createAlloFloorsensorObjects(numberFloorSensor): ' + err); }
	}

	/**
	 * this method creats the sate object for the RAW value
	 * of the handed over device parameter
	 * @param {*} DeviceParameter - DeviceParameter Object
	 * @param string - path to raw data channel
	 */
	async createRawStateObject(DeviceParameter, RawDataChannelPath) {
		try {
			// do we need a raw object for this state
			if (DeviceParameter.saveRawData) {

				// basic RAW object definition
				const raw_objectdefinition = {
					type: 'state',
					common: {
						name: DeviceParameter.objectdefinition.common.name,
						type: 'string',
						unit: null,
						role: 'json',
						read: true,
						write: false
					},
					native: {}
				};
				await this.setObjectNotExistsAsync(RawDataChannelPath + '.' + DeviceParameter.id, Object(raw_objectdefinition));
			}
		}
		catch (err) {
			this.log.error('ERROR at async createRawStateObject(DeviceParameter, DeviceCannels): Parameter ID = ' + String(DeviceParameter.id) + ' ERROR: ' + err);
		}
	}

	/**
	 * This methode creates state objects
	 * accordung to persence of sensors
	 */
	async createSensorSpecificObjects() {
		if(moreMessages){this.log.info('creating sensor related objects ...');}
		for (let i = 0; i < sensorPresence.length; i++) {
			let precence_return_value = null;
			switch (sensorPresence[i].id) {
				case 'CSD':	// conductivity sensor
					precence_return_value = await this.getStateAsync(sensorPresence[i].statePath + '.' + sensorPresence[i].id);
					if (precence_return_value != null) {
						this.log.debug('CSD presence return value: ' + String(precence_return_value.val));
						if (parseInt(String(precence_return_value.val)) === 0) {
							// Sensor is present
							sensor_conductivity_present = true;
							this.log.info('Coductivity sensor is present');
							try {
								// create Object for conductivity value
								await this.setObjectNotExistsAsync(DeviceParameters.CND.statePath + '.' + DeviceParameters.CND.id, Object(DeviceParameters.CND.objectdefinition));
								// create RAW data object if needed
								if (DeviceParameters.CND.saveRawData) {
									// basic RAW object definition
									const raw_objectdefinition = {
										type: 'state',
										common: {
											name: DeviceParameters.CND.objectdefinition.common.name,
											type: 'string',
											unit: null,
											role: 'json',
											read: true,
											write: false
										},
										native: {}
									};
									await this.setObjectNotExistsAsync(adapterChannels.DeviceRawData.path + '.' + DeviceParameters.CND.id, Object(raw_objectdefinition));
								}
							}
							catch (err) {
								this.log.error('[async createSensorSpecificObjects()] Error case \'CSD\' ERROR: ' + err);
							}
						}
						else {
							// Sensor is not present
							sensor_conductivity_present = false;
							this.log.info('Conductivity sensor not present');
						}
					}
					break;

				case 'TSD':	// temperature sensor
					precence_return_value = await this.getStateAsync(sensorPresence[i].statePath + '.' + sensorPresence[i].id);
					if (precence_return_value != null) {
						this.log.debug('TSD presence return value: ' + String(precence_return_value.val));
						if (parseInt(String(precence_return_value.val)) === 0) {
							// Sensor is present
							sensor_temperature_present = true;
							this.log.info('Temperature sensor is present');
							try {
								// create Object for temperature value
								await this.setObjectNotExistsAsync(DeviceParameters.CEL.statePath + '.' + DeviceParameters.CEL.id, Object(DeviceParameters.CEL.objectdefinition));
								// create RAW data object if needed
								if (DeviceParameters.CEL.saveRawData) {
									// basic RAW object definition
									const raw_objectdefinition = {
										type: 'state',
										common: {
											name: DeviceParameters.CEL.objectdefinition.common.name,
											type: 'string',
											unit: null,
											role: 'json',
											read: true,
											write: false
										},
										native: {}
									};
									await this.setObjectNotExistsAsync(adapterChannels.DeviceRawData.path + '.' + DeviceParameters.CEL.id, Object(raw_objectdefinition));
								}
							}
							catch (err) {
								this.log.error('[async createSensorSpecificObjects()] Error case \'TSD\' ERROR: ' + err);
							}
						}
						else {
							// Sensor is not present
							sensor_temperature_present = false;
							this.log.info('Temperature sensor not present');
						}
					}
					break;

				case 'PSD':	// pressure sensor
					precence_return_value = await this.getStateAsync(sensorPresence[i].statePath + '.' + sensorPresence[i].id);
					if (precence_return_value != null) {
						this.log.debug('TSD presence return value: ' + String(precence_return_value.val));
						if (parseInt(String(precence_return_value.val)) === 0) {
							// Sensor is present
							sensor_pressure_present = true;
							this.log.info('Pressure sensor is present');
							try {
								// create Object for pressure value
								await this.setObjectNotExistsAsync(DeviceParameters.BAR.statePath + '.' + DeviceParameters.BAR.id, Object(DeviceParameters.BAR.objectdefinition));
								// create RAW data object if needed
								if (DeviceParameters.BAR.saveRawData) {
									// basic RAW object definition
									const raw_objectdefinition = {
										type: 'state',
										common: {
											name: DeviceParameters.BAR.objectdefinition.common.name,
											type: 'string',
											unit: null,
											role: 'json',
											read: true,
											write: false
										},
										native: {}
									};
									await this.setObjectNotExistsAsync(adapterChannels.DeviceRawData.path + '.' + DeviceParameters.BAR.id, Object(raw_objectdefinition));
								}
							}
							catch (err) {
								this.log.error('[async createSensorSpecificObjects()] Error case \'TSD\' ERROR: ' + err);
							}
						}
						else {
							// Sensor is not present
							sensor_pressure_present = false;
							this.log.info('Pressure sensor not present');
						}
					}
					break;

				default:
					this.log.warn('[async createSensorSpecificObjects()] Sensor type "' + sensorPresence[i].id + '" not recognised');
			}
		}

		// do we have conductivity AND temperature sensor present?
		if (sensor_conductivity_present && sensor_temperature_present) {
			// then we nedd additional calculated objects

			// create object for "compensated conductivity" value
			await this.setObjectNotExistsAsync(calculatedStates.conductivityEC25.statePath + '.' + calculatedStates.conductivityEC25.id, Object(calculatedStates.conductivityEC25.objectdefinition));

			// create object for "German water hardness" value
			await this.setObjectNotExistsAsync(calculatedStates.germanWaterHardness.statePath + '.' + calculatedStates.germanWaterHardness.id, Object(calculatedStates.germanWaterHardness.objectdefinition));
		}
	}

	/**
	 * get data of all profiles from the device
	 */
	async getDeviceProfilesData() {
		try {
			this.log.debug('reading profiles ...');

			if (moreMessages) {this.log.info('reading device profiles'); }
			// alle 8 möglichen Profile durchlaufen
			for (let ProfileNumber = 1; ProfileNumber < 9; ProfileNumber++) {

				this.log.debug('[async getDeviceProfilesData(DeviceIP, DevicePort)] Profil ' + ProfileNumber);

				const listOfParameter = [
					'Device.Profiles.' + String(ProfileNumber) + '.PA' + String(ProfileNumber),
					'Device.Profiles.' + String(ProfileNumber) + '.PN' + String(ProfileNumber),
					'Device.Profiles.' + String(ProfileNumber) + '.PV' + String(ProfileNumber),
					'Device.Profiles.' + String(ProfileNumber) + '.PT' + String(ProfileNumber),
					'Device.Profiles.' + String(ProfileNumber) + '.PF' + String(ProfileNumber),
					'Device.Profiles.' + String(ProfileNumber) + '.PM' + String(ProfileNumber),
					'Device.Profiles.' + String(ProfileNumber) + '.PR' + String(ProfileNumber),
					'Device.Profiles.' + String(ProfileNumber) + '.PB' + String(ProfileNumber),
					'Device.Profiles.' + String(ProfileNumber) + '.PW' + String(ProfileNumber)];

				this.log.debug(`[getDeviceProfilesData()] Profil ` + ProfileNumber);
				for (const stateID of listOfParameter) {
					const parameterIDs = stateID.split('.');
					this.log.debug('current Parameter ID: ' + parameterIDs[parameterIDs.length - 1]);
					let result = null;
					try {
						result = await this.get_DevieProfileParameter(ProfileNumber, parameterIDs[parameterIDs.length - 1]);
						this.log.debug('[' + parameterIDs[parameterIDs.length - 1] + '] : ' + String(JSON.stringify(result)));
					}
					catch (err) {
						this.log.error('getDeviceProfilesData -> Error from get_DevieProfileParameter Profile Number:' + String(ProfileNumber) + ' ParameterID:' + String(parameterIDs[parameterIDs.length - 1] + ' | ERROR: ' + err));
					}
					try {
						await this.UpdateProfileState(ProfileNumber, stateID, result);
						this.log.debug('Profil ' + ProfileNumber + ' Parameter ' + parameterIDs[parameterIDs.length - 1]);
					}
					catch (err) {
						this.log.error('getDeviceProfilesData -> Error from UpdateProfileState -> Profile Number:' + String(ProfileNumber) + ' stateID:' + String(stateID) + ' ParameterID:' + String(parameterIDs[parameterIDs.length - 1] + ' | ERROR: ' + err));
					}
				}
			}
			this.log.debug('reading profiles ... done');
			return true;
		} catch (err) {
			this.log.error(err.message);
			throw new Error(err);
		}
	}

	/**
	 * updates states value to DeviceParameter
	 * @param {Object} deviceParameterToUpdate - DeviceParameter Object
	 * @param {JSON} deviceValue - JSON return value from Device eg {"getCND": "269"}
	 */
	async updateState(deviceParameterToUpdate, deviceValue) {
		try {

			let cur_ParameterID;	// Parameter ID
			let cur_StatePath;		// State Path

			// determin parameter ID, if not defined, throw Error and return
			if (deviceParameterToUpdate == null) { throw new Error('[async updateState(deviceParameterToUpdate, deviceValue)] deviceParameterToUpdate is null'); }

			if ('id' in deviceParameterToUpdate) {
				if (deviceParameterToUpdate.id == null || deviceParameterToUpdate.id == '') { throw new Error(String(deviceParameterToUpdate) + ' [async updateState(deviceParameterToUpdate, deviceValue)] has no valid [id] key (null or empty)'); }
				cur_ParameterID = deviceParameterToUpdate.id;
				this.log.debug('id key Value is: ' + cur_ParameterID);
			} else {
				throw new Error(String(deviceParameterToUpdate) + ' [async updateState(deviceParameterToUpdate, deviceValue)] has no [id] key');
			}

			// determin state path -> if not defined, throw Error and return
			if ('statePath' in deviceParameterToUpdate) {
				if (deviceParameterToUpdate.statePath == null || deviceParameterToUpdate.statePath == '') { throw new Error(String(deviceParameterToUpdate) + ' [async updateState(deviceParameterToUpdate, deviceValue)] has no valid (statePath) key'); }
				cur_StatePath = deviceParameterToUpdate.statePath;
				this.log.debug('(statePath) key Value is: ' + cur_StatePath);
			} else {
				throw new Error(String(deviceParameterToUpdate) + ' [async updateState(deviceParameterToUpdate, deviceValue)] has no id statePath');
			}

			// Path for state object
			const state_ID = cur_StatePath + '.' + cur_ParameterID;

			// clear flag to signalize to skip some later operations
			let skip = false;

			// checking if we deal with parameters which need to skip some later operations
			if (cur_ParameterID === DeviceParameters.CND.id && sensor_conductivity_present === false) { skip = true; }
			else if (cur_ParameterID === DeviceParameters.BAR.id && sensor_pressure_present === false) { skip = true; }
			else if (cur_ParameterID === DeviceParameters.CEL.id && sensor_temperature_present === false) { skip = true; }

			// do we need to skip this parameter?
			if (skip) {
				// sensor for this parameter is not present in the system ... return
				this.log.debug('Sensor not Present ... skipped');
				return true;
			}

			// save RAW State
			if (deviceParameterToUpdate.saveRawData) {
				try {
					this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + cur_ParameterID, { val: JSON.stringify(deviceValue), ack: true });
				}
				catch (err) {
					this.log.warn('[async updateState(deviceParameterToUpdate, deviceValue)] ERROR saving RAW state. State ID=' + String(adapterChannels.DeviceRawData.path + '.' + cur_ParameterID) + ' Value=' + String(deviceValue)) + ' maybe object dose not exist. -> creating object ... | ERROR: ' + err;
				}
			}
			//=========================

			// convert into final value
			let finalValue;
			try {
				finalValue = await this.convertDeviceReturnValue(deviceParameterToUpdate.id, deviceValue['get' + deviceParameterToUpdate.id]);
				this.log.debug('finalValue = ' + String(finalValue));
			}
			catch (err) {
				this.log.error('[async updateState(deviceParameterToUpdate, deviceValue)] Error: ' + String(err));
				throw new Error(err);
			}

			switch (deviceParameterToUpdate.objectdefinition.common.type) {
				case 'number':	// handle as number
					this.log.debug('[async updateState(deviceParameterToUpdate, deviceValue)] value is NUMBER');
					try {
						// trying to write value into state object
						this.log.debug('deviceParameterToUpdate.objectdefinition.common.type = ' + deviceParameterToUpdate.objectdefinition.common.type);
						this.setStateAsync(state_ID, { val: parseFloat(String(finalValue)), ack: true });
					}
					catch (err) {
						this.log.error('[async updateState(deviceParameterToUpdate, deviceValue)]: State "' + String(deviceParameterToUpdate.id) + '" couldn\'t be saved ERROR: ' + err);
					}
					break;
				default:	// handle as string
					this.log.debug('[async updateState(deviceParameterToUpdate, deviceValue)] value is STRING');
					try {
						this.log.debug('deviceParameterToUpdate.objectdefinition.common.type = ' + deviceParameterToUpdate.objectdefinition.common.type);
						this.setStateAsync(state_ID, { val: String(finalValue), ack: true });
					}
					catch (err) {
						this.log.warn('[async updateState(deviceParameterToUpdate, deviceValue)]: State "' + String(deviceParameterToUpdate.id) + '" couldn\'t be saved ERROR: ' + err);
					}
			}
			if (deviceParameterToUpdate.objectdefinition.common.unit !== null) {
				this.log.debug('[async updateState(deviceParameterToUpdate, deviceValue)] info: ' + String(cur_StatePath) + ' ' + String(cur_ParameterID) + ' ' + String(finalValue) + ' ' + String(deviceParameterToUpdate.objectdefinition.common.unit));
			}
			else {
				this.log.debug('[async updateState(deviceParameterToUpdate, deviceValue)] info: ' + String(cur_StatePath) + ' ' + String(cur_ParameterID) + ' ' + String(finalValue));
			}
			return true;
		} catch (err) {
			this.log.error('[async updateState(deviceParameterToUpdate, deviceValue)] Error: ' + String(err));
			throw new Error(err);
		}
	}

	/**
	 * returns a globalised value if defined in the parameter Structure
	 * @param {object} ParameterObject - DeviceParameter Object
	 * @param {JSON} value - JSON return value from Device eg {"getCND": "269"}
	 * @returns translated result value or NULL if ther is no translation
	 */
	async getGlobalisedValue(ParameterObject, value) {
		try {
			let result;

			if ('rangevalues' in ParameterObject) {	// do we have globalised values?
				if (String(value) in ParameterObject.rangevalues) {	// ist the current value globalised?
					if (SystemLanguage in ParameterObject.rangevalues[String(value)]) { // value in current system language available?
						result = ParameterObject.rangevalues[String(value)][SystemLanguage]; // OK we take it
					}
					else {
						this.log.debug('Parameter id : ' + String(ParameterObject.id) + ' value is not globalised');
						result = null;
					}
				} else {
					this.log.debug('Parameter id: ' + String(ParameterObject.id) + ' value is not globalised');
					result = null;
				}
			} else {
				this.log.debug('Parameter id: ' + String(ParameterObject.id) + ' value is not globalised');
				result = null;
			}
			return result;
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * here we convert the raw values from the device
	 * into the final values for the states
	 * @param {string} valueKey - State ID value out of the DeviceParameter
	 * @param {any} value - value to convert
	 * @returns final value or an error
	 */
	async convertDeviceReturnValue(valueKey, value) {
		try {
			let finalValue;
			switch (String(valueKey)) {
				case DeviceParameters.UNI.id:	// UNI - Units
					finalValue = await this.getGlobalisedValue(DeviceParameters.UNI, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.UNI, finalValue); }
					break;
				case DeviceParameters.LNG.id:	// LNG - Language
					finalValue = await this.getGlobalisedValue(DeviceParameters.LNG, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.LNG, finalValue); }
					break;
				case DeviceParameters.PRN.id: 	// PRN - available profiles
					finalValue = await this.getGlobalisedValue(DeviceParameters.PRN, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = parseInt(value);
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.PRN, finalValue); }
					break;
				case DeviceParameters.PRF.id: 	// PRF - selected profile
					finalValue = await this.getGlobalisedValue(DeviceParameters.PRF, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = parseInt(value);
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.PRF, finalValue); }
					break;
				case DeviceParameters.TSD.id:	// TSD - Temp sensor present
					if (parseInt(value) == 0) { sensor_temperature_present = true; } else { sensor_temperature_present = false; }
					finalValue = await this.getGlobalisedValue(DeviceParameters.TSD, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.TSD, finalValue); }
					break;
				case DeviceParameters.CSD.id:	// CSD - conductivity sensor present
					if (parseInt(value) == 0) { sensor_conductivity_present = true; } else { sensor_conductivity_present = false; }
					finalValue = await this.getGlobalisedValue(DeviceParameters.CSD, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.CSD, finalValue); }
					break;
				case DeviceParameters.PSD.id:	// PSD - Pressure sensor present
					if (parseInt(value) == 0) { sensor_pressure_present = true; } else { sensor_pressure_present = false; }
					finalValue = await this.getGlobalisedValue(DeviceParameters.PSD, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.PSD, finalValue); }
					break;
				case DeviceParameters.ALA.id:	// ALA - Alarm status
					finalValue = await this.getGlobalisedValue(DeviceParameters.ALA, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						switch (String(value)) {
							case 'FF':
								finalValue = 'NO ALARM';
								break;
							case 'A1':
								finalValue = 'ALARM END SWITCH';
								break;
							case 'A2':
								finalValue = 'NO NETWORK';
								break;
							case 'A3':
								finalValue = 'ALARM VOLUME LEAKAGE';
								break;
							case 'A4':
								finalValue = 'ALARM TIME LEAKAGE';
								break;
							case 'A5':
								finalValue = 'ALARM MAX FLOW LEAKAGE';
								break;
							case 'A6':
								finalValue = 'ALARM MICRO LEAKAGE';
								break;
							case 'A7':
								finalValue = 'ALARM EXT. SENSOR LEAKAGE';
								break;
							case 'A8':
								finalValue = 'ALARM TURBINE BLOCKED';
								break;
							case 'A9':
								finalValue = 'ALARM PRESSURE SENSOR ERROR';
								break;
							case 'AA':
								finalValue = 'ALARM TEMPERATURE SENSOR ERROR';
								break;
							case 'AB':
								finalValue = 'ALARM CONDUCTIVITY SENSOR ERROR';
								break;
							case 'AC':
								finalValue = 'ALARM TO HIGH CONDUCTIVITY';
								break;
							case 'AD':
								finalValue = 'LOW BATTERY';
								break;
							case 'AE':
								finalValue = 'WARNING VOLUME LEAKAGE';
								break;
							case 'AF':
								finalValue = 'ALARM NO POWER SUPPLY';
								break;
							default:
								finalValue = 'undefined';
						}
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.ALA, finalValue); }
					break;
				case DeviceParameters.VLV.id:	// VLV - Current Valve Status
					finalValue = await this.getGlobalisedValue(DeviceParameters.VLV, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						switch (String(value)) {
							case '10':
								finalValue = 'Closed';
								break;
							case '11':
								finalValue = 'Closing';
								break;
							case '20':
								finalValue = 'Open';
								break;
							case '21':
								finalValue = 'Opening';
								break;
							case '30':
								finalValue = 'Undefined';
								break;
							default:
								this.log.warn('[async convertDeviceReturnValue(valueKey, value)] Value (' + String(value) + ') for Key (' + String(valueKey) + ') is not defined!');
								finalValue = null;
						}
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.VLV, finalValue); }
					break;
				case DeviceParameters.RTC.id:	// RTC - System Time
					finalValue = await this.getGlobalisedValue(DeviceParameters.RTC, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = (new Date(parseInt(value) * 1000)).toLocaleString();
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.RTC, finalValue); }
					break;
				case DeviceParameters.CEL.id:	// CEL - Water temperature
					if (sensor_temperature_present) {
						finalValue = await this.getGlobalisedValue(DeviceParameters.CEL, value);
						if (finalValue === null) {	// did we get a globalised Value back?
							finalValue = parseFloat(value) / 10;
							_WaterTemperature = finalValue;
						}
						if (valuesInfoMessages) { await this.moremessages(DeviceParameters.CEL, finalValue); }
					}
					break;
				case DeviceParameters.BAR.id:	// BAR - Water pressure
					if (sensor_pressure_present) {
						value = parseFloat(String(value).replace(',', '.'));
						finalValue = await this.getGlobalisedValue(DeviceParameters.BAR, value);
						if (finalValue === null) {	// did we get a globalised Value back?
							finalValue = parseFloat(value);
							_WaterPressure = finalValue;
						}
						if (valuesInfoMessages) { await this.moremessages(DeviceParameters.BAR, finalValue); }
					}
					break;
				case DeviceParameters.CND.id:	// CND - Water conductivity
					if (sensor_conductivity_present) {
						try {
							finalValue = await this.getGlobalisedValue(DeviceParameters.CND, value);
							if (finalValue === null) {	// did we get a globalised Value back?
								finalValue = parseFloat(String(value).replace(',', '.'));
								_WaterConductivity = finalValue;
								if (!Number.isFinite(finalValue) || finalValue <= 0) {
									// Device reports no usable conductivity (e.g. 0 after sensor fouling / air in sensor):
									// keep the last valid calculated values and warn only once per adapter run.
									if (!this._cndInvalidWarned) {
										this._cndInvalidWarned = true;
										this.log.warn('Conductivity value is not usable (' + String(value) + ') - EC25 / water hardness calculation skipped, last valid values are kept');
									}
								} else {
									this._cndInvalidWarned = false;
									// updatig German water hardness
									if (sensor_temperature_present && Number.isFinite(_WaterTemperature) && _WaterTemperature !== 0) {
										try { await this.updateEC25conductivity(); } catch (err) { this.log.error('convertDeviceReturnValue -> WaterConductivity -> updateEC25conductivity ERROR: ' + err); }
										if (valuesInfoMessages) { try { await this.moremessages(calculatedStates.conductivityEC25, _WaterConductivity_EC25); } catch (err) { this.log.error('convertDeviceReturnValue -> WaterConductivity -> moremessages ERROR: ' + err); } }
									}
									try { await this.updateGermanWaterHardnes(); } catch (err) { this.log.error('convertDeviceReturnValue -> WaterConductivity -> updateGermanWaterHardnes ERROR: ' + err); }
								}
							}
							if (valuesInfoMessages) { try { await this.moremessages(DeviceParameters.CND, _WaterConductivity); } catch (err) { this.log.error('convertDeviceReturnValue -> WaterConductivity -> moremessages ERROR: ' + err); } }
						} catch (err) {
							this.log.error('convertDeviceReturnValue -> WaterConductivity -> getGlobalisedValue ERROR: ' + err);
						}
					}
					break;
				case DeviceParameters.BAT.id:	// BAT - Batterie voltage
					value = parseFloat(String(value).replace(',', '.'));
					finalValue = await this.getGlobalisedValue(DeviceParameters.BAT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = parseFloat(value);
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.BAT, finalValue); }
					break;
				case DeviceParameters.NET.id:	// NET - DC voltage (power adaptor)
					value = parseFloat(String(value).replace(',', '.'));
					finalValue = await this.getGlobalisedValue(DeviceParameters.NET, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = parseFloat(value);
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.NET, finalValue); }
					break;
				case DeviceParameters.LTV.id:	// LTV - Last tapped Volume
					value = parseFloat(String(value).replace(',', '.'));
					finalValue = await this.getGlobalisedValue(DeviceParameters.LTV, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = parseFloat(value);
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.LTV, finalValue); }
					break;
				case DeviceParameters.VOL.id:	// VOL - total consumed water
					value = parseFloat(String(value).replace(',', '.').replace('Vol[L]', '')) / 1000;
					finalValue = await this.getGlobalisedValue(DeviceParameters.VOL, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = parseFloat(value);
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.VOL, finalValue); }
					break;
				case DeviceParameters.AVO.id:	// AVO - current water volume
					value = parseFloat(String(value).replace(',', '.').replace('mL', ''));
					finalValue = await this.getGlobalisedValue(DeviceParameters.AVO, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = parseFloat(value);
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.AVO, finalValue); }
					break;
				case DeviceParameters.WAH.id:	// WAH - WiFi AP hidden
					finalValue = await this.getGlobalisedValue(DeviceParameters.WAH, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						if (parseInt(value) == 0) {
							finalValue = 'AP not hidden (visible)';
						} else {
							finalValue = 'AP hidden';
						}
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WAH, finalValue); }
					break;
				case DeviceParameters.WAD.id:	// WAD - WiFi AP dissabled
					finalValue = await this.getGlobalisedValue(DeviceParameters.WAD, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						if (parseInt(value) == 0) {
							finalValue = 'AP not disabled';
						} else {
							finalValue = 'AP disabled';
						}
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WAD, finalValue); }
					break;
				case DeviceParameters.APT.id:	// APT - WiFi AP timeout
					finalValue = await this.getGlobalisedValue(DeviceParameters.APT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.APT, finalValue); }
					break;
				case DeviceParameters.DWL.id:	// DWL - WiFi deactivated
					finalValue = await this.getGlobalisedValue(DeviceParameters.DWL, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DWL, finalValue); }
					break;
				case DeviceParameters.WFS.id:	// WFS - WiFi state
					finalValue = await this.getGlobalisedValue(DeviceParameters.WFS, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						if (parseInt(value) == 0) {
							finalValue = 'disconnected';
						} else if (parseInt(value) == 1) {
							finalValue = 'connecting';
						} else if (parseInt(value) == 2) {
							finalValue = 'connected';
						} else {
							finalValue = 'undefined';
						}
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WFS, finalValue); }
					break;
				case DeviceParameters.IDS.id:	// IDS - Daylight saving time
					finalValue = await this.getGlobalisedValue(DeviceParameters.IDS, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.IDS, finalValue); }
					break;
				case DeviceParameters.VER.id:	// VER - Firmware Version
					finalValue = await this.getGlobalisedValue(DeviceParameters.VER, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.VER, finalValue); }
					break;
				case DeviceParameters.WIP.id: 	// WIP - IP address
					finalValue = await this.getGlobalisedValue(DeviceParameters.WIP, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WIP, finalValue); }
					break;
				case DeviceParameters.MAC.id:	// MAC - MAC address
					finalValue = await this.getGlobalisedValue(DeviceParameters.MAC, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.MAC, finalValue); }
					break;
				case DeviceParameters.WGW.id:	// WGW - Default gateway
					finalValue = await this.getGlobalisedValue(DeviceParameters.WGW, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WGW, finalValue); }
					break;
				case DeviceParameters.SRN.id:	// SRN - Device serial number
					finalValue = await this.getGlobalisedValue(DeviceParameters.SRN, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SRN, finalValue); }
					break;
				case DeviceParameters.CNO.id:	// CNO - Code Number
					finalValue = await this.getGlobalisedValue(DeviceParameters.CNO, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.CNO, finalValue); }
					break;
				case DeviceParameters.WFR.id:	// WFR - WiFi RSSI
					finalValue = await this.getGlobalisedValue(DeviceParameters.WFR, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WFR, finalValue); }
					break;
				case DeviceParameters.WFC.id:	// WFC - WiFi connect (SSID)
					finalValue = await this.getGlobalisedValue(DeviceParameters.WFC, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WFC, finalValue); }
					break;
				case DeviceParameters.SRV.id:	// SRV - Next Maintenance
					finalValue = await this.getGlobalisedValue(DeviceParameters.SRV, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SRV, finalValue); }
					break;
				case DeviceParameters.BSA.id:	// BSA - Floor Sensor
					finalValue = await this.getGlobalisedValue(DeviceParameters.BSA, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.BSA, finalValue); }
					break;
				case DeviceParameters.AB.id:	// AB - Shutoff state
					finalValue = await this.getGlobalisedValue(DeviceParameters.AB, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						if (parseInt(value) == 1) {
							finalValue = 1;
						} else if (parseInt(value) == 2) {
							finalValue = 2;
						}
						else {
							finalValue = 'Shutoff undefined';
						}
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.AB, finalValue); }
					break;
				case DeviceParameters.TMP.id:	// TMP Leackage protection temporary deactivation
					finalValue = await this.getGlobalisedValue(DeviceParameters.TMP, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.TMP, finalValue); }
					break;
				case DeviceParameters.T2.id:	// T2 - Max flow leakage time
					finalValue = await this.getGlobalisedValue(DeviceParameters.T2, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.T2, finalValue); }
					break;
				case DeviceParameters.DMA.id:	// DMA - Micro leakage test
					finalValue = await this.getGlobalisedValue(DeviceParameters.DMA, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DMA, finalValue); }
					break;
				case DeviceParameters.DRP.id:	// DRP - Micro leakage test period
					finalValue = await this.getGlobalisedValue(DeviceParameters.DRP, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DRP, finalValue); }
					break;
				case DeviceParameters.BUZ.id:	// BUZ - Buzzer on alarm
					finalValue = await this.getGlobalisedValue(DeviceParameters.BUZ, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.BUZ, finalValue); }
					break;
				case DeviceParameters.LWT.id:	// LWT - Leakage notification (warning) threshold
					finalValue = await this.getGlobalisedValue(DeviceParameters.LWT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.LWT, finalValue); }
					break;
				case DeviceParameters.FLO.id:	// FLO - Water flow
					{
						const floNumber = parseFloat(String(value).replace(',', '.'));
						if (Number.isFinite(floNumber)) {
							this._lastFlow = floNumber;
							if (floNumber > 0) { this._lastFlowActiveAt = Date.now(); }
						}
					}
					finalValue = await this.getGlobalisedValue(DeviceParameters.FLO, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.FLO, finalValue); }
					break;
				case DeviceParameters.NPS.id:	// NPS - Turbine no pulse time
					finalValue = await this.getGlobalisedValue(DeviceParameters.NPS, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.NPS, finalValue); }
					break;
				case DeviceParameters.VTO.id:	// VTO - Valve test ongoing
					finalValue = await this.getGlobalisedValue(DeviceParameters.VTO, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						if (parseInt(value) == 0) {
							finalValue = 'inactive';
						} else {
							finalValue = 'active';
						}
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.VTO, finalValue); }
					break;
				case DeviceParameters.SFV.id:	// SFV - Check if new firmware is available
					finalValue = await this.getGlobalisedValue(DeviceParameters.SFV, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						if (parseInt(value) == 0) {
							finalValue = 'new firmware not available';
						} else {
							finalValue = 'new firmware available';
						}
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SFV, finalValue); }
					break;
				case DeviceParameters.SRO.id:	// SRO - Screen rotation
					finalValue = await this.getGlobalisedValue(DeviceParameters.SRO, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SRO, finalValue); }
					break;
				case DeviceParameters.SLP.id:	// SLP - Self learning phase
					finalValue = await this.getGlobalisedValue(DeviceParameters.SLP, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SLP, finalValue); }
					break;
				case DeviceParameters.SLO.id:	// SLO - Self learning offset
					finalValue = await this.getGlobalisedValue(DeviceParameters.SLO, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SLO, finalValue); }
					break;
				case DeviceParameters.SOF.id:	// SOF - Self learning offset flow
					finalValue = await this.getGlobalisedValue(DeviceParameters.SOF, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SOF, finalValue); }
					break;
				case DeviceParameters.SMF.id:	// SMF - Self learning minimum flow
					finalValue = await this.getGlobalisedValue(DeviceParameters.SMF, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SMF, finalValue); }
					break;
				case DeviceParameters.SLE.id:	// SLE - Self learning time to end
					finalValue = await this.getGlobalisedValue(DeviceParameters.SLE, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SLE, finalValue); }
					break;
				case DeviceParameters.SLV.id:	// SLV - Self learning current volume
					finalValue = await this.getGlobalisedValue(DeviceParameters.SLV, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SLV, finalValue); }
					break;
				case DeviceParameters.SLT.id:	// SLF - Self learning max flow volume
					finalValue = await this.getGlobalisedValue(DeviceParameters.SLT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SLT, finalValue); }
					break;
				case DeviceParameters.SLF.id:	// SLT - Self learning Time volume
					finalValue = await this.getGlobalisedValue(DeviceParameters.SLF, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.SLF, finalValue); }
					break;
				case DeviceParameters.TMZ.id:	// TMZ - Time zone
					finalValue = await this.getGlobalisedValue(DeviceParameters.TMZ, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.TMZ, finalValue); }
					break;
				case DeviceParameters.TN.id:	// TN  - Motor overrun
					finalValue = await this.getGlobalisedValue(DeviceParameters.TN, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.TN, finalValue); }
					break;
				case DeviceParameters.P71.id:	// 71 - Leakage protection deactivated
					finalValue = await this.getGlobalisedValue(DeviceParameters.P71, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.P71, finalValue); }
					break;
				case DeviceParameters.ALD.id:	// ALD - Alarm duration
					finalValue = await this.getGlobalisedValue(DeviceParameters.ALD, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.ALD, finalValue); }
					break;
				case DeviceParameters.CLP.id:	// CLP - Cluster Profile
					finalValue = await this.getGlobalisedValue(DeviceParameters.CLP, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.CLP, finalValue); }
					break;
				case DeviceParameters.BPB.id:	// BPB - Profile change by button
					finalValue = await this.getGlobalisedValue(DeviceParameters.BPB, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.BPB, finalValue); }
					break;
				case DeviceParameters.BFT.id:	// BFT - Button filter threshold
					finalValue = await this.getGlobalisedValue(DeviceParameters.BFT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.BFT, finalValue); }
					break;
				case DeviceParameters.BPT.id:	// BPT - Button proximity threshold
					finalValue = await this.getGlobalisedValue(DeviceParameters.BPT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.BPT, finalValue); }
					break;
				case DeviceParameters.CNF.id:	// CNF - Conductivity factor
					finalValue = await this.getGlobalisedValue(DeviceParameters.CNF, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.CNF, finalValue); }
					break;
				case DeviceParameters.CNL.id:	// CNF - Conductivity limit
					finalValue = await this.getGlobalisedValue(DeviceParameters.CNL, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.CNL, finalValue); }
					break;
				case DeviceParameters.DBD.id:	// DBD - MLT pressure drop
					finalValue = await this.getGlobalisedValue(DeviceParameters.DBD, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DBD, finalValue); }
					break;
				case DeviceParameters.DBT.id:	// DBT - MLT pressure drop time
					finalValue = await this.getGlobalisedValue(DeviceParameters.DBT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DBT, finalValue); }
					break;
				case DeviceParameters.DCM.id:	// DCM - MLT test time close
					finalValue = await this.getGlobalisedValue(DeviceParameters.DCM, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DCM, finalValue); }
					break;
				case DeviceParameters.FSA.id:	// FSA - Add (Pair) Floorsensor
					finalValue = await this.getGlobalisedValue(DeviceParameters.FSA, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.FSA, finalValue); }
					break;
				case DeviceParameters.DOM.id:	// DOM - MLT test time open
					finalValue = await this.getGlobalisedValue(DeviceParameters.DOM, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DOM, finalValue); }
					break;
				case DeviceParameters.DPL.id:	// DPL - MLT pulses
					finalValue = await this.getGlobalisedValue(DeviceParameters.DPL, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DPL, finalValue); }
					break;
				case DeviceParameters.DST.id:	// DST - MLT test time NOPULS
					finalValue = await this.getGlobalisedValue(DeviceParameters.DST, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DST, finalValue); }
					break;
				case DeviceParameters.DTC.id:	// DTC - MLT verification cycles
					finalValue = await this.getGlobalisedValue(DeviceParameters.DTC, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DTC, finalValue); }
					break;
				case DeviceParameters.DTT.id:	// DTT - Micro-Leakage-Test start time
					finalValue = await this.getGlobalisedValue(DeviceParameters.DTT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DTT, finalValue); }
					break;
				case DeviceParameters.HTD.id:	// HTD - Disable HTTPS connection (only MQTT)
					finalValue = await this.getGlobalisedValue(DeviceParameters.HTD, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.HTD, finalValue); }
					break;
				case DeviceParameters.MQT.id:	// MQT - MQTT connection type
					finalValue = await this.getGlobalisedValue(DeviceParameters.MQT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.MQT, finalValue); }
					break;
				case DeviceParameters.MRT.id:	// MRT - MQTT reconnect time
					finalValue = await this.getGlobalisedValue(DeviceParameters.MRT, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.MRT, finalValue); }
					break;
				case DeviceParameters.MSC.id:	// MSC - Maintenance (Husty) server connection
					finalValue = await this.getGlobalisedValue(DeviceParameters.MSC, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.MSC, finalValue); }
					break;
				case DeviceParameters.DSV.id:	// DSV - Micro-Leakage-Test state
					finalValue = await this.getGlobalisedValue(DeviceParameters.DSV, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DSV, finalValue); }
					break;
				case DeviceParameters.TTM.id:	// TTM - Turbine no pulse max. time
					finalValue = await this.getGlobalisedValue(DeviceParameters.TTM, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.TTM, finalValue); }
					break;
				case DeviceParameters.TYP.id:	// TYP - Safe-Tec type
					finalValue = await this.getGlobalisedValue(DeviceParameters.TYP, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.TYP, finalValue); }
					break;
				case DeviceParameters.WNS.id:	// WNS - WiFi AP disabled
					finalValue = await this.getGlobalisedValue(DeviceParameters.WNS, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WNS, finalValue); }
					break;
				case DeviceParameters.HWV.id:	// HWV - Hardware version
					finalValue = await this.getGlobalisedValue(DeviceParameters.HWV, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.HWV, finalValue); }
					break;
				case DeviceParameters.DKI.id:	// DKI - Safe-Tec device kind ID
					finalValue = await this.getGlobalisedValue(DeviceParameters.DKI, value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.DKI, finalValue); }
					break;
				case DeviceParameters.ALH_GET.id:	// ALH_GET - Get Alarm history file (CSV Format)
					finalValue = await this.handle_Alarm_History_File(value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.ALH_GET, finalValue); }
					break;
				case DeviceParameters.PAH_GET.id:	// PAH_GET - Get Parameters history file (CSV Format)
					finalValue = await this.handle_Statistic_History_File(value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.PAH_GET, finalValue); }
					break;
				case DeviceParameters.STH_GET.id:	// STH_GET - Get Statistics history file (CSV Format)
					finalValue = await this.handle_Statistic_History_File(value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.STH_GET, finalValue); }
					break;
				case DeviceParameters.FSL.id:	// FSL - Paired Floorsensors list
					finalValue = await this.handle_FloorSensor_List(value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.FSL, finalValue); }
					break;
				case DeviceParameters.WFL.id:	// WFL - WiFi list
					finalValue = await this.handle_WiFi_List(value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.WFL, finalValue); }
					break;
				case DeviceParameters.BUP.id:	// BUP - Buzzer parameters
					finalValue = await this.handle_Buzzer_Parameter(value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.BUP, finalValue); }
					break;
				case DeviceParameters.ALM.id:	// ALM - Alarm memory
					finalValue = await this.handle_Alarm_Memory(value);
					if (finalValue === null) {	// did we get a globalised Value back?
						finalValue = value;
					}
					if (valuesInfoMessages) { await this.moremessages(DeviceParameters.ALM, finalValue); }
					break;
				//#############################################################################################
				//### 								PROFILES												###
				//#############################################################################################
				case DeviceParameters.PA1.id:				// PA1
				case DeviceParameters.PA2.id:				// PA2
				case DeviceParameters.PA3.id:				// PA3
				case DeviceParameters.PA4.id:				// PA4
				case DeviceParameters.PA5.id:				// PA5
				case DeviceParameters.PA6.id:				// PA6
				case DeviceParameters.PA7.id:				// PA7
				case DeviceParameters.PA8.id:				// PA8
					finalValue = value;
					break;
				//========================================================
				case DeviceParameters.PB1.id:				// PB1
				case DeviceParameters.PB2.id:				// PB2
				case DeviceParameters.PB3.id:				// PB3
				case DeviceParameters.PB4.id:				// PB4
				case DeviceParameters.PB5.id:				// PB5
				case DeviceParameters.PB6.id:				// PB6
				case DeviceParameters.PB7.id:				// PB7
				case DeviceParameters.PB8.id:				// PB8
					finalValue = value;
					break;
				//========================================================
				case DeviceParameters.PF1.id:				// PF1
				case DeviceParameters.PF2.id:				// PF2
				case DeviceParameters.PF3.id:				// PF3
				case DeviceParameters.PF4.id:				// PF4
				case DeviceParameters.PF5.id:				// PF5
				case DeviceParameters.PF6.id:				// PF6
				case DeviceParameters.PF7.id:				// PF7
				case DeviceParameters.PF8.id:				// PF8
					finalValue = value;
					break;
				//========================================================
				case DeviceParameters.PM1.id:				// PM1
				case DeviceParameters.PM2.id:				// PM2
				case DeviceParameters.PM3.id:				// PM3
				case DeviceParameters.PM4.id:				// PM4
				case DeviceParameters.PM5.id:				// PM5
				case DeviceParameters.PM6.id:				// PM6
				case DeviceParameters.PM7.id:				// PM7
				case DeviceParameters.PM8.id:				// PM8
					finalValue = value;
					break;
				//========================================================
				case DeviceParameters.PN1.id:				// PN1
				case DeviceParameters.PN2.id:				// PN2
				case DeviceParameters.PN3.id:				// PN3
				case DeviceParameters.PN4.id:				// PN4
				case DeviceParameters.PN5.id:				// PN5
				case DeviceParameters.PN6.id:				// PN6
				case DeviceParameters.PN7.id:				// PN7
				case DeviceParameters.PN8.id:				// PN8
					finalValue = value;
					break;
				//========================================================
				case DeviceParameters.PR1.id:				// PR1
				case DeviceParameters.PR2.id:				// PR2
				case DeviceParameters.PR3.id:				// PR3
				case DeviceParameters.PR4.id:				// PR4
				case DeviceParameters.PR5.id:				// PR5
				case DeviceParameters.PR6.id:				// PR6
				case DeviceParameters.PR7.id:				// PR7
				case DeviceParameters.PR8.id:				// PR8
					finalValue = value;
					break;
				//========================================================
				case DeviceParameters.PT1.id:				// PT1
				case DeviceParameters.PT2.id:				// PT2
				case DeviceParameters.PT3.id:				// PT3
				case DeviceParameters.PT4.id:				// PT4
				case DeviceParameters.PT5.id:				// PT5
				case DeviceParameters.PT6.id:				// PT6
				case DeviceParameters.PT7.id:				// PT7
				case DeviceParameters.PT8.id:				// PT8
					finalValue = value;
					break;
				//========================================================
				case DeviceParameters.PV1.id:				// PV1
				case DeviceParameters.PV2.id:				// PV2
				case DeviceParameters.PV3.id:				// PV3
				case DeviceParameters.PV4.id:				// PV4
				case DeviceParameters.PV5.id:				// PV5
				case DeviceParameters.PV6.id:				// PV6
				case DeviceParameters.PV7.id:				// PV7
				case DeviceParameters.PV8.id:				// PV8
					finalValue = value;
					break;
				//========================================================
				case DeviceParameters.PW1.id:				// PW1
				case DeviceParameters.PW2.id:				// PW2
				case DeviceParameters.PW3.id:				// PW3
				case DeviceParameters.PW4.id:				// PW4
				case DeviceParameters.PW5.id:				// PW5
				case DeviceParameters.PW6.id:				// PW6
				case DeviceParameters.PW7.id:				// PW7
				case DeviceParameters.PW8.id:				// PW8
					finalValue = value;
					break;
				//========================================================
				default:
					this.log.warn('[async convertDeviceReturnValue(valueKey, value)] Key (' + String(valueKey) + ') is not valid!');
					finalValue = value;
			}
			return finalValue;
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 *  converts FSL (Floor sensor list) into string
	 * @param {*} FLS_Data - data goten from device
	 * @returns JSON data as string
	 */
	async handle_FloorSensor_List(FLS_Data)
	{
		try{
			return JSON.stringify(FLS_Data);
		}
		catch (err){
			this.log.error('[async handle_FloorSensor_List(FLS_Data)] ERROR: ' + err);
			return null;
		}
	}

	/**
	 * converts ALH (alarm history file) into user frendly format
	 * @param {*} ALH_Data - data goten from device
	 * @returns userfrendly version of data
	 */
	async handle_Alarm_History_File(ALH_Data){
		try{
			let FinalAlarmHistory = '';

			// Handle the received Alarms
			const AlarmeHistoryString = String(JSON.stringify(ALH_Data));
			const Alarms = AlarmeHistoryString.substring(1, AlarmeHistoryString.length - 5).split('\\r\\n'); // minus (") at begin and (\r\n") at the end
			if (Alarms != null && Alarms.length > 0) {
				for (let z = 0; z < Alarms.length; z++) {
					const Alarm = Alarms[z].split(';');
					if (Alarm != null && Alarm.length == 3) {
						FinalAlarmHistory += String(Alarm[0]) + ' [' + String(Alarm[2]) + '] ' + await this.get_Alarm_ClearText(Alarm[2]);
						// only \r\n add if it is not the last enty
						if(z < Alarms.length -1)
						{
							FinalAlarmHistory += '\r\n';
						}
					}
				}
			}
			this.log.debug('ALH data' + FinalAlarmHistory);
			return FinalAlarmHistory;
		}
		catch(err){
			this.log.error('[async handle_Alar_History_File(ALH_Data)] ERROR: ' + err);
			return null;
		}
	}

	/**
	 * converts ALH (alarm history file) into user frendly format
	 * @param {*} STH_Data - data goten from device
	 * @returns userfrendly version of data
	 */
	async handle_Statistic_History_File(STH_Data){
		try{

			let FinalStatisticHistory = '';

			// Split the received Alarms
			const StatisticsString = String(JSON.stringify(STH_Data));
			const Statistics = StatisticsString.substring(1, StatisticsString.length - 5).split('\\r\\n'); // minus (") at begin and (\r\n") at the end
			if (Statistics != null && Statistics.length > 0) {
				for (let z = 0; z < Statistics.length; z++) {
					const Statistic = Statistics[z].split(';');
					for (let zz = 0; zz < Statistic.length; zz++) {
						FinalStatisticHistory += String(Statistic[zz]) + ' ';
					}
					// only \r\n add if it is not the last enty
					if (z < Statistics.length - 1) {
						FinalStatisticHistory += '\r\n';
					}
				}
			}
			this.log.debug('STH data' + FinalStatisticHistory);
			return FinalStatisticHistory;
		}
		catch(err){
			this.log.error('[async handle_Alarm_Statistic_File(STH_Data)] ERROR: ' + err);
			return null;
		}
	}

	/**
	 * converts WiFi scann results into user frendly format
	 * @param {*} WFL_Data - data goten from device
	 * @returns userfrendly version of data
	 */
	async handle_WiFi_List(WFL_Data){
		try{
			let Final_WiFi_List = '';

			for (let z = 0; z < WFL_Data.length; z++)
			{
				Final_WiFi_List += 'ssid: ' + WFL_Data[z].ssid + ' security: ' + WFL_Data[z].security + ' rssi: ' + WFL_Data[z].rssi;
				// only \r\n add if it is not the last enty
				if (z < WFL_Data.length - 1) {
					Final_WiFi_List += '\r\n';
				}

			}
			return Final_WiFi_List;
		}
		catch(err){
			this.log.error('[async handle_WiFi_List(WFL_Data)] ERROR: ' + err);
			return null;
		}
	}

	/**
	 * converts buzzer parameters into user frendly format
	 * @param {*} BUZ_Parameters - data goten from device
	 * @returns userfrendly version of data
	 */
	async handle_Buzzer_Parameter(BUZ_Parameters){
		try{
			let Final_BUZ_Parameters = '';

			Final_BUZ_Parameters = BUZ_Parameters.substring(5);
			return Final_BUZ_Parameters;
		}
		catch(err){
			this.log.error('[async handle_Buzzer_Parameter(BUZ_Parameters)] ERROR: ' + err);
			return null;
		}
	}
	/**
	 * converts alarm memory data into user frendly format
	 * @param {*} ALM_Memory - data goten from device
	 * @returns userfrendly version of data
	 */
	async handle_Alarm_Memory(ALM_Memory){
		try{
			let Final_Alarm_Memory = '';

			if(ALM_Memory != null && ALM_Memory.length == 2)
			{
				Final_Alarm_Memory = '[' + ALM_Memory + '] ' + await this.get_Alarm_ClearText(ALM_Memory);
			}
			else if(ALM_Memory != null && ALM_Memory.length > 2)
			{
				let alms = ALM_Memory.substring(9).replace(/ /g, '');
				while(alms.length >= 2)
				{
					Final_Alarm_Memory += '[' +	alms.substring(0,2)  + '] ' + await this.get_Alarm_ClearText(alms.substring(0,2));
					alms = alms.substring(2);
					if(alms.length >= 2)
					{
						Final_Alarm_Memory += '\r\n';
					}
				}
			}
			return Final_Alarm_Memory;
		}
		catch(err){
			this.log.error('[async handle_Buzzer_Parameter(BUZ_Parameters)] ERROR: ' + err);
			return null;
		}
	}

	/**
	 * returns clear text alarm message according alarm code
	 * @param {*} ALM - allarm code string e.g. 'A1'
	 * @returns Alarm clear text
	 */
	async get_Alarm_ClearText(ALM) {
		try {
			switch (ALM) {
				case 'FF': // NO ALARM
					return 'NO ALARM';
				case 'A1': // ALARM END SWITCH
					return 'ALARM END SWITCH';
				case 'A2': // NO NETWORK
					return 'NO NETWORK';
				case 'A3': // ALARM VOLUME LEAKAGE
					return 'ALARM VOLUME LEAKAGE';
				case 'A4': // ALARM TIME LEAKAGE
					return 'ALARM TIME LEAKAGE';
				case 'A5': // ALARM MAX FLOW LEAKAGE
					return 'ALARM MAX FLOW LEAKAGE';
				case 'A6': // ALARM MICRO LEAKAGE
					return 'ALARM MICRO LEAKAGE';
				case 'A7': // ALARM EXT. SENSOR LEAKAGE
					return 'ALARM EXT. SENSOR LEAKAGE';
				case 'A8': // ALARM TURBINE BLOCKED
					return 'ALARM TURBINE BLOCKED';
				case 'A9': // ALARM PRESSURE SENSOR ERROR
					return 'ALARM PRESSURE SENSOR ERROR';
				case 'AA': // ALARM TEMPERATURE SENSOR ERROR
					return 'ALARM TEMPERATURE SENSOR ERROR';
				case 'AB': // ALARM CONDUCTIVITY SENSOR ERROR
					return 'ALARM CONDUCTIVITY SENSOR ERROR';
				case 'AC': // ALARM TO HIGH CONDUCTIVITY
					return 'ALARM TO HIGH CONDUCTIVITY';
				case 'AD': // LOW BATTERY
					return 'LOW BATTERY';
				case 'AE': // WARNING VOLUME LEAKAGE
					return 'WARNING VOLUME LEAKAGE';
				case 'AF': // ALARM NO POWER SUPPLY
					return 'ALARM NO POWER SUPPLY';
				default:
					return 'UNKNOWN ALARM';
			}
		} catch (err) {
			this.log.error('[async get_Alarm_ClearText(ALM)] ERROR: ' + err);
		}

	}

	async checkObjectType(WFL_Data) {
		const stringConstructor = 'test'.constructor;
		const arrayConstructor = [].constructor;
		const objectConstructor = ({}).constructor;

		if (WFL_Data === null) {
			return 'null';
		}
		if (WFL_Data === undefined) {
			return 'undefined';
		}
		if (WFL_Data.constructor === stringConstructor) {
			return 'String';
		}
		if (WFL_Data.constructor === arrayConstructor) {
			return 'Array';
		}
		if (WFL_Data.constructor === objectConstructor) {
			return 'Object';
		}
		return 'don\'t know';
	}

	/**
	 * sends the comand to the device to bring it into FACTORY mode
	 * @returns true or error
	 */
	async set_FACTORY_Mode() {
		if (this._deviceRecoveryActive) {
			throw new Error('WAMO device cooldown active');
		}
		try {
			if (moreMessages) {this.log.info('Setting SERVICE mode'); }
			if (this.syrApiClient != null) {
				const deviceResponse = await this.deviceRequest('set/' + Parameter_FACTORY_Mode);
				NetworkDevices.LeakageDevice_responding = true;
				this.setInstanceLED();
				if (apiResponseInfoMessages) {this.log.info('syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }
				return true;
			}
			else {
				throw new Error('syrApiClient is not initialized!');
			}
		} catch (err) {
			NetworkDevices.LeakageDevice_responding = false;
			this.setInstanceLED();
			throw new Error(err.message);
		}
	}

	/**
	 * sends the comand to the device to bring it into SERVICE mode
	 * @returns true or error
	 */
	async set_SERVICE_Mode() {
		if (this._deviceRecoveryActive) {
			throw new Error('WAMO device cooldown active');
		}
		try {
			if (moreMessages) {this.log.info('Setting FACTORY mode'); }
			if (this.syrApiClient != null) {
				const deviceResponse = await this.deviceRequest('set/' + Parameter_SERVICE_Mode);
				NetworkDevices.LeakageDevice_responding = true;
				this.setInstanceLED();
				if (apiResponseInfoMessages) {this.log.info('syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }
				return true;
			}
			else {
				throw new Error('syrApiClient is not initialized!');
			}
		} catch (err) {
			NetworkDevices.LeakageDevice_responding = false;
			this.setInstanceLED();
			throw new Error(err.message);
		}
	}

	/**
	 * this function sends a clear Alarm command to the device
	 * @returns  nothing or throws an error
	 */
	async clear_Alarm() {
		if (!this._inDeviceJob()) {
			return this.runDeviceJob(() => this.clear_Alarm(), { priority: true });
		}
		this.log.info('Clearing current alarm ...');

		if (this.syrApiClient != null) {
			let deviceResponse = null;
			await this.set_SERVICE_Mode();
			try {
				// send clear alarm command to device
				deviceResponse = await this.deviceRequest('clr/ALA');
				if (deviceResponse.status === 200) {
					NetworkDevices.LeakageDevice_responding = true;
					this.setInstanceLED();
					if (apiResponseInfoMessages) { this.log.info('[clear_Alarm] syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }
					const clraResponse = JSON.stringify(deviceResponse.data['clrALA']);
					if(clraResponse == '"OK"'){
						this.log.info('Currend alarm was cleared successfully');
						// read Alarm Status from Device and update state object
						const alastate = await this.get_DeviceParameter(DeviceParameters.ALA);
						if (alastate != null){
							await this.updateState(DeviceParameters.ALA, alastate);
						}
						// read Valve Status from Device and update state object
						const ventstate = await this.get_DeviceParameter(DeviceParameters.VLV);
						if (ventstate != null){
							await this.updateState(DeviceParameters.VLV, ventstate);
						}
					}
					else{this.log.info('Currend alarm NOT cleared! Device response = ' + String(clraResponse));}
				}
				else {
					NetworkDevices.LeakageDevice_responding = true;
					this.setInstanceLED();
					// no response from device
					this.log.warn('Error clearing current alarm! No valid response from device. Response: ' + String(deviceResponse.status)) + ' ' + String(deviceResponse.statusText);
				}
			} catch (err) {
				NetworkDevices.LeakageDevice_responding = false;
				this.setInstanceLED();
				this.log.error('Response: ' + err);
			}
			await this.clear_SERVICE_FACTORY_Mode();
		}
		else {
			throw new Error('syrApiClient is not initialized!');
		}
	}

	/**
	 * sends the comand to the device to bring it back into USER mode
	 * @returns true or error
	 */
	async clear_SERVICE_FACTORY_Mode() {
		try {
			if (moreMessages) {this.log.info('Clearing SERVICE or FACTORY mode'); }
			if (this.syrApiClient != null) {
				const deviceResponse = await this.deviceRequest('clr/' + Parameter_Clear_SERVICE_FACTORY_Mode);
				this._pendingClearAdm = false;
				NetworkDevices.LeakageDevice_responding = true;
				this.setInstanceLED();
				if (apiResponseInfoMessages) {this.log.info('syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }
				return true;
			}
			else {
				throw new Error('syrApiClient is not initialized!');
			}
		} catch (err) {
			this._pendingClearAdm = true;	// device may still be in SERVICE/FACTORY mode: repeat as soon as possible
			NetworkDevices.LeakageDevice_responding = false;
			this.setInstanceLED();
			throw new Error(err.message);
		}
	}

	/** Repeats a failed clr/ADM, so the device does not stay in SERVICE/FACTORY mode. */
	async _flushPendingClearAdm() {
		if (!this._pendingClearAdm || this._deviceRecoveryActive || this.syrApiClient == null) {
			return;
		}
		try {
			await this.runDeviceJob(async () => {
				await this.deviceRequest('clr/' + Parameter_Clear_SERVICE_FACTORY_Mode);
			}, { priority: true });
			this._pendingClearAdm = false;
			this.log.info('SERVICE/FACTORY mode cleared after an earlier failure');
		} catch (err) {
			this.log.debug('Pending clr/ADM still failing: ' + (err && err.message ? err.message : err));
		}
	}

	/**
	 * generate the additional log messages if the option is aktive in
	 * adapter settings
	 * @param {Object} ParameterStruct - DeviceParameter Object
	 * @param {any} value - value to show in log
	 * @returns true or error
	 */
	async moremessages(ParameterStruct, value) {
		try {
			const ID = ParameterStruct.id;
			let nameWish;
			if (SystemLanguage in ParameterStruct.objectdefinition.common.name) {
				nameWish = SystemLanguage;
			} else {
				nameWish = 'en';
			}
			const Name = ParameterStruct.objectdefinition.common.name[nameWish];
			const Unit = ParameterStruct.objectdefinition.common.unit;
			if (Unit !== null) {
				this.log.info(ID + ' - ' + Name + ': ' + String(value) + ' ' + String(Unit));
			} else {
				this.log.info(ID + ' - ' + Name + ': ' + String(value));
			}
			return true;
		} catch (err) {
			this.log.error('ERROR at [async moremessages(ParameterStruct, value)]: ' + err);
			return false;
		}
	}

	/**
	 * here we do a part of the math for the statistics
	 * @returns true or error
	 */
	async updateStatistics() {
		try {
			this.log.debug('update Statistics');

			let lastTotalValue = 0;
			let currentTotalValue = 0;
			let deltaValue = 0;
			let current_Day = 0;
			let current_Week = 0;
			let current_Month = 0;
			let current_Year = 0;

			let lastTotalvalueState = null;
			let currentTotalvalueState = null;
			let current_Day_valueState = null;
			let current_Week_valueState = null;
			let current_Month_valueState = null;
			let current_Year_valueState = null;

			// getting states
			try {
				lastTotalvalueState = await this.getStateAsync(StatisticStates.TotalLastValue.statePath + '.' + StatisticStates.TotalLastValue.id);
				if ((lastTotalvalueState != null) && (lastTotalvalueState.val != null)) {
					// pulling values from state if state already existed
					lastTotalValue = parseFloat(String(lastTotalvalueState.val));
				}
			}
			catch (err) {
				this.log.error('async updateStatistics() -> lastTotalvalueState = await this.getStateAsync(StatisticStates.TotalLastValue.statePath + \'.\' + StatisticStates.TotalLastValue.id) -> returned ERROR: ' + err);
			}

			try {
				currentTotalvalueState = await this.getStateAsync(DeviceParameters.VOL.statePath + '.' + DeviceParameters.VOL.id);
				if ((currentTotalvalueState != null) && (currentTotalvalueState.val != null)) {
					// pulling values from state if state already existed
					currentTotalValue = parseFloat(String(currentTotalvalueState.val)) * 1000;
				}
			}
			catch (err) {
				this.log.error('async updateStatistics() -> currentTotalvalueState = await this.getStateAsync(DeviceParameters.VOL.statePath + \'.\' + DeviceParameters.VOL.id) -> returned ERROR: ' + err);
			}

			try {
				current_Day_valueState = await this.getStateAsync(StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id);
				if ((current_Day_valueState != null) && (current_Day_valueState.val != null)) {
					// pulling values from state if state already existed
					current_Day = parseFloat(String(current_Day_valueState.val));
				}
			}
			catch (err) {
				this.log.error('async updateStatistics() -> current_Day_valueState = await this.getStateAsync(StatisticStates.TotalDay.statePath + \'.\' + StatisticStates.TotalDay.id) -> returned ERROR: ' + err);
			}

			try {
				current_Week_valueState = await this.getStateAsync(StatisticStates.TotalWeek.statePath + '.' + StatisticStates.TotalWeek.id);
				if ((current_Week_valueState != null) && (current_Week_valueState.val != null)) {
					// pulling values from state if state already existed
					current_Week = parseFloat(String(current_Week_valueState.val));
				}
			}
			catch (err) {
				this.log.error('async updateStatistics() -> current_Week_valueState = await this.getStateAsync(StatisticStates.TotalWeek.statePath + \'.\' + StatisticStates.TotalWeek.id) -> returned ERROR: ' + err);
			}

			try {
				current_Month_valueState = await this.getStateAsync(StatisticStates.TotalMonth.statePath + '.' + StatisticStates.TotalMonth.id);
				if ((current_Month_valueState != null) && (current_Month_valueState.val != null)) {
					// pulling values from state if state already existed
					current_Month = parseFloat(String(current_Month_valueState.val));
				}
			}
			catch (err) {
				this.log.error('async updateStatistics() -> current_Month_valueState = await this.getStateAsync(StatisticStates.TotalMonth.statePath + \'.\' + StatisticStates.TotalMonth.id) -> returned ERROR: ' + err);
			}

			try {
				current_Year_valueState = await this.getStateAsync(StatisticStates.TotalYear.statePath + '.' + StatisticStates.TotalYear.id);
				if ((current_Year_valueState != null) && (current_Year_valueState.val != null)) {
					// pulling values from state if state already existed
					current_Year = parseFloat(String(current_Year_valueState.val));
				}
			}
			catch (err) {
				this.log.error('async updateStatistics() -> current_Year_valueState = await this.getStateAsync(StatisticStates.TotalYear.statePath + \'.\' + StatisticStates.TotalYear.id) -> returned ERROR: ' + err);
			}


			// calculating the delta
			deltaValue = currentTotalValue - lastTotalValue;
			this.log.debug('old total = ' + String(lastTotalValue) + 'l / akt total = ' + String(currentTotalValue) + 'l / Delta = ' + String(deltaValue) + 'l');

			// only update states if we hav a change in total consumption
			if (deltaValue > 0) {
				// adding delta to states
				current_Day += deltaValue;
				current_Week += deltaValue;
				current_Month += deltaValue;
				current_Year += (deltaValue / 1000);

				// saving states
				// new last total
				try {
					await this.setObjectNotExistsAsync(StatisticStates.TotalLastValue.statePath + '.' + StatisticStates.TotalLastValue.id, Object(StatisticStates.TotalLastValue.objectdefinition));
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setObjectNotExistsAsync(StatisticStates.TotalLastValue.statePath + \'.\' + StatisticStates.TotalLastValue.id, Object(StatisticStates.TotalLastValue.objectdefinition)) returned ERROR: ' + err);
				}
				try {
					await this.setStateAsync(StatisticStates.TotalLastValue.statePath + '.' + StatisticStates.TotalLastValue.id, { val: currentTotalValue, ack: true });
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setStateAsync(StatisticStates.TotalLastValue.statePath + \'.\' + StatisticStates.TotalLastValue.id, { val: currentTotalValue, ack: true }) returned ERROR: ' + err);
				}

				// new day total
				try {
					await this.setObjectNotExistsAsync(StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id, Object(StatisticStates.TotalDay.objectdefinition));
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setObjectNotExistsAsync(StatisticStates.TotalDay.statePath + \'.\' + StatisticStates.TotalDay.id, Object(StatisticStates.TotalDay.objectdefinition)) returned ERROR: ' + err);
				}
				try {
					await this.setStateAsync(StatisticStates.TotalDay.statePath + '.' + StatisticStates.TotalDay.id, { val: current_Day, ack: true });
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setStateAsync(StatisticStates.TotalDay.statePath + \'.\' + StatisticStates.TotalDay.id, { val: current_Day, ack: true }) returned ERROR: ' + err);
				}

				// new week total
				try {
					await this.setObjectNotExistsAsync(StatisticStates.TotalWeek.statePath + '.' + StatisticStates.TotalWeek.id, Object(StatisticStates.TotalWeek.objectdefinition));
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setObjectNotExistsAsync(StatisticStates.TotalWeek.statePath + \'.\' + StatisticStates.TotalWeek.id, Object(StatisticStates.TotalWeek.objectdefinition)) returned ERROR: ' + err);
				}
				try {
					await this.setStateAsync(StatisticStates.TotalWeek.statePath + '.' + StatisticStates.TotalWeek.id, { val: current_Week, ack: true });
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setStateAsync(StatisticStates.TotalWeek.statePath + \'.\' + StatisticStates.TotalWeek.id, { val: current_Week, ack: true }) returned ERROR: ' + err);
				}

				// new month total
				try {
					await this.setObjectNotExistsAsync(StatisticStates.TotalMonth.statePath + '.' + StatisticStates.TotalMonth.id, Object(StatisticStates.TotalMonth.objectdefinition));
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setObjectNotExistsAsync(StatisticStates.TotalMonth.statePath + \'.\' + StatisticStates.TotalMonth.id, Object(StatisticStates.TotalMonth.objectdefinition)) returned ERROR: ' + err);
				}
				try {
					await this.setStateAsync(StatisticStates.TotalMonth.statePath + '.' + StatisticStates.TotalMonth.id, { val: current_Month, ack: true });
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setStateAsync(StatisticStates.TotalMonth.statePath + \'.\' + StatisticStates.TotalMonth.id, { val: current_Month, ack: true }) returned ERROR: ' + err);
				}

				// new year total
				try {
					await this.setObjectNotExistsAsync(StatisticStates.TotalYear.statePath + '.' + StatisticStates.TotalYear.id, Object(StatisticStates.TotalYear.objectdefinition));
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setObjectNotExistsAsync(StatisticStates.TotalYear.statePath + \'.\' + StatisticStates.TotalYear.id, Object(StatisticStates.TotalYear.objectdefinition)) returned ERROR: ' + err);
				}
				try {
					await this.setStateAsync(StatisticStates.TotalYear.statePath + '.' + StatisticStates.TotalYear.id, { val: current_Year, ack: true });
				}
				catch (err) {
					this.log.error('updateStatistics() -> await this.setStateAsync(StatisticStates.TotalYear.statePath + \'.\' + StatisticStates.TotalYear.id, { val: current_Year, ack: true }) returned ERROR: ' + err);
				}
			}

			return true;
		} catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * here we calculate Water conductivity -> German water hardness
	 * @returns true or error
	 */
	async updateGermanWaterHardnes() {
		try {
			this.log.debug('calculating german water hardness ...');
			if ((_WaterConductivity === 0) || _WaterConductivity === null) { throw new Error('updateGermanWaterHardnes -> No valid water conductivity value'); }
			let german_hardnes = 0;

			if (_WaterConductivity_EC25 === 0) {
				// Water hardnes NOT temperatur compensated
				german_hardnes = parseFloat((_WaterConductivity * this.config.factor_german_water_hardnes).toFixed(2));
				if (valuesInfoMessages) {this.log.info('German water hardness: ' + german_hardnes + ' (NOT temperature compensated)'); }
			} else {
				// Water hardnes temperatur compensated
				german_hardnes = parseFloat((_WaterConductivity_EC25 * this.config.factor_german_water_hardnes).toFixed(2));
				if (valuesInfoMessages) {this.log.info('German water hardness: ' + german_hardnes + ' (Temperature compensated)'); }
			}

			this.log.debug('calculated german water hardness = ' + String(german_hardnes));
			// new last total
			try {
				await this.setObjectNotExistsAsync(calculatedStates.germanWaterHardness.statePath + '.' + calculatedStates.germanWaterHardness.id, Object(calculatedStates.germanWaterHardness.objectdefinition));
			}
			catch (err) {
				this.log.error('updateGermanWaterHardnes -> setObjectNotExistsAsync(calculatedStates.germanWaterHardness.statePath + \'.\' + calculatedStates.germanWaterHardness.id, Object(calculatedStates.germanWaterHardness.objectdefinition)) -> ERROR: ' + err);
			}

			try {
				await this.setStateAsync(calculatedStates.germanWaterHardness.statePath + '.' + calculatedStates.germanWaterHardness.id, { val: german_hardnes, ack: true });
			}
			catch (err) {
				this.log.error('updateGermanWaterHardnes -> setStateAsync(calculatedStates.germanWaterHardness.statePath + \'.\' + calculatedStates.germanWaterHardness.id, { val: german_hardnes, ack: true }) -> ERROR: ' + err);
			}
			return true;
		}
		catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * here we calculate Water temperature kompensated conductivity
	 * @returns true or error
	 */
	async updateEC25conductivity() {
		// The formula is:
		// EC25 = EC / (1 + 0.020 * (t - 25))
		// EC25: COnductivity at 25°C
		// EC: Measured conductivity at Temperature t
		// t: Temperature in °C
		try {
			if ((_WaterConductivity === 0) || _WaterConductivity === null) { throw new Error('updateEC25conductivity -> No valid water conductivity value'); }
			if ((_WaterTemperature === 0) || _WaterTemperature === null) { throw new Error('updateEC25conductivity -> No valid water temperature value'); }

			_WaterConductivity_EC25 = parseFloat((_WaterConductivity / (1 + 0.02 * (_WaterTemperature - 25))).toFixed(2));

			this.log.debug('EC25 conductivity = ' + String(_WaterConductivity_EC25));

			// Save Value
			try {
				await this.setObjectNotExistsAsync(calculatedStates.conductivityEC25.statePath + '.' + calculatedStates.conductivityEC25.id, Object(calculatedStates.conductivityEC25.objectdefinition));
			}
			catch (err) {
				this.log.error('updateEC25conductivity -> setObjectNotExistsAsync(calculatedStates.conductivityEC25.statePath + \'.\' + calculatedStates.conductivityEC25.id, Object(calculatedStates.conductivityEC25.objectdefinition)) -> ERROR: ' + err);
			}

			try {
				await this.setStateAsync(calculatedStates.conductivityEC25.statePath + '.' + calculatedStates.conductivityEC25.id, { val: _WaterConductivity_EC25, ack: true });
			}
			catch (err) {
				this.log.error('updateEC25conductivity -> setStateAsync(calculatedStates.conductivityEC25.statePath + \'.\' + calculatedStates.conductivityEC25.id, { val: EC25conductivity, ack: true }) -> ERROR: ' + err);
			}
			return true;
		}
		catch (err) {
			throw new Error(err);
		}
	}

	/**
	 * reads out all Profiles, generates and/ore updates state objects
	 * @param {number} ProfileNumber - profile number
	 * @param {Object} stateID - DeviceParameter Object
	 * @param {JSON} value - JSON return value from Device eg {"getCND": "269"}
	 * @returns true or error
	 */
	async UpdateProfileState(ProfileNumber, stateID, value) {
		this.log.debug('async UpdateProfileState(ProfileNumber, stateID, value) stateID: ' + String(stateID) + ' Profile Nr.: ' + String(ProfileNumber) + ' value: ' + JSON.stringify(value));
		const parameterIDs = stateID.split('.');
		const parameter = (parameterIDs[parameterIDs.length - 1]).substr(0, parameterIDs[parameterIDs.length - 1].length - 1);
		this.log.debug('[UpdateProfileState(ProfileNumber, stateID, value)] Profilparameter =' + parameter);
		try {
			switch (parameter) {
				case 'PA':
					await this.state_profile_PA(ProfileNumber, value);
					break;
				case 'PN':
					await this.state_profile_PN(ProfileNumber, value);
					break;
				case 'PV':
					await this.state_profile_PV(ProfileNumber, value);
					break;
				case 'PT':
					await this.state_profile_PT(ProfileNumber, value);
					break;
				case 'PF':
					await this.state_profile_PF(ProfileNumber, value);
					break;
				case 'PM':
					await this.state_profile_PM(ProfileNumber, value);
					break;
				case 'PR':
					await this.state_profile_PR(ProfileNumber, value);
					break;
				case 'PB':
					await this.state_profile_PB(ProfileNumber, value);
					break;
				case 'PW':
					await this.state_profile_PW(ProfileNumber, value);
					break;
				default:
			}

			return true;
		} catch (err) {
			throw new Error(err.message);
		}
	}

	/**
	 * Pulls the Information from the device
	 * @param {Object} Parameter - DeviceParameter Object
	 * @returns Readed Value from Device (JSON Format) or ERROR
	 */
	async get_DeviceParameter(Parameter) {
		if (!this._inDeviceJob()) {
			if (this._deviceRecoveryActive) {
				throw new Error('WAMO device cooldown active');
			}
			return this.runDeviceJob(() => this.get_DeviceParameter(Parameter));
		}
		// Flag indicating if we had to switch into SERVICE or FACTORY mode
		let readModeChanged = false;
		let skipp = false;
		this.log.debug(`[getDevieParameter(ParameterID)] ${Parameter.id}`);

		// is parameter readable?
		if (Parameter.readCommand === null) {
			this.log.warn('[async get_DeviceParameter(Parameter)] Parameter ID ' + String(Parameter.id) + ' can\'t be read!');
			throw new Error('Parameter ID ' + String(Parameter.id) + ' can\'t be read!');
		}

		// Do we need special permission to read this parameter?
		if (Parameter.levelRead === 'SERVICE') {
			try {
				await this.set_SERVICE_Mode();
				readModeChanged = true;
			} catch (err) {
				if (this._isCooldownError(err)) { this.log.debug('get_DeviceParameter -> set_SERVICE_Mode() skipped: ' + err); }
				else { this.log.error('get_DeviceParameter -> set_SERVICE_Mode() ERROR: ' + err); }
				throw new Error(err && err.message ? err.message : err);	// without the mode the read would be rejected anyway
			}
		}
		else if (Parameter.levelRead === 'FACTORY') {
			try {
				await this.set_FACTORY_Mode();
				readModeChanged = true;
			} catch (err) {
				if (this._isCooldownError(err)) { this.log.debug('get_DeviceParameter -> set_FACTORY_Mode() skipped: ' + err); }
				else { this.log.error('get_DeviceParameter -> set_FACTORY_Mode() ERROR: ' + err); }
				throw new Error(err && err.message ? err.message : err);
			}
		}

		if ((String(Parameter.id) == 'CEL') && (sensor_temperature_present == false)) { skipp = true; }
		if ((String(Parameter.id) == 'BAR') && (sensor_pressure_present == false)) { skipp = true; }
		if ((String(Parameter.id) == 'CND') && (sensor_conductivity_present == false)) { skipp = true; }

		if (!skipp) {
			try {
				if (moreMessages) {this.log.info('Reading Parameter ' + String(Parameter.id) + ' from device'); }
				if (this.syrApiClient != null) {
					interfaceBusy = true;
					const deviceResponse = await this.deviceRequest('get/' + String(Parameter.id));
					interfaceBusy = false;
					interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
					if (deviceResponse.status === 200) {
						NetworkDevices.LeakageDevice_responding = true;
						this.setInstanceLED();
						if (apiResponseInfoMessages) {this.log.info('syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }
						if (readModeChanged) {
							try { await this.clear_SERVICE_FACTORY_Mode(); }
							catch (err) { this.log.error('async get_DeviceParameter(Parameter) -> await this.clear_SERVICE_FACTORY_Mode() - ERROR: ' + err); }
						}
						this.checkIfSpecialActionAfterParameterRead(Parameter, deviceResponse.data);
						return deviceResponse.data;
					}
					NetworkDevices.LeakageDevice_responding = true;
					this.setInstanceLED();
					this.log.error('Error reading device parameter ' + String(Parameter.id) + ': response status: ' + String(deviceResponse.status) + ' ' + String(deviceResponse.statusText));
				}
				else {
					this.log.error('syrApiClient is not initialized!');
				}
			} catch (err) {
				// Reste interfaceBusy flag
				interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
				interfaceBusy = false;
				NetworkDevices.LeakageDevice_responding = false;
				this.setInstanceLED();
				// never leave the device in SERVICE / FACTORY mode after a failed read (best effort)
				if (readModeChanged) {
					try { await this.clear_SERVICE_FACTORY_Mode(); }
					catch (clrErr) { this.log.warn('get_DeviceParameter -> could not clear SERVICE/FACTORY mode after failed read: ' + clrErr); }
				}
				if (this._isCooldownError(err)) {
					this.log.debug('async get_DeviceParameter(Parameter): ' + err.message);
				} else if (err.response) {
					// The request was made and the server responded with a status code
					this.log.error('async get_DeviceParameter(Parameter): Response Code: ' + String(err.message));
				} else if (err.request) {
					// The request was made but no response was received
					// `error.request` is an instance of XMLHttpRequest in the browser and an instance of
					// http.ClientRequest in node.js<div></div>
					this.log.error('async get_DeviceParameter(Parameter): Request got no response: ' + err.message);
				} else {
					// Something happened in setting up the request that triggered an Error
					this.log.error('async get_DeviceParameter(Parameter): Error: ' + err.message);
				}			//throw new Error(err.message);
				throw new Error(err.message);
			}
		} else {
			this.log.debug('Sensor ' + String(Parameter.id) + ' not present -> readout skipped');
			return null;
		}
	}

	/**
	 * check if we have to do some special things after we got
	 * data back from device
	 * @param {*} Parameter - Deviceparameter object
	 * @param {*} data - data response data from device (JSON data)
	 */
	async checkIfSpecialActionAfterParameterRead(Parameter, data)
	{
		try{
			switch (Parameter.id) {
				case 'SFV':
					if (data['getSFV'] == 1) { this.log.warn('New firmware is available for your SafeTech Connect device!'); }
					break;
				case '71':
					if (data['get71'] == 1) { this.log.warn('Leakage protection is deaktivated! To aktivate it, set object 71 back to 0.'); }
					break;
				case 'FSA':
					if (data['getFSA'] == 0) {
						this.log.warn('Floorsensor not paired');
						// set readParameter flag to false to end reading FSA Status of pairing
						DeviceParameters.FSA.readParameter = false;
					}
					else if (data['getFSA'] == 1) {
						this.log.warn('Floorsensor pairing in progress (30s timeout)');
					}
					else if (data['getFSA'] == 2) {
						this.log.warn('Floorsensor paired OK');
						// set readParameter flag to false to end reading FSA Status of pairing
						DeviceParameters.FSA.readParameter = false;
					}
					break;
			}
		} catch (err) {
			this.log.error('[async checkIfSpecialActionafterParameterRead(Parameter, data)] ' + err);
		}

	}

	/**
	 * Putts the a value to the Device
	 * @param {Object} Parameter - DeviceParameter Object
	 * @param {any} Value - Value to send to the device
	 * @returns axios response data OR error
	 */
	async set_DevieParameter(Parameter, Value) {
		const isPriority = PRIORITY_WRITE_IDS.has(String(Parameter.id));
		if (!this._inDeviceJob()) {
			if (isPriority) {
				return this.runDeviceJob(() => this.set_DevieParameter(Parameter, Value), { priority: true });
			}
			if (this._deviceRecoveryActive) {
				this.log.warn('WAMO device is in communication cooldown - write rejected');
				throw new Error('WAMO device cooldown active');
			}
			return this.runDeviceJob(() => this.set_DevieParameter(Parameter, Value));
		}

		let oldParameter = null;	// place to store old value of the parameter we will change
		let set_without_value = false; // Flag if this parameter has a set value

		// do we have a value to set?
		if(Value == null){set_without_value = true;}

		// can we read this parameter from device?
		if (Parameter.readCommand != null && !isPriority) {oldParameter = await this.get_DeviceParameter(Parameter);}	// valve commands go out without a pre-read

		// Flag indicating if we had to modifiy Admin Mode
		let writeModeChanged = false;

		this.log.debug(`[set_DevieParameter(Parameter, Value)] ${Parameter.id} Value: ${String(Value)}`);

		// is parameter writable?
		if (Parameter.writeCommand === null) {
			this.log.warn('[async set_DevieParameter(Parameter, Value)] Parameter ID ' + String(Parameter.id) + ' can not be written!');
			throw new Error('Parameter ID ' + String(Parameter.id) + ' can not be written!');
		}

		// Do we need special permission to write this parameter?
		if (Parameter.levelWrite === 'SERVICE') {
			try {
				await this.set_SERVICE_Mode();
				writeModeChanged = true;
			}
			catch (err) {
				this.log.error('async set_DevieParameter(Parameter, Value) -> await this.set_SERVICE_Mode() ERROR: ' + err);
			}
		}
		else if (Parameter.levelWrite === 'FACTORY') {
			try {
				await this.set_FACTORY_Mode();
				writeModeChanged = true;
			}
			catch (err) {
				this.log.error('async set_DevieParameter(Parameter, Value) -> await this.set_FACTORY_Mode() ERROR: ' + err);
			}
		}

		try {
			if (moreMessages) {this.log.info('Writing Parameter ' + String(Parameter.id) + ' value: ' + String(Value) + ' to device'); }

			if (this.syrApiClient != null) {
				interfaceBusy = true;
				let deviceResponse = null;
				const setRetries = isPriority ? 2 : 0;
				if (set_without_value) {
					deviceResponse = await this._deviceRequestRetry('set/' + String(Parameter.id), setRetries);
				} else {
					deviceResponse = await this._deviceRequestRetry('set/' + String(Parameter.id) + '/' + String(Value), setRetries);
				}
				interfaceBusy = false;
				interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
				if (deviceResponse.status === 200) {
					NetworkDevices.LeakageDevice_responding = true;
					this.setInstanceLED();
					if (apiResponseInfoMessages) {this.log.info('syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }

					// did we have a problem?
					if ((JSON.stringify(deviceResponse.data)).includes('ERROR')) {
						try {
							// was there an old parameter we can restore?
							if (oldParameter != null) {
								this.log.warn('Restoring old content: ' + String(oldParameter['get' + Parameter.id]));
								await this.setStateAsync(Parameter.statePath + '.' + Parameter.id, { val: oldParameter, ack: true });
							}
						} catch (err) {
							this.log.error('async set_DevieParameter(Parameter, Value) -> await this.setStateAsync(Parameter.statePath + \'.\' + Parameter.id, { val: oldParameter, ack: true }); ERROR: ' + err);
						}
						throw new Error(('Error modifiing device parameter: ' + JSON.stringify(deviceResponse.data)));
					}
					else {
						// writing value ACKNOWLAGED back into state
						try {
							await this.setStateAsync(Parameter.statePath + '.' + Parameter.id, { val: Value, ack: true });
						} catch (err) {
							this.log.error('async set_DevieParameter(Parameter, Value) -> await this.setStateAsync(Parameter.statePath + \'.\' + Parameter.id, { val: Value, ack: true }) ERROR: ' + err);
						}
					}
					if (writeModeChanged) {
						try { await this.clear_SERVICE_FACTORY_Mode(); }
						catch (err) { this.log.error('async set_DevieParameter(Parameter) -> await this.clear_SERVICE_FACTORY_Mode() - ERROR: ' + err); }
					}
					return deviceResponse.data;
				}
				NetworkDevices.LeakageDevice_responding = true;
				this.setInstanceLED();

				if (writeModeChanged) {
					try { await this.clear_SERVICE_FACTORY_Mode(); }
					catch (err) { this.log.error('async set_DevieParameter(Parameter) -> await this.clear_SERVICE_FACTORY_Mode() - ERROR: ' + err); }
				}

				this.log.error('Error reading device parameter ' + String(Parameter.id) + ': response status: ' + String(deviceResponse.status) + ' ' + String(deviceResponse.statusText));
			}
			else {
				this.log.error('syrApiClient is not initialized!');
			}
		} catch (err) {
			// Reset interfaceBusy Flag
			interfaceBusy = false;
			interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
			NetworkDevices.LeakageDevice_responding = false;
			this.setInstanceLED();
			if (err.response) {
				// The request was made and the server responded with a status code
				this.log.error('async set_DevieParameter(Parameter): Response Code: ' + String(err.message));
			} else if (err.request) {
				// The request was made but no response was received
				// `error.request` is an instance of XMLHttpRequest in the browser and an instance of
				// http.ClientRequest in node.js<div></div>
				this.log.error('async set_DevieParameter(Parameter): Request got no response: ' + err.message);
			} else {
				// Something happened in setting up the request that triggered an Error
				this.log.error('async set_DevieParameter(Parameter): Error: ' + err.message);
			}			//throw new Error(err.message);
			throw new Error(err.message);
		}
	}

	/**
	 * Pulls profile parameter data from the device
	 * @param {number} ProfileNumber - profile number
	 * @param {String} ParameterID - Profile parameter ID (without number)
	 * @returns Readed Value from Device (JSON Format) or ERROR
	 */
	async get_DevieProfileParameter(ProfileNumber, ParameterID) {
		this.log.debug(`[getDevieParameter(ParameterID)] ${ParameterID} Profile ${ProfileNumber}`);

		try {
			if (moreMessages) {this.log.info('Reading Profile Parameter: ' + ParameterID + String(ProfileNumber) + ' from device'); }
			if (this.syrApiClient != null) {
				interfaceBusy = true;
				const deviceResponse = await this.deviceRequest('get/' + ParameterID + String(ProfileNumber));
				interfaceBusy = false;
				interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
				if (deviceResponse.status === 200) {
					NetworkDevices.LeakageDevice_responding = true;
					this.setInstanceLED();
					if (apiResponseInfoMessages) {this.log.info('syrApiClient response: ' + JSON.stringify(deviceResponse.data)); }
					return deviceResponse.data;
				}
				NetworkDevices.LeakageDevice_responding = true;
				this.setInstanceLED();
				this.log.error('Error reading device parameter ' + ParameterID + String(ProfileNumber) + ': response status: ' + String(deviceResponse.status) + ' ' + String(deviceResponse.statusText));
			}
			else {
				this.log.error('syrApiClient is not initialized!');
			}
		} catch (err) {
			// Reset interfaceBusy Flag
			interfaceBusy = false;
			interfaceBusyCounter = 0;	// Counter of interfaceBusy Reqwuest reset
			NetworkDevices.LeakageDevice_responding = false;
			this.setInstanceLED();
			if (err.response) {
				// The request was made and the server responded with a status code
				this.log.error('async get_DevieProfileParameter(ProfileNumber, ParameterID, IPadress, Port): Response Code: ' + String(err.message));
			} else if (err.request) {
				// The request was made but no response was received
				// `error.request` is an instance of XMLHttpRequest in the browser and an instance of
				// http.ClientRequest in node.js<div></div>
				this.log.error('async get_DevieProfileParameter(ProfileNumber, ParameterID, IPadress, Port): Request got no response: ' + err.message);
			} else {
				// Something happened in setting up the request that triggered an Error
				this.log.error('async get_DevieProfileParameter(ProfileNumber, ParameterID, IPadress, Port): Error: ' + err.message);
			}			//throw new Error(err.message);
			throw new Error(err.message);
		}
	}

	/**
	 * sets AVAILABLE state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPAx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PA(ProfileNumber, value) {
		try {

			this.log.debug('async state_profile_PA(ProfileNumber, value) value: ' + JSON.stringify(value) + ' Profilnummer: ' + String(ProfileNumber));
			const profileAvailable = parseInt(String(value['getPA' + String(ProfileNumber)]));
			let crStaResult = null;
			let stStaResult = null;
			let currentStatePath = '';
			let currentstateObject = '';
			this.log.debug('async state_profile_PA(ProfileNumber, value) -> const profileAvailable = value[\'getPA\' + String(ProfileNumber)]; = ' + String(profileAvailable));

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PA1.statePath) + '.' + String(DeviceParameters.PA1.id);
					currentstateObject = Object(DeviceParameters.PA1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PA2.statePath) + '.' + String(DeviceParameters.PA2.id);
					currentstateObject = Object(DeviceParameters.PA2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PA3.statePath) + '.' + String(DeviceParameters.PA3.id);
					currentstateObject = Object(DeviceParameters.PA3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PA4.statePath) + '.' + String(DeviceParameters.PA4.id);
					currentstateObject = Object(DeviceParameters.PA4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PA5.statePath) + '.' + String(DeviceParameters.PA5.id);
					currentstateObject = Object(DeviceParameters.PA5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PA6.statePath) + '.' + String(DeviceParameters.PA6.id);
					currentstateObject = Object(DeviceParameters.PA6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PA7.statePath) + '.' + String(DeviceParameters.PA7.id);
					currentstateObject = Object(DeviceParameters.PA7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PA8.statePath) + '.' + String(DeviceParameters.PA8.id);
					currentstateObject = Object(DeviceParameters.PA8.objectdefinition);
					break;
				default:
					this.log.error('async state_profile_PA(ProfileNumber, value) -> switch (ProfileNumber) hit \'default:\'');
					break;
			}

			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileAvailable));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileAvailable, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {
				if (profileAvailable == 1) {this.log.info('Profile ' + String(ProfileNumber) + ' is available'); }
				else {this.log.info('Profile ' + String(ProfileNumber) + ' is not available'); }
			}
			return true;
		} catch (err) {
			this.log.error('async state_profile_PA(ProfileNumber, value) ERROR: ' + err);
			throw new Error(err);
		}
	}

	/**
	 * sets NAME state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPNx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PN(ProfileNumber, value) {
		try {
			const profileName = String(value['getPN' + String(ProfileNumber)]);
			let crStaResult = null;
			let stStaResult = null;
			let currentStatePath = '';
			let currentstateObject = '';

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PN1.statePath) + '.' + String(DeviceParameters.PN1.id);
					currentstateObject = Object(DeviceParameters.PN1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PN2.statePath) + '.' + String(DeviceParameters.PN2.id);
					currentstateObject = Object(DeviceParameters.PN2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PN3.statePath) + '.' + String(DeviceParameters.PN3.id);
					currentstateObject = Object(DeviceParameters.PN3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PN4.statePath) + '.' + String(DeviceParameters.PN4.id);
					currentstateObject = Object(DeviceParameters.PN4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PN5.statePath) + '.' + String(DeviceParameters.PN5.id);
					currentstateObject = Object(DeviceParameters.PN5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PN6.statePath) + '.' + String(DeviceParameters.PN6.id);
					currentstateObject = Object(DeviceParameters.PN6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PN7.statePath) + '.' + String(DeviceParameters.PN7.id);
					currentstateObject = Object(DeviceParameters.PN7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PN8.statePath) + '.' + String(DeviceParameters.PN8.id);
					currentstateObject = Object(DeviceParameters.PN8.objectdefinition);
					break;
			}

			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileName));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileName, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {this.log.info('Profile ' + String(ProfileNumber) + ' name is ' + profileName); }
			return true;
		} catch (err) {
			this.log.error(err.message);
			throw new Error(err);
		}
	}

	/**
	 * sets QUANTITY LIMITATION state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPVx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PV(ProfileNumber, value) {
		try {
			let currentStatePath = '';
			let crStaResult = null;
			let stStaResult = null;
			let currentstateObject = '';

			const profileQuantityLimitation = parseInt(String(value['getPV' + String(ProfileNumber)]));
			this.log.debug('async state_profile_PV(ProfileNumber, value) -> const profileQuantityLimitation = ' + String(profileQuantityLimitation));

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PV1.statePath) + '.' + String(DeviceParameters.PV1.id);
					currentstateObject = Object(DeviceParameters.PV1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PV2.statePath) + '.' + String(DeviceParameters.PV2.id);
					currentstateObject = Object(DeviceParameters.PV2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PV3.statePath) + '.' + String(DeviceParameters.PV3.id);
					currentstateObject = Object(DeviceParameters.PV3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PV4.statePath) + '.' + String(DeviceParameters.PV4.id);
					currentstateObject = Object(DeviceParameters.PV4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PV5.statePath) + '.' + String(DeviceParameters.PV5.id);
					currentstateObject = Object(DeviceParameters.PV5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PV6.statePath) + '.' + String(DeviceParameters.PV6.id);
					currentstateObject = Object(DeviceParameters.PV6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PV7.statePath) + '.' + String(DeviceParameters.PV7.id);
					currentstateObject = Object(DeviceParameters.PV7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PV8.statePath) + '.' + String(DeviceParameters.PV8.id);
					currentstateObject = Object(DeviceParameters.PV8.objectdefinition);
					break;
			}
			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileQuantityLimitation));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileQuantityLimitation, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {
				if (profileQuantityLimitation == 0) {this.log.info('Profile ' + String(ProfileNumber) + ' maximum volume limit disabled'); }
				else { this.log.info('Profile ' + String(ProfileNumber) + ' maximum volume limit is ' + String(profileQuantityLimitation) + 'l'); }
			}
			return true;
		} catch (err) {
			this.log.error('async state_profile_PV(ProfileNumber, value) ERROR: ' + err);
			throw new Error(err);
		}
	}

	/**
	 * sets TIME LIMITATION state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPTx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PT(ProfileNumber, value) {
		try {
			let currentStatePath = '';
			let crStaResult = null;
			let stStaResult = null;
			let currentstateObject = '';

			const profileTimeLimitation = parseInt(String(value['getPT' + String(ProfileNumber)]));
			this.log.debug('async state_profile_PT(ProfileNumber, value) -> const profileTimeLimitation = ' + String(profileTimeLimitation));

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PT1.statePath) + '.' + String(DeviceParameters.PT1.id);
					currentstateObject = Object(DeviceParameters.PT1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PT2.statePath) + '.' + String(DeviceParameters.PT2.id);
					currentstateObject = Object(DeviceParameters.PT2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PT3.statePath) + '.' + String(DeviceParameters.PT3.id);
					currentstateObject = Object(DeviceParameters.PT3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PT4.statePath) + '.' + String(DeviceParameters.PT4.id);
					currentstateObject = Object(DeviceParameters.PT4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PT5.statePath) + '.' + String(DeviceParameters.PT5.id);
					currentstateObject = Object(DeviceParameters.PT5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PT6.statePath) + '.' + String(DeviceParameters.PT6.id);
					currentstateObject = Object(DeviceParameters.PT6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PT7.statePath) + '.' + String(DeviceParameters.PT7.id);
					currentstateObject = Object(DeviceParameters.PT7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PT8.statePath) + '.' + String(DeviceParameters.PT8.id);
					currentstateObject = Object(DeviceParameters.PT8.objectdefinition);
					break;
			}
			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileTimeLimitation));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileTimeLimitation, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {
				if (profileTimeLimitation == 0) {this.log.info('Profile ' + String(ProfileNumber) + ' maximum time limit is disabled'); }
				else {this.log.info('Profile ' + String(ProfileNumber) + ' maximum time limit is ' + String(profileTimeLimitation) + 'min'); }
			}
			return true;
		} catch (err) {
			this.log.error(err.message);
			throw new Error(err);
		}
	}

	/**
	 * sets MAXIMUM FLOW state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPFx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PF(ProfileNumber, value) {
		try {
			let currentStatePath = '';
			let crStaResult = null;
			let stStaResult = null;
			let currentstateObject = '';
			const profileMaximumFlow = parseInt(String(value['getPF' + String(ProfileNumber)]));

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PF1.statePath) + '.' + String(DeviceParameters.PF1.id);
					currentstateObject = Object(DeviceParameters.PF1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PF2.statePath) + '.' + String(DeviceParameters.PF2.id);
					currentstateObject = Object(DeviceParameters.PF2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PF3.statePath) + '.' + String(DeviceParameters.PF3.id);
					currentstateObject = Object(DeviceParameters.PF3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PF4.statePath) + '.' + String(DeviceParameters.PF4.id);
					currentstateObject = Object(DeviceParameters.PF4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PF5.statePath) + '.' + String(DeviceParameters.PF5.id);
					currentstateObject = Object(DeviceParameters.PF5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PF6.statePath) + '.' + String(DeviceParameters.PF6.id);
					currentstateObject = Object(DeviceParameters.PF6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PF7.statePath) + '.' + String(DeviceParameters.PF7.id);
					currentstateObject = Object(DeviceParameters.PF7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PF8.statePath) + '.' + String(DeviceParameters.PF8.id);
					currentstateObject = Object(DeviceParameters.PF8.objectdefinition);
					break;
			}
			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileMaximumFlow));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileMaximumFlow, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {
				if (profileMaximumFlow == 0) {this.log.info('Profile ' + String(ProfileNumber) + ' maximum flow is disabled'); }
				else {this.log.info('Profile ' + String(ProfileNumber) + ' maximum flow is ' + String(profileMaximumFlow) + 'l/h'); }
			}

			return true;
		} catch (err) {
			this.log.error(err.message);
			throw new Error(err);
		}
	}

	/**
	 * sets MICROLEAK DETECTION state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPMx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PM(ProfileNumber, value) {
		try {
			const profileMicroleackageDetection = parseInt(String(value['getPM' + String(ProfileNumber)]));
			let crStaResult = null;
			let stStaResult = null;
			let currentStatePath = '';
			let currentstateObject = '';

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PM1.statePath) + '.' + String(DeviceParameters.PM1.id);
					currentstateObject = Object(DeviceParameters.PM1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PM2.statePath) + '.' + String(DeviceParameters.PM2.id);
					currentstateObject = Object(DeviceParameters.PM2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PM3.statePath) + '.' + String(DeviceParameters.PM3.id);
					currentstateObject = Object(DeviceParameters.PM3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PM4.statePath) + '.' + String(DeviceParameters.PM4.id);
					currentstateObject = Object(DeviceParameters.PM4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PM5.statePath) + '.' + String(DeviceParameters.PM5.id);
					currentstateObject = Object(DeviceParameters.PM5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PM6.statePath) + '.' + String(DeviceParameters.PM6.id);
					currentstateObject = Object(DeviceParameters.PM6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PM7.statePath) + '.' + String(DeviceParameters.PM7.id);
					currentstateObject = Object(DeviceParameters.PM7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PM8.statePath) + '.' + String(DeviceParameters.PM8.id);
					currentstateObject = Object(DeviceParameters.PM8.objectdefinition);
					break;
				default:
					this.log.error('async state_profile_PM(ProfileNumber, value) -> switch (ProfileNumber) hit \'default:\'');
					break;
			}

			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileMicroleackageDetection));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileMicroleackageDetection, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {
				if (profileMicroleackageDetection == 0) {this.log.info('Profile ' + String(ProfileNumber) + ' Microleak Detektion is disabled'); }
				else {this.log.info('Profile ' + String(ProfileNumber) + ' Microleak Detektion is enabled'); }
			}
			return true;
		} catch (err) {
			this.log.error('async state_profile_PM(ProfileNumber, value) ERROR: ' + err);
			throw new Error(err);
		}
	}

	/**
	 * sets RETURNE TIME TO STANDARD PROFILE state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPRx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PR(ProfileNumber, value) {
		try {
			let currentStatePath = '';
			let crStaResult = null;
			let stStaResult = null;
			let currentstateObject = '';
			const profileReturnTime = parseInt(String(value['getPR' + String(ProfileNumber)]));

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PR1.statePath) + '.' + String(DeviceParameters.PR1.id);
					currentstateObject = Object(DeviceParameters.PR1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PR2.statePath) + '.' + String(DeviceParameters.PR2.id);
					currentstateObject = Object(DeviceParameters.PR2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PR3.statePath) + '.' + String(DeviceParameters.PR3.id);
					currentstateObject = Object(DeviceParameters.PR3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PR4.statePath) + '.' + String(DeviceParameters.PR4.id);
					currentstateObject = Object(DeviceParameters.PR4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PR5.statePath) + '.' + String(DeviceParameters.PR5.id);
					currentstateObject = Object(DeviceParameters.PR5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PR6.statePath) + '.' + String(DeviceParameters.PR6.id);
					currentstateObject = Object(DeviceParameters.PR6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PR7.statePath) + '.' + String(DeviceParameters.PR7.id);
					currentstateObject = Object(DeviceParameters.PR7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PR8.statePath) + '.' + String(DeviceParameters.PR8.id);
					currentstateObject = Object(DeviceParameters.PR8.objectdefinition);
					break;
			}
			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileReturnTime));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileReturnTime, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {this.log.info('Profile ' + String(ProfileNumber) + ' return time to default profile is ' + String(profileReturnTime) + 'h'); }

			return true;
		} catch (err) {
			this.log.error(err.message);
			throw new Error(err);
		}
	}

	/**
	 * sets BUZZER state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPRx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PB(ProfileNumber, value) {
		try {
			const profileBuzzer = parseInt(String(value['getPB' + String(ProfileNumber)]));
			let crStaResult = null;
			let stStaResult = null;
			let currentStatePath = '';
			let currentstateObject = '';

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PB1.statePath) + '.' + String(DeviceParameters.PB1.id);
					currentstateObject = Object(DeviceParameters.PB1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PB2.statePath) + '.' + String(DeviceParameters.PB2.id);
					currentstateObject = Object(DeviceParameters.PB2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PB3.statePath) + '.' + String(DeviceParameters.PB3.id);
					currentstateObject = Object(DeviceParameters.PB3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PB4.statePath) + '.' + String(DeviceParameters.PB4.id);
					currentstateObject = Object(DeviceParameters.PB4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PB5.statePath) + '.' + String(DeviceParameters.PB5.id);
					currentstateObject = Object(DeviceParameters.PB5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PB6.statePath) + '.' + String(DeviceParameters.PB6.id);
					currentstateObject = Object(DeviceParameters.PB6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PB7.statePath) + '.' + String(DeviceParameters.PB7.id);
					currentstateObject = Object(DeviceParameters.PB7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PB8.statePath) + '.' + String(DeviceParameters.PB8.id);
					currentstateObject = Object(DeviceParameters.PB8.objectdefinition);
					break;
			}


			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileBuzzer));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileBuzzer, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {
				if (profileBuzzer == 1) {this.log.info('Profile ' + String(ProfileNumber) + ' buzzer is on'); }
				else {this.log.info('Profile ' + String(ProfileNumber) + ' buzzer is not on'); }
			}
			return true;
		} catch (err) {
			this.log.error(err.message);
			throw new Error(err);
		}
	}

	/**
	 * sets LEACKAGE WARNING state of Profile X
	 * @param {number} ProfileNumber - Profile number
	 * @param {JSON} value - Value from Device eg {"getPWx": "x"}
	 * @returns true OR error
	 */
	async state_profile_PW(ProfileNumber, value) {
		try {
			const profileLeackageWarning = parseInt(String(value['getPW' + String(ProfileNumber)]));
			let crStaResult = null;
			let stStaResult = null;
			let currentStatePath = '';
			let currentstateObject = '';

			switch (ProfileNumber) {
				case 1:
					currentStatePath = String(DeviceParameters.PW1.statePath) + '.' + String(DeviceParameters.PW1.id);
					currentstateObject = Object(DeviceParameters.PW1.objectdefinition);
					break;
				case 2:
					currentStatePath = String(DeviceParameters.PW2.statePath) + '.' + String(DeviceParameters.PW2.id);
					currentstateObject = Object(DeviceParameters.PW2.objectdefinition);
					break;
				case 3:
					currentStatePath = String(DeviceParameters.PW3.statePath) + '.' + String(DeviceParameters.PW3.id);
					currentstateObject = Object(DeviceParameters.PW3.objectdefinition);
					break;
				case 4:
					currentStatePath = String(DeviceParameters.PW4.statePath) + '.' + String(DeviceParameters.PW4.id);
					currentstateObject = Object(DeviceParameters.PW4.objectdefinition);
					break;
				case 5:
					currentStatePath = String(DeviceParameters.PW5.statePath) + '.' + String(DeviceParameters.PW5.id);
					currentstateObject = Object(DeviceParameters.PW5.objectdefinition);
					break;
				case 6:
					currentStatePath = String(DeviceParameters.PW6.statePath) + '.' + String(DeviceParameters.PW6.id);
					currentstateObject = Object(DeviceParameters.PW6.objectdefinition);
					break;
				case 7:
					currentStatePath = String(DeviceParameters.PW7.statePath) + '.' + String(DeviceParameters.PW7.id);
					currentstateObject = Object(DeviceParameters.PW7.objectdefinition);
					break;
				case 8:
					currentStatePath = String(DeviceParameters.PW8.statePath) + '.' + String(DeviceParameters.PW8.id);
					currentstateObject = Object(DeviceParameters.PW8.objectdefinition);
					break;
				default:
					this.log.error('async state_profile_PA(ProfileNumber, value) -> switch (ProfileNumber) hit \'default:\'');
					break;
			}

			this.log.debug('State path before setStateAsync = ' + currentStatePath);
			this.log.debug('Value before setStateAsync = ' + String(profileLeackageWarning));

			crStaResult = await this.setObjectNotExistsAsync(currentStatePath, Object(currentstateObject));
			this.log.debug('result from setObjectNotExistsAsync = ' + JSON.stringify(crStaResult));

			stStaResult = await this.setStateAsync(currentStatePath, { val: profileLeackageWarning, ack: true });
			this.log.debug('result from setStateAsync = ' + JSON.stringify(stStaResult));

			// update RAW state
			this.setStateAsync(adapterChannels.DeviceRawData.path + '.' + currentStatePath.substring(currentStatePath.lastIndexOf('.') + 1, currentStatePath.length - 1) + String(ProfileNumber), { val: JSON.stringify(value), ack: true });

			if (valuesInfoMessages) {
				if (profileLeackageWarning == 0) {this.log.info('Profile ' + String(ProfileNumber) + ' Leakage Warning disabled'); }
				else {this.log.info('Profile ' + String(ProfileNumber) + ' Leakage Warning is enabled'); }
			}
			return true;
		} catch (err) {
			this.log.error(err.message);
			throw new Error(err);
		}
	}
}

/**
 * Timer event handler
 * [alarm]
 */
async function alarm_poll() {
	if (alarm_poll_running) {
		if (myAdapter && !hideTriggerMessages) {
			myAdapter.log.info('Trigger: Alarm Timer skipped (previous run still active)');
		}
		return;
	}
	alarm_poll_running = true;
	try {
		await myAdapter.alarm_TimerTick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	} finally {
		alarm_poll_running = false;
	}
}

/**
 * Timer event handler
 * [short]
 */
async function short_poll() {
	if (short_poll_running) {
		if (myAdapter && !hideTriggerMessages) {
			myAdapter.log.info('Trigger: Short Timer skipped (previous run still active)');
		}
		return;
	}
	short_poll_running = true;
	try {
		await myAdapter.short_TimerTick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	} finally {
		short_poll_running = false;
	}
}

/**
 * Timer event handler
 * [long]
 */
async function long_poll() {
	if (long_poll_running) {
		if (myAdapter && !hideTriggerMessages) {
			myAdapter.log.info('Trigger: Long Timer skipped (previous run still active)');
		}
		return;
	}
	long_poll_running = true;
	try {
		await myAdapter.long_TimerTick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	} finally {
		long_poll_running = false;
	}
}

/**
 * Timer event handler
 * [very long]
 */
async function very_long_poll() {
	if (very_long_poll_running) {
		if (myAdapter && !hideTriggerMessages) {
			myAdapter.log.info('Trigger: Very Long Timer skipped (previous run still active)');
		}
		return;
	}
	very_long_poll_running = true;
	try {
		await myAdapter.very_long_TimerTick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	} finally {
		very_long_poll_running = false;
	}
}

/**
 * Cron event handler
 * [daily]
 */
async function cron_poll_day() {
	try {
		await myAdapter.alarm_cron_day_Tick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}

}

/**
 * Cron event handler
 * [weekly]
 */
async function cron_poll_week() {
	try {
		await myAdapter.alarm_cron_week_Tick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}

}

/**
 * Cron event handler
 * [monthly]
 */
async function cron_poll_month() {
	try {
		await myAdapter.alarm_cron_month_Tick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}

}

/**
 * Cron event handler
 * [yearly]
 */
async function cron_poll_year() {
	try {
		await myAdapter.alarm_cron_year_Tick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}

}

/**
 * Cron event handler
 * [jam protection]
 */
async function cron_poll_jam_protection() {
	try {
		await myAdapter.alarm_corn_jam_protection_Tick();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}
}

/**
 * Cron event handler
 * [Floor Sensors 1 loop]
 */
async function cron_poll_FloorSensor_1() {
	try {
		await myAdapter.alarm_cron_FloorSensor_Tick_1();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}
}

/**
 * Cron event handler
 * [Floor Sensors 2 loop]
 */
async function cron_poll_FloorSensor_2() {
	try {
		await myAdapter.alarm_cron_FloorSensor_Tick_2();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}
}

/**
 * Cron event handler
 * [Floor Sensors 3 loop]
 */
async function cron_poll_FloorSensor_3() {
	try {
		await myAdapter.alarm_cron_FloorSensor_Tick_3();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}
}

/**
 * Cron event handler
 * [Floor Sensors 4 loop]
 */
async function cron_poll_FloorSensor_4() {
	try {
		await myAdapter.alarm_cron_FloorSensor_Tick_4();
	} catch (err) {
		console.log(err);
		//throw new Error(err);
	}
}

//===================================================

if (require.main !== module) {
	// Export the constructor in compact mode
	/**
	 * @param {Partial<utils.AdapterOptions>} [options={}]
	 */
	module.exports = (options) => new wamo(options);
} else {
	// otherwise start the instance directly
	new wamo();
}


