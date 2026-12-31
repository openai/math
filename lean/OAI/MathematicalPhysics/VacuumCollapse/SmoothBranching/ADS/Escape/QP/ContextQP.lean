module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroBridgeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge.APIEdgeRMS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIMosaic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIScore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFloor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSkyThroat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Actual-packet estimates: the local representative

Inputs to `PacketAPI`. Compare ADS `yescape`, applying packet estimates
from `ysoft`. Here:

* Set up a shell-scale cabin. `Lab` packages the problem
  (and many contracts we'll use below it).
* Pick the local pair representative `xr` and rebuild the raw field
  `wire`. The physical field and its connection are well represented,
  in local L², by this and its connection projection.
* Away from the reflecting wall, also build smooth versions (diffusers)
  with controlled derivatives, leveraging all-orders Fréchet bandwidth.
* Make explicit smooth branches on each side of the wall for the doubled
  physical field and record the connection/gradient and solder identities.
* Pay for high chart derivatives of both the diffusers and the branches.

Throughout, time on the physical patch is **not** periodically identified.
Fourier-array and coefficient comparisons are on the long cylinder. We
localize the comparison to a day (small standard time width, enough to
cover our patch comfortably).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily Ultra.Grow

open Years Ultra Set Filter Action RM
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Years.TimePrice

set_option genSizeOf false in
set_option genInjectivity false in
/-- A fixed packet problem. -/
class Lab where
  [iRequest : Request]
  [iDesign : Design]
  [iScene : Scene]
  [iPace : Pace]
  [iDial : Dial]
  [iFleet : Years.Fleet]
  [iVessel : Vessel]
  [iStage : Stage]
  [iBench : Bench]
  [iPrimitive : Primitive]
  [iSeed : Strip.Seed]
  [iCargo : Cargo]
  [iTow : Tow]
  [iKit : Kit]
  [iRawKit : RawKit]
  [iKitSym : KitSym]
  [iMosaic : Null.Mosaic]
  [iTieSym : Null.TieSym]
  [iTie : Null.Tie]
  [iRakeData : Front.RakeData]
  [iSparse : Sparse]
  [iCabinAPI : Escape.CabinAPI]
  [iBounds : Escape.Bounds]
  [iSpine : Action.Spine]
  [iCargoOK : Action.CargoOK]
  [iStageCost : Action.StageCost]
  [iReflectionAPI : Action.ReflectionAPI]
  [iCovarianceAPI : Action.CovarianceAPI]
  [iBasic : Action.Strip.Basic]
  [iRecoverAPI : Action.RecoverAPI]
  [iExtractionCost : Action.ExtractionCost]
  [iGeoExterior : GeoExterior]
  [iBandAPI : Leak.BandAPI]
  [iRayShape : Leak.Rays.RayShape]
  [iStripe : Leak.Rays.Stripe]
  [iFloorAPI : Years.FloorAPI]
  [iTiming : Years.Timing]
  [iRunAPI : Years.RunAPI]
  [iBandsAPI : Null.BandsAPI]
  [iExtractionBandsAPI : Null.ExtractionBandsAPI]
  [iCutAPI : Null.CutAPI]
  [iDyadAPI : Null.DyadAPI]
  [iSlotAPI : Null.SlotAPI]
  [iBreachAPI : Null.BreachAPI]
  [iTieFormula : Null.TieFormula]
  [iTieTransferAPI : Null.TieTransferAPI]
  [iSessionAPI : Null.Core.SessionAPI]
  [iScoreAPI : Null.ScoreAPI]
  [iMosaicOK : Null.MosaicOK]
  [iRMSAPI : Null.Edge.RMSAPI]
  [iBaseAPI : RM.BaseAPI]
  [iGalaxyAPI : RM.GalaxyAPI]
  [iPaneAPI : RM.PaneAPI]
  [iRoughAPI : RM.RoughAPI]
  [iConAPI : RM.ConAPI]
  [iLocalGeoAPI : RM.LocalGeoAPI]
  [iStageOK : Action.StageOK]
  [iBrightSky : RM.BrightSky]
  [iPairingAPI : Action.PairingAPI]
  [iVoyage : Voyage]
  [iShot : Shot]
  [iSpan : Span]
  [iGoodSpan : GoodSpan]
  [iGoodShot : GoodShot]
  [iSharp : Sharp]
  [iSealed : Sealed]
  [iAtZero : AtZero]
  car : Hy Cabin
  valid : Valid car

attribute [instance_reducible, scoped instance] Lab.iRequest Lab.iDesign Lab.iScene Lab.iPace
  Lab.iDial Lab.iFleet Lab.iVessel Lab.iStage Lab.iBench Lab.iPrimitive Lab.iSeed Lab.iCargo
  Lab.iTow Lab.iKit Lab.iRawKit Lab.iKitSym Lab.iMosaic Lab.iTieSym Lab.iTie Lab.iRakeData
  Lab.iVoyage Lab.iShot Lab.iSpan
attribute [scoped instance] Lab.iSparse Lab.iCabinAPI Lab.iBounds Lab.iSpine Lab.iCargoOK
  Lab.iStageCost Lab.iReflectionAPI Lab.iCovarianceAPI Lab.iBasic Lab.iRecoverAPI
  Lab.iExtractionCost Lab.iGeoExterior Lab.iBandAPI Lab.iRayShape Lab.iStripe Lab.iFloorAPI
  Lab.iTiming Lab.iRunAPI Lab.iBandsAPI Lab.iExtractionBandsAPI Lab.iCutAPI Lab.iDyadAPI
  Lab.iSlotAPI Lab.iBreachAPI Lab.iTieFormula Lab.iTieTransferAPI Lab.iSessionAPI Lab.iScoreAPI
  Lab.iMosaicOK Lab.iRMSAPI Lab.iBaseAPI Lab.iGalaxyAPI Lab.iPaneAPI Lab.iRoughAPI Lab.iConAPI
  Lab.iLocalGeoAPI Lab.iStageOK Lab.iBrightSky Lab.iPairingAPI Lab.iGoodSpan Lab.iGoodShot
  Lab.iSharp Lab.iSealed Lab.iAtZero

export Lab (car valid)

variable [Lab]

/-! ## Scales -/

abbrev Λ [UIdx] : ℝ := car.Λ
abbrev R [UIdx] : ℝ := car.R
abbrev hub [UIdx] : ESU := car.c
abbrev tick [UIdx] : ℝ := hub.1
abbrev pitch [UIdx] : ℝ := P tick

theorem lam : Ev (Λ = R * pitch) := .of_forall rfl
theorem rp : Ev (0 < R) := valid.shape.mono fun h => h.pos
theorem rs : Ev (R ≤ 1) := valid.shape.mono fun h => h.le
theorem pp : Ev (0 < pitch) := .of_forall (P_pos _)
theorem lp : Ev (0 < Λ) := by ugrow [lam, rp, pp]

theorem np : Ev (0 < N) := .of_forall N_pos
theorem mp : Ev (0 < m) := .of_forall m_pos

theorem large : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

theorem fc : faint ≤ coarse := Budget.subpow_le_poly ..
theorem mf : m ≺[faint] 1 := by ugrow [large.one_strict]
theorem mc : m ≐[coarse] 1 := by ugrow [large.same_poly, mp]
theorem nf : 1 ≺[faint] N := by price [mf]
theorem nc : N ≐[coarse] 1 := by price [mc]

theorem Pf (t : Hy ℝ) : 1 ≺[faint] P t := by
  price [mf, Timing.P_lower t]

theorem Pc (t : Hy ℝ) : P t ≐[coarse] 1 := by
  price [mc, Timing.P_lower t, Timing.P_upper t]

theorem pc : pitch ≐[coarse] 1 := Pc tick

theorem lf : 1 ≺[faint] Λ := by ugrow [nf, valid.floor]
theorem lc : Λ ≐[coarse] 1 := by ugrow [lam, rp, rs, lf, pc, fc]
theorem rc : R ≐[coarse] 1 := by ugrow [lc, lam, pc]

/-! ## Representative time -/

def pan [UIdx] : Pane := (mark_near tick).choose
abbrev instant [UIdx] : ℝ := mark pan
abbrev freq [UIdx] : ℝ := P instant

theorem Lbig : Ev (10 ^ 5 ≤ L) := by price []

theorem hub_time : Ev (-0.72 * L ≤ tick ∧ tick ≤ tT - 0.04 * L) :=
  valid.shape.mono fun h => h.time

theorem hub_abs : Ev (|tick| ≤ M ^ (-1.001 : ℝ)) := by
  price [hub_time, Timing.tT_bounds]

theorem unwrap : Ev (|tick| + 4 < Period.len / 2) := by
  change Ev (|tick| + 4 < Yperiod / 2)
  price [hub_abs, Yperiod_bounds]

theorem marked : Ev (|instant - tick| ≤ 0.5) := by
  filter_upwards [unwrap] with i hu
  have h : arc tick instant ≤ paneStep / 2 := (mark_near tick).choose_spec
  rw [arc_comm, arc] at h
  have h' : |fold (instant - tick)| ≤ 0.5 := by price [h, paneStep_le]
  have hd : |fold (instant - tick) + tick| < Period.len / 2 := by price [hu, h']
  have e := fold_self hd
  rw [fold_fold_add, sub_add_cancel, fold_mark] at e
  price [e, h']

private theorem drift' (s t : Hy ℝ) (h : Ev (|s - t| ≤ 4)) : Ev (P s ≤ 2 * P t) :=
  (Timing.drift s t <| by
    have u : Ev (4 ≤ d ^ (-4 : ℝ)) := by price []
    exact (h.and u).mono fun g => (abs_fold_le _).trans (g.1.trans g.2)).mono fun g => g.1

theorem day_price {t : Hy ℝ} (ht : Ev (|t - tick| ≤ 4)) : P t ≐ pitch := by
  have h : Ev (|tick - t| ≤ 4) := ht.mono fun g => (abs_sub_comm ..).trans_le g
  have p : Ev (0 < P t) := .of_forall (P_pos _)
  ugrow [drift' t tick ht, drift' tick t h, pp, p]

theorem clocks : freq ≐ pitch := day_price (by price [marked])

/-- The day is a small buffer around the patch time. -/
def day [UIdx] : Set ℝ := {t | |t - tick| ≤ 0.2}

theorem day_cost {t : Hy ℝ} (ht : Ev (t ∈ day)) : P t ≐ pitch :=
  day_price (ht.mono fun h => h.trans (by norm_num))

theorem day_to_study :
    Ev (∀ t ∈ day, t ∈ history ∧ t ∈ Icc (-L) (tT + 1.4 * L)) := by
  filter_upwards [hub_time, Lbig] with i hub hL t ht
  change |t - tick| ≤ 0.2 at ht
  rw [history, mem_Icc, mem_Icc]
  price [hub, hL, ht]

theorem day_arc : Ev (∀ t ∈ day, arc t instant ≤ 1) := by
  filter_upwards [marked] with i h t ht
  change |t - tick| ≤ 0.2 at ht
  price [arc_le t instant, h, ht]

theorem works : 1 ≲[coarse] W instant := by
  have hi : Ev (instant ∈ hearth ∧ instant ≤ tT) := by
    simp only [hearth, mem_Icc]
    price [marked, hub_time, Lbig]
  have e := (Timing.pre instant hi).mono fun g => g.1
  price [e, Timing.mu_upper instant]

/-- The local representative in wave-pair variables. -/
def xr : Hy RunField := (FloorAPI.representative pan works).choose

theorem xr_ok : Representative pan xr :=
  (FloorAPI.representative pan works).choose_spec

/-- The corresponding raw representative, ending in a quadratic tie. -/
def wire [UIdx] : RawField := tied (injectPair xr)

open Micro

theorem wire_bank : MotifOver 0 faint (m ^ (-50:ℝ)) wire :=
  (xr_ok.tied_bound 0 (Nat.zero_le _)).mono (by
    change amp instant * freq ^ 30 ≲[faint] _
    price [Timing.P_upper instant, Timing.amp_upper instant])

theorem wire_motif : Motif 0 wire :=
  (wire_bank.mono_budget fc).mono (by price [mc])

theorem wire_agree : Agree wire rawV pan := xr_ok.agree

theorem wire_phase : Agree (projectPhase wire) (projectPhase rawV) pan :=
  wire_agree.op ExtractionCost.phase_deep
    (ExtractionCost.phase.shift.mono_budget (Budget.base_le _)).l2
    (wire_motif.ball.sub CargoOn.v.ball)

/-! ## Paying the energetic comparison on a small time slab -/

open MeasureTheory
open Gauge (L2)

def daySet [UIdx] : Set ESU := day ×ˢ univ
def dv [UIdx] := volESU.restrict daySet

theorem dv_mem [UIdx] : ∀ᵐ p ∂dv, p.1 ∈ day := by
  have h : MeasurableSet daySet :=
    (measurableSet_le (measurable_id.sub_const _).norm measurable_const).prod .univ
  exact (ae_restrict_mem h).mono fun _ hp => hp.1

theorem dv_short : Ev (dv ≤ cellVol (tick - 1)) := by
  refine .of_forall ?_
  intro i
  apply Measure.restrict_mono _ le_rfl
  refine prod_mono ?_ subset_rfl
  intro t ht
  change |t - tick| ≤ _ at ht
  rw [mem_Ioc]
  price [ht, four_le_len]

variable {I : Type} [Fintype I]

private theorem pane_cRep [UIdx] {u : CField I} {f} (h : CRep u f) :
    CRep (pane pan u) (fun x => (paneFn pan x.1 : ℂ) • f x) :=
  h.scalar (fun x => congrArg _ ((pane_narrow pan).periodic x.1))
    (memLp_cylVol (Complex.continuous_ofReal.comp
      ((pane_narrow pan).smooth.continuous.comp continuous_fst)))

theorem day_agree {u v : Hy (CField I)} {f : Hy (ESU → Arr I)}
    (hu : Ev (Fits 1 u)) (hf : Ev (CRep v f)) (h : Agree u v pan) :
    toFn u - f ≺₀g[coarse, L2 dv] 1 := by
  have he := (hu.and hf).mono fun q => pane_cRep ((CRep.to_fn q.1).sub q.2)
  apply ((((gbound_iff_rep he).mpr h.moot_pane).lcell (he.mono fun h => h.per) _
    ).lmeasure dv_short).ldomOn _ (.of_forall dv_mem)
  intro x hx
  obtain ⟨c, cpos, a⟩ := paneFn_lower
  have le : Ev (c ≤ paneFn pan x.1) :=
    (day_arc.and hx).mono fun h => a (h.1 _ h.2)
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  ugrow [le, cpos]

abbrev Ax := CEFE.Frm CEFE.TAlg

def aPack : Ax ≃ₗ[ℝ] (Ix.a → ℝ) := Pack.one Pack.alg
def eA := Pack.asCLM (Pack.enc aPack)
def eV := Pack.asCLM (Pack.enc Pack.state)
def rA := Pack.asCLM (Pack.re aPack)
def rV := Pack.asCLM (Pack.re Pack.state)

omit [Lab] in
theorem readA (a) : rA (eA a) = a := Pack.re_enc _ _

omit [Lab] in
theorem readV (v) : rV (eV v) = v := Pack.re_enc _ _

def air [UIdx] := doubleState phV
def airA [UIdx] (p : ESU) := (air p).vals.a

private theorem dv_tail : Ev (tailState actual =ᵐ[dv] air) :=
  (day_to_study.and CargoOn.physical).mono fun h =>
    dv_mem.mono fun _ hp => h.2 (h.1 _ hp).2

theorem air_price : toFn wire - eV ∘ air ≺₀g[coarse, L2 dv] 1 :=
  (day_agree wire_motif.ball.fits CargoOn.rep wire_agree).lcongr
    (dv_tail.mono fun e => EventuallyEq.rfl.sub (e.fun_comp eV))

private theorem air_phase :
    toFn (projectPhase wire) - (fun p => Pack.enc Pack.phase (air p).vals)
      ≺₀g[coarse, L2 dv] 1 := by
  have t := wire_motif.rough (ExtractionCost.phase.mono_budget (Budget.base_le _))
  apply (day_agree t.ball.fits CargoOn.phase wire_phase).lcongr
  refine dv_tail.mono fun e => EventuallyEq.rfl.sub (e.mono fun p hp => ?_)
  dsimp only
  rw [← hp]
  unfold tailValues tailState doubleState doublePhase
  simp only [Function.comp_apply, Reflection.doubled]
  split <;> rfl

private theorem connFn [UIdx] (p : ESU) (i : Ix.a) :
    toFn (projectConn wire) p i = toFn (projectPhase wire) p (.inl i) := by
  rfl'

omit [Lab] in
private theorem connEnc (x : Phase) (i : Ix.a) :
    Pack.enc Pack.phase x (.inl i) = eA x.a i := by
  change _ = Pack.enc _ _ _
  erw [Pack.enc_apply, Pack.enc_apply]
  rfl

theorem airA_price : toFn (projectConn wire) - eA ∘ airA ≺₀g[coarse, L2 dv] 1 := by
  apply air_phase.ldom
  intro p
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simp only [Pi.sub_apply, Function.comp_apply, airA, ← connEnc]
  rw [connFn]
  exact norm_le_pi_norm (toFn (projectPhase wire) p - Pack.enc Pack.phase (air p).vals) (.inl i)

/-! ## All-orders interior estimates -/

theorem bootP_small : Leak.bootP instant ≺[faint] freq := by
  unfold Leak.bootP
  price [mf]

theorem wire_band : Leak.Bw (Leak.bootL instant) pitch wire := by
  have h := xr_ok.bw.rough₁ (rough_injectPair.mono_budget (Budget.base_le _))
  have tie := (Null.tie_transfer.bw h h).bw
  refine (h.add tie).widen ⟨h.axes.l_lo, h.axes.l_hi,(Pf tick).bound, pc.1⟩
    .rfl (by ugrow [bootP_small, clocks])

omit [Lab] in
theorem z_cont : Continuous ESU.z := (S3.cm_z (k := 0)).continuous.comp continuous_snd

private def shutterFn (z : ℝ) : ℂ :=
  Real.smoothTransition (1000*z^2 - 1)

private def shutter (p : ESU) := shutterFn (ESU.z p)

private theorem sh_ok : Coeff faint 1 shutter := by
  have h : ContDiff ℝ ∞ shutterFn :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact Coeff.of_spatial (S3.cm_z.postcomp h)

omit [Lab] in
private theorem sh0 (p : ESU) (h : ESU.z p = 0) : ∀ᶠ q in 𝓝 p, shutter q = 0 := by
  have f : Continuous (fun q => 1000*(ESU.z q)^2 - 1) :=
    (continuous_const.mul (z_cont.pow _)).sub continuous_const
  filter_upwards [(isOpen_lt f continuous_const).mem_nhds
    (show 1000*(ESU.z p)^2 - 1 < 0 by rw [h]; norm_num)] with q hq
  rw [shutter, shutterFn, Real.smoothTransition.zero_of_nonpos hq.le, Complex.ofReal_zero]

omit [Lab] in
private theorem sh1 {p : ESU} (h : 0.1 < |ESU.z p|) : shutter p = 1 := by
  rw [shutter, shutterFn, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  price [h]

omit [Fintype I] in
def Lit (u : Hy (CField I)) : Prop :=
  ∀ k : ℕ, MotifOver k faint (pitch ^ k * m ^ (-50:ℝ)) u

theorem litV : Lit wire :=
  wire_band.motif_amp wire_bank.ball (by price [mc])

theorem litA : Lit (projectConn wire) := by
  have h : Rough faint 1 0 .T .T projectConn :=
    (ExtractionCost.conn.mono_budget (Budget.base_le _)).adjust .rfl (by norm_num)
  intro k
  simpa only [one_mul] using (litV k).rough h

omit [Fintype I] in
private def shade [UIdx] (x : CField I) : CField I := scalarOp shutter x

variable {u : Hy (CField I)}

private theorem Lit.bill (h : Lit u) (k : ℕ) :
    OBall faint (full (k+3)) (shade u) (m ^ (-60:ℝ) * pitch ^ k) := by
  have s := (h (k+3)).full_interior sh_ok (.of_forall sh0)
  simp only [Nat.cast_add, Nat.cast_ofNat, one_mul, pow_add] at s
  exact s.trans (by price [Timing.P_upper tick])

private theorem Lit.three (h : Lit u) : Ev (Fits (full 3) (shade u)) := by
  simpa only [Nat.cast_zero, zero_add] using (h.bill 0).fits

private theorem Lit.ident (h : Lit u) :
    Ev (∀ p : ESU, 0.1 < |ESU.z p| → toFn u p = toFn (shade u) p) := by
  filter_upwards [sh_ok.per, sh_ok.cm 0,(h 0).ball.fits, h.three] with i hp hs hf hg p hz
  have rep := CRep.to_fn hf
  have e := (rep.scalar hp (memLp_cylVol hs.continuous)).toFn_ae
  refine rep.toFn_local (isOpen_lt continuous_const z_cont.abs) hz ?_
    (continuous_toFn hg).continuousAt
  filter_upwards [e] with q hq gq
  simpa only [shade, sh1 gq, one_smul] using hq.symm

theorem Lit.cont (h : Lit u) :
    Ev (∀ p : ESU, 0.1 < |ESU.z p| → ContinuousAt (toFn u) p) := by
  filter_upwards [h.ident, h.three] with i e g p hp
  refine (continuous_toFn g).continuousAt.congr ?_
  filter_upwards [(isOpen_lt continuous_const z_cont.abs).mem_nhds hp] with q h
  exact (e q h).symm

def tiny [UIdx] := m ^ (m⁻¹)

theorem tiny_pos [UIdx] : 0 < tiny := Real.rpow_pos_of_pos m_pos _

theorem tiny_small : tiny ≺[coarse] 1 := by
  refine large.strict_poly_iff.mpr fun r hr => ?_
  unfold tiny
  price [large r hr]

structure Diffuser (x : Hy (CField I)) (f : Hy (ESU → Arr I)) : Prop where
  smooth : Ev (Cm ESU ∞ f)
  bill (w : List (Fin 4)) (p : Hy ESU) : ‖Ederivs w f p‖ ≲[faint] m ^ (-60:ℝ) * pitch ^ w.length
  diff {p : Hy ESU} : Ev (0.1 < |ESU.z p|) → ‖f p - toFn x p‖ ≺[coarse] 1

theorem Lit.shine (h : Lit u) : ∃ f, Diffuser u f := by
  obtain ⟨s, hs⟩ := ev_exists.mp
    (h.three.mono fun g => (g.tendsto_proj _ tiny_pos).exists)
  let v : Hy (CField I) := projOp ↑s (shade u)
  refine ⟨toFn v, .of_forall (cm_toFn_fin (.proj_finset ..)), fun w p => ?_, fun {p} hp => ?_⟩
  · have g : OBall faint (full (w.length + 3)) v (m ^ (-60:ℝ) * pitch ^ w.length) := by
      obtain ⟨r, hr, e⟩ := h.bill w.length
      exact ⟨r, hr.mono fun g => Ball.proj g _, e⟩
    have a := g.fits.mono fun g => norm_Ederivs_toFn_le w g p
    ugrow [a, g.norm]
  · have a : Ev (‖toFn v p - toFn u p‖ ≤ 16 * tiny) := by
      filter_upwards [hp, h.ident, hs] with i hp e g
      rw [e p hp, ← Pi.sub_apply, ← map_sub]
      exact (norm_toFn_le g.fits p).trans (mul_le_mul_of_nonneg_left g.wnorm_le (by norm_num))
    ugrow [a, tiny_small]

/-! ## Smooth fields on closed sides -/

open CEFE

theorem ph_smooth : Ev (Cm ESU ∞ phV) := by
  filter_upwards [spine_actual, StageOK.background] with i h g
  rw [h.1]
  exact graph_cm (h.2.smooth.sub g.smooth)

theorem ph_paid : Ev (Paid phV) :=
  paid (ph_smooth.mono fun h _ _ => h.cmAt) Primed.classical

def legMap : Ax →L[ℝ] Mat 4 4 :=
  Pack.asCLM (IsLinearMap.mk' _ PairingAPI.legPart_lin)

def sign (b : Bool) : ℝ := if b then 1 else -1

def sigV [UIdx] (b : Bool) : ESU → State :=
  if b then phV else Reflection.wall.pull (viaState .wall) phV

def sigA [UIdx] (b : Bool) (p : ESU) : Ax :=
  (sigV b p).vals.a

def neck [UIdx] (b : Bool) (p : ESU) : Ax :=
  sign b • sigA b p

theorem neck_true [UIdx] : neck true = sigA true := by
  funext
  exact one_smul ℝ _

theorem neck_false [UIdx] :
    neck false = Reflection.wall.pull (Reflection.turnOne Reflection.turnAlg) (sigA true) := by
  funext p
  change (-1:ℝ) • (-1:ℝ) • (_ : Ax) = _
  rw [smul_smul, neg_mul_neg, mul_one, one_smul]
  rfl

theorem leg_eq [UIdx] (b) : legGap b = legMap ∘ neck b := by
  have a (p) : (actual p).a = (pump p).a + sigA true p := rfl
  cases b
  · rw [neck_false]
    funext p
    let f := Reflection.turnOne Reflection.turnAlg p.2
    let q := Reflection.wall.map p
    change legMap (ESU.A₀ + f (actual q).a) - legMap (ESU.A₀ + f (pump q).a) =
      legMap (f (sigA true q))
    have g : IsLinearMap ℝ f :=
      (ReflectionAPI.turnOne_unit ReflectionAPI.turnAlg_unit).lin _
    rw [a, g.map_add, ← add_assoc, map_add, add_sub_cancel_left]
  · rw [neck_true]
    funext p
    change legMap (ESU.A₀ + (actual p).a) - legMap (ESU.A₀ + (pump p).a) =
      legMap (sigA true p)
    rw [a, ← add_assoc, map_add, add_sub_cancel_left]

def gear (q : S3) : State →L[ℝ] State :=
  Pack.asCLM (IsLinearMap.mk' _ ((ReflectionAPI.viaState_unit .wall).lin q))

theorem gear_cm : Cm S3 ∞ gear := by
  intro p
  obtain ⟨s, x,-, rfl⟩ := SPatch.cover p
  apply (s.cmAt_pt le_rfl).mpr
  apply ContDiff.contDiffAt
  refine contDiff_clm_apply_iff.mpr fun v => contDiff_iff_contDiffAt.mpr fun y => ?_
  have h : Cm S3 ∞ (fun p => gear p v) := (ReflectionAPI.viaState_unit .wall).smooth v
  exact (s.cmAt_pt le_rfl).mp h.cmAt

theorem gear_k : Coeff .base 1 (fun p => gear p.2) := Coeff.of_spatial gear_cm

private def turn : V 4 →L[ℝ] V 4 :=
  Pack.asCLM (Matrix.toLin' (Patch.flipMat .wall))

private theorem sig_reflect [UIdx] (s : Patch) :
    (fun y => sigV false (s.pt y)) =
      fun y => gear (s.pt y).2 (phV ((s.flip .wall).pt (turn y))) := by
  funext y
  have e : (s.flip .wall).pt (turn y) = Reflection.wall.map (s.pt y) := s.flip_pt _ _
  rw [e]
  rfl

theorem sig_smooth : Ev (∀ b, Cm ESU ∞ (sigV b)) := by
  filter_upwards [ph_smooth] with i h
  rintro (_|_)
  · intro p
    obtain ⟨s, x,-, rfl⟩ := Patch.cover p
    apply (s.cmAt_pt le_rfl).mpr
    rw [sig_reflect]
    exact (((s.sp.cmAt_pt le_rfl).mp gear_cm.cmAt).comp x
      (show ContDiffAt ℝ ∞ space x from by unfold space; fun_prop)).clm_apply
      ((((s.flip .wall).cmAt_pt le_rfl).mp h.cmAt).comp x turn.contDiff.contDiffAt)
  · exact h

def zeroth (i : Fin 4) (a : Ax) : Ax :=
  fun j => sum4 (fun k => ESU.gamma i j k • a k) - (ESU.A₀ i).br (a j)

omit [Lab] in
theorem zeroth_lin (i) : IsLinearMap ℝ (zeroth i) := by
  unfold zeroth sum4
  poly_fam

def driftMap (i : Fin 4) : Ax →L[ℝ] Ax := Pack.asCLM (IsLinearMap.mk' _ (zeroth_lin i))

theorem neck_smooth : Ev (∀ b, Cm ESU ∞ (neck b)) :=
  sig_smooth.mono fun h b => (h b).fst.fst.postcomp (contDiff_id.const_smul _)

private theorem conn_neck :
    Ev (∀ b p i, connGrad (neck b) p i = sign b • (sigV b p).grad i) := by
  filter_upwards [spine_actual, sig_smooth] with index h g
  have pos (p) : connGrad (sigA true) p = (phV p).grad := by
    unfold sigA sigV
    rw [h.1]
    rfl
  rintro (_|_) p i
  · rw [neck_false, GeoExterior.connGrad_reflect _
      (a := sigA true) ((g true).fst.fst.of_le (by decide)).cmAt]
    unfold Reflection.pull
    rw [pos]
    change _ = (-1:ℝ) • (-1:ℝ) • (_ : Ax)
    rw [smul_smul, neg_mul_neg, mul_one, one_smul]
  · rw [neck_true, pos]
    exact (one_smul ℝ _).symm

theorem dneck : Ev (∀ b p i,
    Ederiv i (neck b) p = sign b • (sigV b p).grad i + driftMap i (neck b p)) :=
  conn_neck.mono fun h b p i => by
    rw [← h]
    apply funext
    intro j
    exact (show ∀ x y z : TAlg, x = x - y + z + (y - z) from by intros; abel) _ _ _

theorem dgap : Ev (∀ b p i, dGap b p i = legMap (Ederiv i (neck b) p)) :=
  neck_smooth.mono fun h b p i => by
    rw [dGap, leg_eq]
    exact mderiv_clm ((h b).of_le (by decide)).cmAt legMap _

/-! ## Jets on cylinder patches -/

omit [Lab] in
theorem bsum {b : Budget} {α : Type} {A : Hy ℝ} {f : Hy (α → ℝ)} {t : Finset α}
    (h : ∀ i ∈ t, f i ≲[b] A) : (∑ i ∈ t, f i) ≲[b] A := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert a t ht ih =>
    simp only [Finset.sum_insert ht]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {s : Hy Patch} {y : Hy (V 4)}

theorem to_patch {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {k : ℕ} {A : Hy ℝ} {f : Hy (ESU → F)}
    (hf : Ev (Cm ESU ∞ f))
    (hy : Ev (‖y‖ ≤ 25/64))
    (h : ∀ w : List (Fin 4), w.length ≤ k → ‖Ederivs w f (s.pt y)‖ ≲[b] A) :
    JetAt b k A (fun x => f (s.pt x)) y := by
  have hk : (k : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
  have cm := hf.mono fun g => (g.of_le hk).cmAt (x := s.pt y)
  refine ⟨cm.mono fun g => (s.cmAt_pt hk).mp g,?_⟩
  obtain ⟨C, hC⟩ := Patch.jnorm_pt (E := F) k
  let t := (List.finite_length_le (Fin 4) k).toFinset
  let bill : Hy ℝ := ∑ w ∈ t, ‖Ederivs w f (s.pt y)‖
  have hb : bill ≲[b] A :=
    bsum (f := fun w => ‖Ederivs w f (s.pt y)‖) fun w hw =>
      h w (by simpa only [t, Finite.mem_toFinset, mem_ofPred_eq] using hw)
  refine (Budget.Bound.of_le (.of_forall (jnorm_nonneg ..)) (y := C * bill) ?_).trans
    (by ugrow [hb])
  filter_upwards [hy, cm] with i hy g
  exact (hC s y hy f g).1 bill fun w hw => Finset.single_le_sum
    (fun v _ => norm_nonneg (Ederivs v f (s.pt y)))
    (show w ∈ t by simpa only [t, Finite.mem_toFinset, mem_ofPred_eq])

theorem Diffuser.jet {f : Hy (ESU → Arr I)} (h : Diffuser u f)
    (hy : Ev (‖y‖ ≤ 25/64)) (k : ℕ) :
    JetAt faint k (m ^ (-60:ℝ) * pitch ^ k) (fun x => f (s.pt x)) y :=
  to_patch h.smooth hy fun w hw => (h.bill w _).trans <| by
    refine .mul .rfl (.of_le (pp.mono fun hp => pow_nonneg hp.le _) ?_)
    have : Ev (1 ≤ pitch) := by ugrow [pp, Pf tick]
    exact this.mono fun hp => pow_le_pow_right₀ hp hw

abbrev ord := D - 8

abbrev tab [UIdx] := pitch ^ (D + 101)

theorem tab_c : tab ≐[coarse] 1 := by
  constructor
  · simpa only [one_pow] using pc.1.pow (D+101)
  · simpa only [one_pow] using pc.2.pow (D+101)

private theorem sig_north_jet
    (hy : Ev (‖y‖ ≤ 25/64)) (ht : Ev ((s.pt y).1 ∈ day))
    (hn : Ev (0 ≤ ESU.z (s.pt y))) :
    JetAt .base ord tab (fun x => phV (s.pt x)) y := by
  refine to_patch ph_smooth hy fun w hw => ?_
  have z : mu (s.pt y).1 ≲ 1 := by price [Timing.mu_upper (s.pt y).1]
  refine (Budget.Bound.of_le (x := ‖Ederivs w phV (s.pt y)‖) (.of_forall (norm_nonneg _))
    (y := mu (s.pt y).1 * P (s.pt y).1 ^ (D + 101)) ?_).trans ?_
  · filter_upwards [ph_paid, ht, day_to_study, hn] with i h a g n
    exact h.jets _ ⟨(g _ a).1, n⟩ w hw
  · apply Budget.of_bound
    simpa only [one_mul] using z.mul ((day_cost ht).1.pow (D + 101))

omit [Lab] in
theorem flip_z (p : ESU) : ESU.z (Reflection.wall.map p) = -ESU.z p := by rfl

theorem sig_jet (b : Bool) (hy : Ev (‖y‖ ≤ 25/64))
    (ht : Ev ((s.pt y).1 ∈ day)) (hn : Ev (side b (s.pt y))) :
    JetAt .base ord tab (fun x => sigV b (s.pt x)) y := by
  cases b
  · have he : Ev ((s.flip .wall).pt (turn y) = Reflection.wall.map (s.pt y)) :=
      .of_forall (s.flip_pt ..)
    have a := sig_north_jet (s := s.flip .wall) (y := turn y)
      (hy.mono fun h => (Patch.norm_flipMat _ _).trans_le h)
      ((ht.and he).mono fun g => by rw [g.2]; exact g.1)
      ((hn.and he).mono fun g => by rw [g.2, flip_z]; exact neg_nonneg.mpr g.1)
    have c : JetAt .base ord 1 turn y :=
      (JetAt.id (by ugrow [hy])).map turn
    have d := (Patch.jet_of_coeff s gear_k hy ord).clm_apply
      (c.comp_left (g := fun x => phV ((s.flip .wall).pt x)) a (.const _)) (.const _)
    simp only [one_mul] at d
    exact d.congr (.of_forall (sig_reflect s).eventuallyEq)
  · exact sig_north_jet hy ht hn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP
