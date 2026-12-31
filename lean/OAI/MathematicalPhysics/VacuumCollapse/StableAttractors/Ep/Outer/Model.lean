module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthEngineRegForms
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialShape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Law
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Outer.3: exact operators

We will always use the fixed tuned law of Part IV. For a background
metric `g` (starting at the approximation `G`), the linear equations
decompose as a local wave plus a tail sourced by the FIR channels.
This is the working representation for Outer; in particular we can
vary the principal coefficients without changing that tail.
Both for the linearized reduced equation and the C equation.

Here: representative-level identities.

* `target_eq`: with enough regularity our model operator `op` is
  indeed the desired `law.linF` or `law.cF`. Both built from the
  full frozen input jet `inn g`. For either job all delayed terms
  enter via a single `signal`.
* `propagate`, `substance`, `ein_eq`: identities for passing from
  reduced to constraint and then vacuum.
* `Seat.exact_step`: decomposition even of the **nonlinear** reduced
  equation around g. This is for Picard iteration. Increment u in
  the metric gives increment `pert` (linear operator on u, using
  **changed** principal coefficients) plus a lower-order remainder.

Analysis (in powers, with slices, etc.) comes later.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false
open scoped Accelerate FastAdditive SpaceMemo

open ER Wave Set Filter Topology
open ER.Inp

/-! ## Field accelerations -/

abbrev Field (E : Type) := X 4 → E
abbrev Low (E : Type) := E × Four E
abbrev High (E : Type) := Fin 3 → Four E

-- Performance scopes: the three opened above plus this cache are used
-- throughout the main Outer files. Here cache common spaces of
-- coefficients, low jets, and operators like link and receive.

namespace SpaceCache
variable (ι σ τ : Type) [Fintype ι] [Fintype σ] [Fintype τ]
memo_space WP
memo_space (Coeff ι)
memo_space (Low (ι → ℝ))
memo_space (Low (ι → ℝ) × Low (σ → ℝ))
memo_space ((Low (ι → ℝ) × Low (σ → ℝ)) →L[ℝ] (τ → ℝ))
end SpaceCache

open scoped SpaceCache

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def low (u : Field E) (x : X 4) : Low E := (u x, grad4 u x)
def high (u : Field E) (x : X 4) : High E := fun i => hes4 u x i.succ
def tt (u : Field E) : Field E := pd 0 (pd 0 u)

def principal (a : Field WP) (u : Field E) (x : X 4) : E :=
  (a x).acc u x

variable [FiniteDimensional ℝ E]

variable (E) in
/-- Principal action. -/
def topL : WP →L[ℝ] High E →L[ℝ] E :=
  Cauchy.principal E

theorem principal_eq (a : Field WP) (u : Field E) :
    principal a u = fun x => topL E (a x) (high u x) := rfl
end

section
variable (ι : Type) [Fintype ι]

abbrev V (ι : Type) := ι → ℝ

def loL : Low (V ι) →L[ℝ] (Option (Fin 4) → V ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ER.lo v.1 v.2
      map_add' := by intro x y; funext i; cases i <;> rfl
      map_smul' := by intro r x; funext i; cases i <;> rfl }

/-- Lower action. -/
def lowerL : Coeff ι →L[ℝ] Low (V ι) →L[ℝ] V ι :=
  (Cauchy.lower ℝ ι).bilinearComp (.snd ..) (loL ι)

variable {ι}

def accelField (A : LinearEq ι) (u : Field (V ι)) (x : X 4) : V ι :=
  (A x).acc u x

theorem accel_eq (A : LinearEq ι) (u : Field (V ι)) :
    accelField A u = principal (fun x => (A x).p) u +
      fun x => lowerL ι (A x) (low u x) := by
  funext x
  have eq : jet u (pd 0 u) x = loL ι (low u x) := by
    funext k; cases k with
    | none => rfl
    | some i => exact jet_pd u x i
  exact congrArg (fun v => (A x).p.acc u x + (A x).lower v) eq

def wave (A : LinearEq ι) (u : Field (V ι)) := tt u - accelField A u
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : X 4}

theorem tt_smul (r : ℝ) (u : Field E) :
    tt (r • u) = r • tt u := pds_const_real_smul [0, 0] r u

theorem tt_sub {u v : Field E} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    tt (u-v) x = tt u x - tt v x := pds_sub [0, 0] hu hv

theorem low_sub {u v : Field E} (hu : CAt 1 u x) (hv : CAt 1 v x) :
    low (u-v) x = low u x - low v x :=
  Prod.ext rfl (funext fun i => pds_sub [i] hu hv)

theorem low_add {u v : Field E} (hu : CAt 1 u x) (hv : CAt 1 v x) :
    low (u+v) x = low u x + low v x :=
  Prod.ext rfl (grad4_add hu hv)

theorem low_smul (r : ℝ) (u : Field E) :
    low (r • u) = r • low u :=
  funext fun x => Prod.ext rfl (congrFun (grad4_smul r) x)

theorem low_congr {u v : Field E} (he : u =ᶠ[𝓝 x] v) :
    low u x = low v x :=
  Prod.ext he.self_of_nhds (funext fun i => pd_congr i he)

theorem low_reg {u : Field E} {k : ℕ∞} (hu : CAt (k+1) u x) :
    CAt k (low u) x :=
  (hu.lower le_self_add).prodMk (grad4_cAt hu)

end

section
variable {ι : Type} [Fintype ι] (A : LinearEq ι) {u v : Field (V ι)} {x : X 4}

theorem wave_smul (r : ℝ) (u : Field (V ι)) :
    wave A (r • u) = r • wave A u := by
  have high_smul : high (r • u) = r • high u := by
    funext x
    unfold high
    rw [hes4_smul]
    rfl
  simp only [wave, tt_smul, accel_eq, principal_eq, high_smul, low_smul, Pi.smul_apply, map_smul]
  rw [smul_sub, smul_add]
  rfl

theorem wave_zero : wave A 0 = 0 := by
  simpa only [zero_smul] using wave_smul A 0 0

theorem wave_sub (hu : CAt 2 u x) (hv : CAt 2 v x) :
    wave A (u-v) x = wave A u x - wave A v x := by
  simp only [wave, Pi.sub_apply, tt_sub hu hv, accelField]
  rw [(A x).acc_sub hu hv, sub_sub_sub_comm]

theorem wave_congr (hu : u =ᶠ[𝓝 x] v) : wave A u x = wave A v x :=
  congrArg₂ (· - ·) (pds_congr [0, 0] hu) ((A x).acc_congr hu)

theorem wave_reg {k : ℕ∞} (hA : CAt k A x) (hu : CAt (k+2) u x) :
    CAt k (wave A u) x :=
  (hu.pds [0, 0] le_rfl).sub (hA.acc hu)

variable (ι) in
/-- Principal-only coefficients. -/
def inject : WP →L[ℝ] Coeff ι := .inl ..

def augment (H : Field WP) : LinearEq ι :=
  A + fun x => inject ι (H x)

theorem wave_augment (H : Field WP) (u : Field (V ι)) :
    wave (augment A H) u = wave A u - principal H u := by
  funext x
  simp only [wave, Pi.sub_apply, accelField, augment, Pi.add_apply]
  rw [Coeff.add_acc, ← sub_add_eq_sub_sub]
  have eq : (inject ι (H x)).acc u x = principal H u x := by
    have z : (inject ι (H x)).lower (jet u (pd 0 u) x) = 0 := by
      funext i
      simp [Coeff.lower, Coeff.low, inject]
    rw [Coeff.acc, Coeff.vel, z, add_zero]
    rfl
  rw [eq]
end

/-! ## The two jobs -/

/-- Reduced (`red`) or constraint (`c`). -/
inductive Job | red | c

abbrev Job.shape : Job → Fourth.Shape | .red => .red | .c => .c
abbrev Job.I (e : Job) := e.shape.Idx
abbrev Job.Val (e : Job) := V e.I
abbrev Job.Field (e : Job) := Outer.Field e.Val

local notation "U" => (Ten ℝ)
local notation "A₀" => (Aux ℝ)
local notation "J" => (Inp ℝ)

def coef : (e : Job) → J → Coeff e.I
  | .red => Inp.eCoeff
  | .c => Inp.cCoeff

theorem coef_p (e) (j : J) : (coef e j).p = wp j.g := by cases e <;> rfl

theorem coef_vreg : ∀ e, VReg (coef e)
  | .red => vreg_eCoeff
  | .c => vreg_cCoeff

abbrev Hes (E : Type) := Four (Four E)

/-- Assemble the jet linearly. -/
def packIn : (Low U × Hes U × Data ℝ) →L[ℝ] J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Inp.mk p.1.1 p.1.2 p.2.1 p.2.2
      map_add' := by intro p q; funext i; cases i <;> rfl
      map_smul' := by intro r p; funext i; cases i <;> rfl }

def packData : (Low A₀ × U) →L[ℝ] Data ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Data.mk p.1.1 p.1.2 0 p.2
      map_add' := by
        intro p q; funext i; cases i
        case lam => exact (zero_add _).symm
        all_goals rfl
      map_smul' := by
        intro r p; funext i; cases i
        case lam => exact (mul_zero r).symm
        all_goals rfl }

/-- Local low inputs for variation of C. -/
def linkL : (Low U × Low A₀) →L[ℝ] J :=
  packIn.comp (.prod (.fst ..) (.prod 0 (packData.comp (.prod (.snd ..) 0))))

/-- Signal: aux readings, IC readings, including gradients. -/
abbrev Signal := Low A₀ × Low U

def redData : Signal →L[ℝ] Data ℝ :=
  packData.comp (.prod (.fst ..) (-((ContinuousLinearMap.fst ..).comp (.snd ..))))

def redIn : Signal →L[ℝ] J :=
  packIn.comp (.prod 0 (.prod 0 redData))

/-- Send input field to an ia reading in the red equation only. -/
def send : (e : Job) → e.Val →L[ℝ] U
  | .red => .id ..
  | .c => 0

/-- Project to input of ic: variation of C for red, the field itself for C. -/
def link : (e : Job) → J → (Low e.Val × Low A₀) →L[ℝ] X 4
  | .red, j => (fderiv ℝ localC j).comp linkL
  | .c, _ => (ContinuousLinearMap.fst ..).comp (.fst ..)

/-- Receive full signal. -/
def receive : (e : Job) → J → Signal →L[ℝ] e.Val
  | .red, j => (fderiv ℝ localF j).comp redIn
  | .c, j => -(divForm j).comp (.snd ..)

theorem link_vreg : ∀ e, VReg (link e)
  | .red => .of_eval fun p => vreg_localC.fderiv.eval (linkL p)
  | .c => VReg.const _

theorem receive_vreg : ∀ e, VReg (receive e)
  | .red => .of_eval fun p => vreg_localF.fderiv.eval (redIn p)
  | .c => .of_eval fun p => (vreg_divForm.eval p.2).clm (-(ContinuousLinearMap.id ..))

variable [Epoch] [Cur]

/-- Full input jet on metric `g`. -/
def inn (g : TenF) : Field J := (law.freeze g).input g

def coefAt (e : Job) (g : TenF) : LinearEq e.I := coef e ∘ inn g

def auxRead (e : Job) (u : e.Field) : Field (Low A₀) :=
  low (law.ia (fun x => send e (u x)))

def linked (e : Job) (g : TenF) (u : e.Field) (x : X 4) : X 4 :=
  link e (inn g x) (low u x, auxRead e u x)

def signal (e : Job) (g : TenF) (u : e.Field) (x : X 4) : Signal :=
  (auxRead e u x, low (law.ic (linked e g u)) x)

/-- FIR tail. -/
def tail (e : Job) (g : TenF) (u : e.Field) (x : X 4) : e.Val :=
  receive e (inn g x) (signal e g u x)

/-- Full linear operator; with optional principal perturbation. -/
def pert (e : Job) (g : TenF) (H : Field WP) (u : e.Field) : e.Field :=
  wave (augment (coefAt e g) H) u + tail e g u

/-- The unperturbed operator. -/
def op (e : Job) (g : TenF) (u : e.Field) : e.Field :=
  wave (coefAt e g) u + tail e g u

def target : (e : Job) → TenF → e.Field → e.Field
  | .red => law.linF
  | .c => law.cF

theorem pert_eq (e g H u) : pert e g H u = op e g u - principal H u := by
  rw [pert, op, wave_augment, sub_add_eq_add_sub]

theorem pert_zero (e g u) : pert e g 0 u = op e g u := by
  funext x
  rw [pert_eq, Pi.sub_apply, principal, Pi.zero_apply, WP.zero_acc, sub_zero]

theorem op_change (e g G u) :
    op e g u - op e G u =
      -accelField (coefAt e g - coefAt e G) u + (tail e g u - tail e G u) := by
  rw [op, op, add_sub_add_comm, wave, wave, sub_sub_sub_cancel_left]
  funext x
  simp only [accelField, Pi.add_apply, Pi.sub_apply, Coeff.sub_acc, Pi.neg_apply, neg_sub]

theorem pert_change {e : Job} (G : TenF) (a' a : Field WP) (u : e.Field) :
    pert e G a' u = pert e G a u - principal (a'-a) u := by
  funext x
  simp only [pert_eq, principal, Pi.sub_apply, WP.sub_acc]
  abel

/-- Moving to a different background while absorbing the principal difference
into the perturbation. The operator change thus has lower order on u. -/
theorem move_pert {e : Job} (g G : TenF) (a : Field WP) (u : e.Field) :
    let D := coefAt e g - coefAt e G
    pert e G (a + fun x => (D x).p) u =
      (pert e g a u + fun x => lowerL e.I (D x) (low u x)) -
        (tail e g u - tail e G u) := by
  dsimp only
  rw [pert_change G _ a, add_sub_cancel_left, pert_eq, pert_eq,
    sub_eq_iff_eq_add.mp (op_change e g G u), accel_eq]
  abel

/-- Conditions on channels, part of the pointwise setup. -/
class Laws extends TunedAt where
  ia_fir : ExactFIR Δ readPatch law.ia
  ic_fir : ExactFIR Δ readPatch law.ic
  subset : repeatSet Δ readWindow ⊆ readPatch

variable {x : X 4} {g : TenF}

def Temp (g : TenF) (x : X 4) := Temporal (unpack (g x))

theorem Temp.good (ht : Temp g x) : (inn g x).Good :=
  good_of_temporal ht

/-! ## Decomposition of the two equations -/

theorem inn_eq (g : TenF) :
    inn g = fun x => packIn (low g x, hes4 g x, (law.freeze g).data x) := rfl

theorem linked_red (u : TenF) (ht : Temp g x) :
    linked .red g u x = law.linC g u x := by
  refine (fderiv_localC ht.good.1 _).trans ?_
  -- Constraint, hence also its derivative, uses only the g,p,a slots.
  unfold Law.linC Frozen.varC Inp.linC Inp.C
  rfl

variable [h : Laws]

theorem data_red (u : TenF) (hp : ∀ x ∈ readPatch, Temp g x) :
    redData (signal .red g u x) = (law.varFreeze g u).data x := by
  have hc : law.ic (linked .red g u) x = law.ic (law.linC g u) x :=
    (h.ic_fir.germ_congr (x := x) (fun y hy => linked_red u (hp y hy.1))).self_of_nhds
  funext s
  cases s with
  | a _ => rfl
  | da _ _ => rfl
  | lam =>
    change 0 = 2 * (law.freeze g).lam x * law.ilog u x
    simp [h.freeze_lam]
  | f i =>
    change (-law.ic (linked .red g u) x) i = (law.cap u x - law.ic (law.linC g u) x) i
    rw [hc, h.cap_zero]
    simp

theorem input_red (u : TenF) (hp : ∀ x ∈ readPatch, Temp g x) :
    (0 : Frozen).input u x + redIn (signal .red g u x) =
      (law.varFreeze g u).input u x := by
  change packIn (low u x, hes4 u x, (0 : Frozen).data x) +
    packIn (0, 0, redData _) = _
  rw [data_red u hp, Frozen.data_zero, Pi.zero_apply, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- Target operator is as advertised. -/
theorem target_eq {e} {u : e.Field} (ht : Temp g x)
    (hp : ∀ x ∈ readPatch, Temp g x) (hu : CAt 2 u x) :
    target e g u x = op e g u x := by
  cases e with
  | red =>
    let L := fderiv ℝ localF (inn g x)
    have eq (s : Frozen) : L (s.input u x) = (law.freeze g).varF g s u x :=
      (inn g x).fderiv_localF ht.good _
    change (law.freeze g).varF g (law.varFreeze g u) u x = _
    rw [← eq, ← input_red u hp, map_add, eq]
    have eqw : (law.freeze g).varF g 0 u x = wave (coefAt .red g) u x :=
      (law.freeze g).linF_eq_acc ht hu
    rw [eqw]
    rfl
  | c =>
    have eq : tail .c g u x = -((2 * normalizer (g x)) •
        (law.freeze g).div g (law.ic u) x) := by
      change -(inn g x).divForm (low (law.ic u) x) = _
      rw [divForm_apply]
      rfl
    rw [op, Pi.add_apply, eq, ← sub_eq_add_neg]
    change law.cF g u x = _
    rw [Law.cF, (law.freeze g).cF_eq_acc ht hu]
    rfl

theorem target_germ {e} {u : e.Field} (ht : Temp g x)
    (hp : ∀ x ∈ readPatch, Temp g x) (hg : ContinuousAt g x) (hu : CAt 2 u x) :
    target e g u =ᶠ[𝓝 x] op e g u := by
  filter_upwards [hg.eventually (temporal_eventually ht), hu.eventually (by decide)] with y hy hu
  exact target_eq hy hp hu

/-! ## Regularity -/

variable {k : ℕ∞}

theorem inn_reg (hx : x ∈ Cyl.tube 1) (hg : CAt (k+2) g x) :
    CAt k (inn g) x :=
  Frozen.input_cAt hg ((h.data_reg g x hx).lower le_top)

structure Spot (k : ℕ∞) (g : TenF) (x : X 4) : Prop where
  temp : Temp g x
  reg : CAt k (inn g) x

omit h in
theorem Spot.comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : J → E} (hs : Spot k g x) (hf : VReg f) :
    CAt k (f ∘ inn g) x :=
  ((hf.cAt hs.temp.good).lower le_top).comp x hs.reg

omit h in
theorem Spot.coef (hs : Spot k g x) (e) : CAt k (coefAt e g) x :=
  hs.comp (coef_vreg e)

theorem auxRead_reg (e u) : CAt k (auxRead e u) x :=
  low_reg (CAt.lower (h.ia_fir.cd _).contDiffAt le_top)

theorem Spot.linked (hs : Spot k g x) {e : Job} {u : e.Field} (hu : CAt (k+1) u x) :
    CAt k (linked e g u) x :=
  (hs.comp (link_vreg e)).clm_apply ((low_reg hu).prodMk (auxRead_reg _ _))

theorem signal_reg (e g u) : CAt k (signal e g u) x :=
  (auxRead_reg _ _).prodMk (low_reg (CAt.lower (h.ic_fir.cd _).contDiffAt le_top))

theorem Spot.tail (hs : Spot k g x) (e u) : CAt k (tail e g u) x :=
  (hs.comp (receive_vreg e)).clm_apply (signal_reg e g u)

theorem Spot.op (hs : Spot k g x) {e : Job} {u : e.Field} (hu : CAt (k+2) u x) :
    CAt k (op e g u) x :=
  (wave_reg _ (hs.coef e) hu).add (hs.tail e u)

theorem Spot.pert (hs : Spot k g x) {e : Job} {u : e.Field} {H : Field WP}
    (hH : CAt k H x) (hu : CAt (k+2) u x) :
    CAt k (pert e g H u) x := by
  rw [pert_eq]
  exact (hs.op hu).sub (hH.wpAcc hu)

/-! ## Linearity and sampling -/

theorem auxRead_smul (r : ℝ) (e u) :
    auxRead e (r • u) = r • auxRead e u := by
  have eq : (fun y => send e ((r • u) y)) = r • (fun y => send e (u y)) :=
    funext fun y => map_smul (send e) r (u y)
  rw [auxRead, eq, h.ia_fir.smul, low_smul]
  rfl

theorem linked_smul (r : ℝ) (e g u) :
    linked e g (r • u) = r • linked e g u := by
  funext y
  rw [linked, low_smul, auxRead_smul]
  exact map_smul (link e (inn g y)) r (low u y, auxRead e u y)

theorem signal_smul (r : ℝ) (e g u) :
    signal e g (r • u) = r • signal e g u := by
  funext y
  rw [signal, auxRead_smul, linked_smul, h.ic_fir.smul, low_smul]
  rfl

theorem tail_smul (r : ℝ) (e g u) :
    tail e g (r • u) = r • tail e g u := by
  funext y
  rw [tail, signal_smul, Pi.smul_apply, map_smul]
  rfl

theorem tail_zero (e g) : tail e g 0 = 0 := by
  simpa only [zero_smul] using tail_smul 0 e g 0

theorem pert_smul (r : ℝ) (e g H u) :
    pert e g H (r • u) = r • pert e g H u := by
  rw [pert, tail_smul, wave_smul, ← smul_add]
  rfl

theorem op_zero (e g) : op e g 0 = 0 := by
  rw [op, tail_zero, wave_zero, add_zero]

omit [Epoch] [Cur] h in
theorem low_cd_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Field E}
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
    low (u-v) = low u - low v :=
  funext fun _ => low_sub (CAt.lower hu.contDiffAt le_top) (CAt.lower hv.contDiffAt le_top)

variable {e : Job} {u v : e.Field}

theorem auxRead_sub (hu : ContinuousOn u readPatch) (hv : ContinuousOn v readPatch) :
    auxRead e (u-v) = auxRead e u - auxRead e v := by
  have eq : (fun y => send e ((u-v) y)) = send e ∘ u - send e ∘ v :=
    funext fun y => map_sub (send e) (u y) (v y)
  rw [auxRead, eq, h.ia_fir.sub ((send e).continuous.comp_continuousOn hu)
    ((send e).continuous.comp_continuousOn hv)]
  exact low_cd_sub (h.ia_fir.cd _) (h.ia_fir.cd _)

section
variable (hs : ∀ x ∈ readPatch, Spot 0 g x)
  (hu : COn 1 u readPatch) (hv : COn 1 v readPatch)
include hs hu hv

theorem signal_sub :
    signal e g (u-v) = signal e g u - signal e g v := by
  have aq := auxRead_sub hu.continuousOn hv.continuousOn
  have sub : EqOn (linked e g (u-v)) (linked e g u - linked e g v) readPatch := by
    intro y hy
    rw [linked, aq, low_sub (hu y hy) (hv y hy)]
    exact map_sub (link e (inn g y)) (low u y, auxRead e u y) (low v y, auxRead e v y)
  have con {w} (hw : COn 1 w readPatch) : ContinuousOn (linked e g w) readPatch :=
    fun y hy => ((hs y hy).linked (hw y hy)).continuousAt.continuousWithinAt
  funext y
  rw [signal, aq, h.ic_fir.congr sub, h.ic_fir.sub (con hu) (con hv),
    low_cd_sub (h.ic_fir.cd _) (h.ic_fir.cd _)]
  rfl

theorem tail_sub : tail e g (u-v) = tail e g u - tail e g v := by
  funext y
  rw [tail, signal_sub hs hu hv, Pi.sub_apply, map_sub]
  rfl

theorem pert_sub (H) (hu' : CAt 2 u x) (hv' : CAt 2 v x) :
    pert e g H (u-v) x = pert e g H u x - pert e g H v x := by
  unfold pert
  rw [tail_sub hs hu hv, Pi.add_apply, wave_sub _ hu' hv', Pi.sub_apply, sub_add_sub_comm]
  rfl

end

/-- Delay with finite memory for the value of the FIR tail. -/
def Memory (d : ℝ) : Prop :=
  ∀ {e} {x : X 4} {u v : e.Field},
    (∀ y ∈ readPatch, x 0 - 2*Δ ≤ y 0 → y 0 + d ≤ x 0 → low u y = low v y) →
    ∀ g, tail e g u x = tail e g v x

theorem has_memory : ∃ d > 0, Memory d := by
  obtain ⟨d, hd, q⟩ := h.seamed
  have hΔ := q.aux.pos
  refine ⟨d, hd, ?_⟩
  intro e x u v he g
  have aux {y : X 4} (hl : x 0 - Δ ≤ y 0) (hr : y 0 ≤ x 0) :
      auxRead e u y = auxRead e v y := by
    refine low_congr (q.aux.germ_congr ?_)
    rintro z ⟨hz, L, R⟩
    exact congrArg (fun w : Low e.Val => send e w.1) (he z (h.subset hz)
      (by linarith only [L, hl]) (R.trans hr))
  refine congrArg (receive e (inn g x)) (Prod.ext (aux (by linarith only [hΔ]) le_rfl)
    (low_congr (q.constraint.germ_congr ?_)))
  rintro y ⟨hy, L, R⟩
  unfold linked
  rw [he y (h.subset hy) (by linarith only [hΔ, L]) R, aux L (by linarith only [R, hd])]

theorem tail_congr (g) (he : ∀ y ∈ readPatch, y 0 ∈ Icc (x 0 - 2*Δ) (x 0) →
      low u y = low v y) :
    tail e g u x = tail e g v x := by
  obtain ⟨d, hd, q⟩ := has_memory
  exact q (fun y hy L R => he y hy ⟨L, by linarith only [hd, R]⟩) _

theorem op_congr (g) (hu : u =ᶠ[𝓝 x] v)
    (hp : ∀ y ∈ readPatch, y 0 ∈ Icc (x 0 - 2*Δ) (x 0) → low u y = low v y) :
    op e g u x = op e g v x :=
  congrArg₂ (· + ·) (wave_congr _ hu) (tail_congr g hp)

/-! ## Exact propagation identity -/

section
omit h

def slopeOf (g : TenF) (t : ℝ) : ℝ :=
  -1 + scaleZ (scaleCoeff g - scaleCoeff gStar) t

def primitive (g : TenF) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, slopeOf g u

def potential (g : TenF) (x : X 4) : ℝ := primitive g (x 0)

theorem slope_cd (g : TenF) : ContDiff ℝ (↑(⊤ : ℕ∞)) (slopeOf g) :=
  contDiff_const.add (scaleZ_smooth _)

theorem primitive_has (g : TenF) (t : ℝ) :
    HasDerivAt (primitive g) (slopeOf g t) t :=
  let hc := (slope_cd g).continuous
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt

theorem primitive_deriv (g : TenF) : deriv (primitive g) = slopeOf g :=
  funext fun t => (primitive_has g t).deriv

theorem primitive_cd (g : TenF) : ContDiff ℝ (↑(⊤ : ℕ∞)) (primitive g) := by
  rw [contDiff_infty_iff_deriv, primitive_deriv]
  exact ⟨fun t => (primitive_has g t).differentiableAt, slope_cd _⟩

theorem potential_cd (g : TenF) : ContDiff ℝ (↑(⊤ : ℕ∞)) (potential g) :=
  (primitive_cd _).comp (contDiff_apply ℝ ℝ 0)

theorem substance (ht : Temp g x) :
    law.stress g x = (inn g x).unaccelForm (law.F g x) :=
  ((law.freeze g).unaccelForm_F ht).symm

end

theorem potential_grad (g : TenF) :
    Raw.z ∘ (law.freeze g).a = grad4 (potential g) := by
  funext y
  rw [Function.comp_apply, h.freeze_z]
  let L : X 4 →L[ℝ] ℝ := .proj 0
  funext i
  refine Eq.trans ?_ (pd_of i ((primitive_has g _).comp_hasFDerivAt y L.hasFDerivAt)).symm
  change X.cons (slopeOf g (y 0)) 0 i =
    slopeOf g (y 0) * (Pi.single i 1 : Fin (3+1) → ℝ) 0
  cases i using Fin.cases <;> simp [X.cons]

theorem pre_lam (g : TenF) : (law.pre g).lam = 0 := h.freeze_lam g

theorem pre_f (g : TenF) : (law.pre g).f = 0 := by
  change law.base.f + law.cap g = 0
  simp [h.base_f, h.cap_zero]

theorem ein_eq (hx : x ∈ Cyl.tube 1) (ht : Temp g x) (hg : CAt 2 g x) :
    (law.freeze g).ein g x = law.stress g x -
      ((inn g x).bForm (low (law.C g) x) + law.ic (law.C g) x) := by
  rw [Law.stress_eq hg ht.good.1 ((h.a_reg _ x hx).lower le_top), pre_lam,
    pre_f, Pi.zero_apply, Pi.zero_apply, zero_smul, add_zero, sub_zero, bForm_apply]
  exact (add_sub_cancel_right _ (law.B g (law.C g) x)).symm

theorem propagate (hx : x ∈ Cyl.tube 1) (ht : Temp g x) (hg : CAt 3 g x) :
    law.cF g (law.C g) x = -(inn g x).divForm (low (law.stress g) x) := by
  rw [Law.bianchi (Λ := 0) hg ((h.a_reg g x hx).lower le_top)
    (CAt.lower (potential_cd g).contDiffAt le_top)
    (Eventually.of_forall fun y => congrFun (potential_grad g) y)
    (by simp [pre_lam]) ht.good.1 (CAt.lower (h.ic_fir.cd _).contDiffAt le_top)]
  have hz : Raw.z ((law.freeze g).a x) = grad4 (potential g) x :=
    congrFun (potential_grad g) x
  rw [← Frozen.div_eq hz, pre_f, add_zero, neg_mul, neg_smul, divForm_apply]
  rfl

/-! ## Nonlinear step source

Evaluate jets for increments around `g`, without incrementing
the Hessian of the metric. This does not affect C or the settings
response. The difference between nonlinear evaluation and the
linearized one, both with Hessian unchanged, is the quadratic source.
Restoring the Hessian terms gives the exact decomposition: perturbed
linear operator plus quadratic source plus residual at `g`.
-/

/-- Preliminary jet increment (before feedback on C). -/
def probe (u : TenF) (x : X 4) : J :=
  linkL (low u x, auxRead .red u x)

def injectIC : U →L[ℝ] J :=
  packIn.comp (.prod 0 (.prod 0 (packData.comp (.prod 0 (-.id ..)))))

def changeC (g u : TenF) (x : X 4) : X 4 :=
  localC (inn g x + probe u x) - localC (inn g x)

/-- Now including feedback on C. -/
def changeJet (g u : TenF) (x : X 4) : J :=
  probe u x + injectIC (law.ic (changeC g u) x)

/-- Linearized version. -/
def linearJet (g u : TenF) (x : X 4) : J :=
  probe u x + injectIC (law.ic (linked .red g u) x)

/-- Principal increment. -/
def bump (g u : TenF) (x : X 4) : WP :=
  wp ((g+u) x) - wp (g x)

/-- Quadratic source (on the LHS). -/
def remainderF (g u : TenF) (x : X 4) : U :=
  localF (inn g x + changeJet g u x) - localF (inn g x) -
    fderiv ℝ localF (inn g x) (linearJet g u x)

section
omit h
theorem linked_as (g u : TenF) :
    linked .red g u = fun x => fderiv ℝ localC (inn g x) (probe u x) := rfl

theorem probe_g (u : TenF) : (probe u x).g = u x := rfl

theorem changeJet_g (g u : TenF) : (changeJet g u x).g = u x :=
  add_zero (u x)
end

/-- Location for nonlinear evaluation. -/
structure Seat (D : Set (X 4)) (g u : TenF) : Prop where
  tube : D ⊆ Cyl.tube 1
  patch : readPatch ⊆ D
  reg : COn 2 g D
  inc : COn 2 u D
  temp : ∀ x ∈ D, Temp g x
  temp_add : ∀ x ∈ D, Temp (g+u) x

section
omit [Epoch] [Cur] h

def hessJet (u : TenF) (x : X 4) : J := Inp.mk 0 0 (hes4 u x) 0

private theorem rhs_hess (p : WP) {u : TenF} (hu : CAt 2 u x) :
    p.rhs (hessJet u x).slot = p.acc u x := by
  change p.rhs (slotOf (u x) (grad4 u x) (hes4 u x)) = _
  rw [slotOf_field hu, p.rhs_slots]
  rfl

private theorem shift_hess {j : J} (ht : Temporal (unpack j.g)) {u : TenF}
    (hu : CAt 2 u x) :
    localF (j + hessJet u x) =
      localF j + (tt u x - (wp j.g).acc u x) := by
  let k := j + hessJet u x
  have eg : k.g = j.g := add_zero _
  have ed : k.data = j.data := add_zero _
  have el : Slot.lower k.slot = Slot.lower j.slot := by
    funext i; cases i <;> exact add_zero _
  have et : Temporal (unpack k.g) := eg.symm ▸ ht
  change k.F k.u k.r = j.F j.u j.r + _
  rw [F_eq_rhs et, F_eq_rhs ht, QSym.rhs, QSym.rhs, ed, el,
    show k.slot = _ from slot_linear.map_add .., WP.rhs_add, rhs_hess _ hu]
  rw [add_right_comm, show k.q 0 0 = j.q 0 0 + tt u x from rfl, add_sub_add_comm]
  rfl

private theorem diff_hess {j : J} (ht : Temporal (unpack j.g)) {u : TenF}
    (hu : CAt 2 u x) :
    fderiv ℝ localF j (hessJet u x) = tt u x - (wp j.g).acc u x := by
  have el : Slot.lower (hessJet u x).slot = 0 := by
    funext i; cases i <;> rfl
  rw [fderiv_localF (good_of_temporal ht), linF_eq_rhs ht rfl,
    Coeff.rhs, el, Coeff.lower_zero, add_zero, rhs_hess _ hu]
  rfl

private theorem localC_congr {j k : J} (hg : j.g = k.g) (hp : j.p = k.p) (ha : j.a = k.a) :
    localC j = localC k := by
  unfold localC Inp.C Inp.u
  rw [hg, hp, ha]

end

namespace Seat

variable {D : Set (X 4)} {w : TenF} (s : Seat D g w)
include s

private theorem add_a :
    (law.freeze (g+w)).a = (law.freeze g).a + law.ia w := by
  have eq := h.ia_fir.add (s.reg.continuousOn.mono s.patch) (s.inc.continuousOn.mono s.patch)
  change law.base.a + law.ia (g+w) = (law.base.a + law.ia g) + law.ia w
  rw [eq, add_assoc]

omit [Cur] h in
private theorem add_low (hx : x ∈ D) :
    low (g+w) x = low g x + low w x :=
  low_add ((s.reg x hx).lower (by decide)) ((s.inc x hx).lower (by decide))

theorem changeC_eq :
    EqOn (changeC g w) (law.C (g+w) - law.C g) D := by
  intro y hy
  have eq : localC (inn g y + probe w y) = localC (inn (g+w) y) :=
    localC_congr rfl (congrArg Prod.snd (s.add_low hy).symm) (congrFun s.add_a.symm y)
  rw [changeC, eq]
  rfl

private theorem add_ic :
    law.ic (changeC g w) = law.ic (law.C (g+w)) - law.ic (law.C g) := by
  have con (f) (hf : COn 2 f D) (ht : ∀ y ∈ D, Temp f y) : ContinuousOn (law.C f) readPatch := by
    intro y hy
    have hy := s.patch hy
    have spot : Spot 0 f y := ⟨ht y hy, inn_reg (s.tube hy) (hf y hy)⟩
    exact (spot.comp vreg_localC).continuousAt.continuousWithinAt
  have add (y) (hy : y ∈ D) := (s.reg y hy).add (s.inc y hy)
  rw [h.ic_fir.congr (s.changeC_eq.mono s.patch)]
  exact h.ic_fir.sub (con (g+w) add s.temp_add) (con _ s.reg s.temp)

private theorem add_data (hx : x ∈ D) :
    (law.freeze (g+w)).data x =
      (law.freeze g).data x + packData (auxRead .red w x, -law.ic (changeC g w) x) := by
  have ea : low (law.freeze (g+w)).a x = low (law.freeze g).a x + auxRead .red w x := by
    rw [s.add_a]
    exact low_add ((h.a_reg g x (s.tube hx)).lower le_top)
      (CAt.lower (h.ia_fir.cd w).contDiffAt le_top)
  have ef : (law.freeze (g+w)).f = (law.freeze g).f + -law.ic (changeC g w) := by
    rw [s.add_ic, h.freeze_f, h.freeze_f, neg_sub, ← add_sub_assoc,
      neg_add_cancel, zero_sub]
  funext i
  cases i with
  | a i => exact congrArg (fun z : Low A₀ => z.1 i) ea
  | da k i => exact congrArg (fun z : Low A₀ => z.2 k i) ea
  | f i => exact congrFun (congrFun ef x) i
  | lam =>
    change (law.freeze (g+w)).lam x = (law.freeze g).lam x + 0
    rw [add_zero, h.freeze_lam, h.freeze_lam]

omit [Epoch] [Cur] h s in
private theorem assemble (u : TenF) (a : Low A₀) (c : U) :
    linkL (low u x, a) + injectIC c + hessJet u x =
      packIn (low u x, hes4 u x, packData (a, -c)) := by
  change packIn (low u x, 0, packData (a, 0)) + packIn (0, 0, packData (0, -c))
      + packIn (0, hes4 u x, 0) = _
  simp only [← map_add, Prod.mk_add_mk, zero_add, add_zero]

private theorem add_inn (hx : x ∈ D) :
    inn (g+w) x = inn g x + changeJet g w x + hessJet w x := by
  have eh := hes4_add (s.reg x hx) (s.inc x hx)
  simp only [inn_eq]
  rw [s.add_low hx, s.add_data hx, eh, add_assoc,
    changeJet, probe, assemble, ← map_add]
  rfl

private theorem add_linear :
    linearJet g w x + hessJet w x = (law.varFreeze g w).input w x := by
  rw [linearJet, probe, assemble]
  change packIn (_, _, redData (signal .red g w x)) = _
  rw [data_red w (fun y hy => s.temp y (s.patch hy))]
  rfl

private theorem diff_linear (hx : x ∈ D) :
    fderiv ℝ localF (inn g x) (linearJet g w x) +
      (tt w x - (wp (g x)).acc w x) =
      op .red g w x := by
  have ht : Temporal (unpack (inn g x).g) := s.temp x hx
  change _ + (tt w x - (wp (inn g x).g).acc w x) = _
  rw [← diff_hess ht (s.inc x hx), ← map_add, s.add_linear,
    fderiv_localF (good_of_temporal ht)]
  exact target_eq (e := .red) (u := w) (s.temp x hx) (fun y hy => s.temp y (s.patch hy)) (s.inc x hx)

omit [Epoch] [Cur] h s in
private theorem regroup {E : Type} [AddCommGroup E] (a b c t r q : E) :
    a + (t-r) = b + (c + (t-q) - (r-q)) + (a-b-c) := by
  abel

/-- Exact decomposition, without any asymptotics. -/
theorem exact_step (hx : x ∈ D) :
    law.F (g+w) x = law.F g x + pert .red g (bump g w) w x + remainderF g w x := by
  change localF (inn (g+w) x) = localF (inn g x) + _ + _
  have eg : (inn g x + changeJet g w x).g = (g+w) x :=
    congrArg (g x + ·) (changeJet_g _ _)
  have ht : Temporal (unpack (inn g x + changeJet g w x).g) := by
    rw [eg]; exact s.temp_add x hx
  rw [s.add_inn hx, shift_hess ht (s.inc x hx), eg, pert_eq, Pi.sub_apply, principal,
    bump, WP.sub_acc, remainderF, ← s.diff_linear hx]
  exact regroup ..

end Seat

theorem probe_reg {w : TenF} (hw : CAt (k+1) w x) : CAt k (probe w) x :=
  CAt.clm ((low_reg hw).prodMk (auxRead_reg _ _)) _

theorem changeJet_reg {w : TenF} (hw : CAt (k+1) w x) :
    CAt k (changeJet g w) x :=
  (probe_reg hw).add ((CAt.lower (h.ic_fir.cd _).contDiffAt le_top).clm injectIC)

theorem linearJet_reg {w : TenF} (hw : CAt (k+1) w x) :
    CAt k (linearJet g w) x :=
  (probe_reg hw).add ((CAt.lower (h.ic_fir.cd _).contDiffAt le_top).clm injectIC)

theorem Spot.remainder {w : TenF} (hs : Spot k g x) (hw : CAt (k+1) w x)
    (ht : Temp (g+w) x) : CAt k (remainderF g w) x := by
  have hgood : (inn g x + changeJet g w x).Good := by
    have eg : (inn g x + changeJet g w x).g = (g+w) x :=
      congrArg (g x + ·) (changeJet_g _ _)
    apply good_of_temporal
    rw [eg]
    exact ht
  have hlin := (hs.comp vreg_localF.fderiv).clm_apply (linearJet_reg (g := g) hw)
  have hin := hs.reg.add (changeJet_reg (g := g) hw)
  have hout := ((vreg_localF.cAt hgood).lower le_top).comp x hin
  exact (hout.sub (hs.comp vreg_localF)).sub hlin

omit [Epoch] [Cur] h in
theorem bump_reg {w : TenF} (hg : CAt k g x) (hw : CAt k w x)
    (ht : Temp g x) (ht' : Temp (g+w) x) : CAt k (bump g w) x :=
  (((wp_cAt ht').lower le_top).comp x (hg.add hw)).sub
    (((wp_cAt ht).lower le_top).comp x hg)

theorem remainder_zero (g) : remainderF g 0 = 0 := by
  have el : low (0 : TenF) = 0 := by simpa only [zero_smul] using low_smul 0 (0 : TenF)
  have ea : auxRead .red 0 = 0 := by simpa only [zero_smul] using auxRead_smul 0 .red 0
  have ep (y) : probe 0 y = 0 := by rw [probe, el, ea]; exact map_zero _
  have ec : changeC g 0 = 0 := funext fun y => by simp [changeC, ep]
  have er : linked .red g 0 = 0 := funext fun y => by simp [linked_as, ep]
  funext y
  simp [remainderF, changeJet, linearJet, ec, er, h.ic_fir.zero, ep]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
