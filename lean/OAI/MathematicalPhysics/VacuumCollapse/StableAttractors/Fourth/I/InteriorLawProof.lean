module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.VReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

/-!
# Tuned law variations (implementation)

Exact algebra and power bounds for readings, settings and the operator
before injection; in particular the estimates of Interior.LawAPI.
We keep an independent stream M of scale coefficients (the actual
reading for the linearization would be `scaleCoeff h`; see Interior.Law).
We exploit delay and keep track of support: inputs are observed on
the read patch, and outputs (other than scale feedback and contributions
induced from that) for the settings variations are contained there too.

* `Scene`: at a good index. In particular we prove exact addition formulas
  under just the regularity needed for readings; we include versions for
  through-time tests. We also have echo (translation by periods).
* `Sensors`: at an epoch. We do the power estimates with real or varying
  rates. `Window` organizes time-local versions: e.g. sensor output on
  a window depends only on a slightly shorter input window.

For the feedback theory using also the slot/rack operators, the local
wave split and the forward estimates used in inversion, see Interior.Feedback
and Interior.ForwardProof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Price

open Ep ER Set Filter Topology

section
open scoped Tactic.Generic

variable {x : X 4} {h g : TenF} {s t u : Frozen}

lemma input_add (fh : CAt 2 h x) (fg : CAt 2 g x)
    (e : s.data =ᶠ[𝓝 x] t.data + u.data) :
    s.input (h+g) =ᶠ[𝓝 x] t.input h + u.input g :=
  (withData_congr .rfl e).trans (withData_add fh fg ..)

lemma input_smul {r : ℝ} (h : TenF) (e : s.data = r • t.data) :
    s.input (r • h) = r • t.input h := by
  change withData _ s.data = _
  rw [e, withData_smul]
  rfl

/-! ## Exact identities -/

variable [Epoch]

@[expose] section

/-- Coefficient of constraint variation. -/
def Dc [Cur] (x : X 4) := fderiv ℝ Inp.localC (jetStar x)

/-- Coefficient of operator variation. -/
def Df [Cur] (x : X 4) := fderiv ℝ Inp.localF (jetStar x)

/-- Settings variation with given variation of constraint feedback
(e.g. 0, before taking that reading). -/
def settingWith [Cur] (u : TenF) (M : ℤ → ℝ) (f : TenF) : Frozen := ⟨varA u M, 0, f⟩

/-- Background facts for the exact calculations. -/
structure Scene [Cur] : Prop where
  tuned : TunedAt
  gauge : ExactFIR Δ readPatch gaugeMap
  ic : ExactFIR Δ readPatch law.ic
  wedge_in : readPatch ⊆ wedge 20
  work_in : readPatch ⊆ work 55
  sensor (i) : onSensor i ⊆ readPatch
  temporal : ∀ x, Temporal (ER.unpack (gStar x))
  dc : ∀ x ∈ work 55, ContinuousAt Dc x

/-- Enough regularity for measurements on the patch, through a particular time. -/
def ReadsThrough {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (u : X 4 → E) :=
  ∀ x ∈ readPatch, x 0 ≤ t → CAt 2 u x

end

namespace Scene

variable [Cur] (S : Scene) (M N : ℤ → ℝ) {q : ℝ}
include S

lemma varA_add (hx : x 0 ≤ q) (hh : ReadsThrough q h) (hg : ReadsThrough q g) :
    varA (h+g) (M+N) =ᶠ[𝓝 x] varA h M + varA g N := by
  unfold varA
  rw [scaleAux_add, add_add_add_comm]
  exact (S.gauge.germ_add
    (fun y hy => (hh y hy.1 (hy.2.2.trans hx)).continuousAt.continuousWithinAt)
    (fun y hy => (hg y hy.1 (hy.2.2.trans hx)).continuousAt.continuousWithinAt)).add
      (EventuallyEq.refl ..)

lemma varA_smul (h : TenF) (r : ℝ) :
    varA (r • h) (r • M) = r • varA h M := by
  unfold varA
  rw [S.gauge.smul, scaleAux_smul, smul_add]

lemma varA_reg (h : TenF) : CAt 1 (varA h M) x :=
  (S.tuned.var_a_reg h M).contDiffAt.of_le (by decide)

lemma good (x : X 4) : (jetStar x).Good := Inp.good_of_temporal (S.temporal x)

lemma varC_eq (h : TenF) :
    varC h M = fun x => Dc x ((settingWith h M 0).input h x) :=
  funext fun x => (Inp.fderiv_localC (S.good x).1 _).symm

lemma varC_cont (hx : x ∈ readPatch) (hh : CAt 2 h x) :
    ContinuousAt (varC h M) x := by
  rw [S.varC_eq]
  refine (S.dc _ (S.work_in hx)).clm_apply ?_
  refine (Frozen.input_cAt (k := 0) hh (Frozen.data_cAt ?_ ?_ ?_)).continuousAt
  · exact S.varA_reg _ _
  · exact CAt.const _
  · exact CAt.const _

/-- Exact addition for the settings data variation, including the induced constraint
feedback. This second reading too needs only earlier data. -/
lemma data_add (hx : x 0 ≤ q) (hh : ReadsThrough q h) (hg : ReadsThrough q g) :
    (varFreeze (h+g) (M+N)).data =ᶠ[𝓝 x] (varFreeze h M).data + (varFreeze g N).data := by
  have aux {y : X 4} (hy : y 0 ≤ q) {a b c : TenF} (e : a =ᶠ[𝓝 y] b + c) :
      (settingWith (h+g) (M+N) a).data =ᶠ[𝓝 y]
        (settingWith h M b).data + (settingWith g N c).data := by
    refine EventuallyEq.trans ?_ (Frozen.data_add (S.varA_reg _ _) (S.varA_reg _ _))
    exact Frozen.data_congr (S.varA_add M N hy hh hg) (.of_eq (zero_add _).symm) e
  apply aux hx
  rw [← neg_add]
  apply EventuallyEq.neg
  refine (S.ic.germ_congr ?_).trans (S.ic.germ_add
    (fun _ hy => (S.varC_cont _ hy.1 (hh _ hy.1 (hy.2.2.trans hx))).continuousWithinAt)
    (fun _ hy => (S.varC_cont _ hy.1 (hg _ hy.1 (hy.2.2.trans hx))).continuousWithinAt))
  intro y hy
  have yt := hy.2.2.trans hx
  simp only [S.varC_eq, Pi.add_apply]
  rw [← map_add]
  exact congrArg _ (input_add (hh _ hy.1 yt) (hg _ hy.1 yt)
    (aux yt (.of_eq (zero_add _).symm))).self_of_nhds

lemma data_smul (h : TenF) (r : ℝ) :
    (varFreeze (r • h) (r • M)).data = r • (varFreeze h M).data := by
  have aux (a : TenF) :
      (settingWith (r • h) (r • M) (r • a)).data = r • (settingWith h M a).data := by
    rw [← Frozen.data_smul]
    simp only [settingWith, S.varA_smul, smul_zero]
  have d : (settingWith (r • h) (r • M) 0).data = r • (settingWith h M 0).data := by
    simpa only [smul_zero] using aux 0
  have e : varC (r • h) (r • M) = r • varC h M := by
    rw [S.varC_eq, S.varC_eq, input_smul _ d]
    funext y
    simp only [Pi.smul_apply, map_smul]
  change (settingWith _ _ (-law.ic _)).data = _
  rw [e, S.ic.smul, ← smul_neg]
  exact aux _

lemma varJet_add (hx : x 0 ≤ q) (hh : ReadsThrough q h) (hg : ReadsThrough q g)
    (fh : CAt 2 h x) (fg : CAt 2 g x) :
    varJet (h+g) (M+N) =ᶠ[𝓝 x] varJet h M + varJet g N :=
  input_add fh fg (S.data_add M N hx hh hg)

lemma varJet_smul (h : TenF) (r : ℝ) : varJet (r • h) (r • M) = r • varJet h M :=
  input_smul _ (S.data_smul ..)

lemma ic_off (u : VecF) (hx : x ∉ readPatch) : law.ic u =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun h => hx (S.tuned.ic_off _ h)

lemma off (h : TenF) (hx : x ∉ readPatch) : (varFreeze h 0).data =ᶠ[𝓝 x] 0 := by
  have a : (varFreeze h 0).a =ᶠ[𝓝 x] 0 := by
    change varA _ _ =ᶠ[_] _
    rw [varA, scaleAux_zero, add_zero]
    exact notMem_tsupport_iff_eventuallyEq.mp fun h => hx (S.tuned.gaugeMap_off _ h)
  have f : (varFreeze h 0).f =ᶠ[𝓝 x] 0 :=
    (S.ic_off _ hx).neg.trans (EventuallyEq.of_eq (neg_zero))
  rw [← Frozen.data_zero]
  exact Frozen.data_congr a .rfl f

lemma exact : VariationExact where
  smooth _ _ :=
    ⟨fun _ _ => (S.tuned.var_a_reg ..).contDiffAt, fun _ _ => (S.tuned.var_f_reg ..).contDiffAt⟩
  off := fun h _ => S.off h
  data_add _ _ hh hg := funext fun _ =>
    (S.data_add _ _ le_rfl (fun x hx _ => hh x hx) (fun x hx _ => hg x hx)).self_of_nhds
  data_smul _ _ _ := S.data_smul ..
  jet_add _ _ _ hh hg := S.varJet_add _ _ le_rfl (fun x hx _ => hh x hx) (fun x hx _ => hg x hx)
  jet_smul _ _ _ := S.varJet_smul ..

lemma varF_eq (h : TenF) :
    varF h M = fun x => Df x (varJet h M x) :=
  funext fun x => (Inp.fderiv_localF (S.good x) _).symm

lemma varF_add (hh : COn 2 h readPatch) (hg : COn 2 g readPatch)
    (fh : CAt 2 h x) (fg : CAt 2 g x) :
    varF (h+g) (M+N) =ᶠ[𝓝 x] varF h M + varF g N := by
  simp only [S.varF_eq]
  filter_upwards [S.exact.jet_add M N hh hg fh fg] with y e
  simp only [e, Pi.add_apply, map_add]

lemma varF_smul (h : TenF) (r : ℝ) :
    varF (r • h) (r • M) = r • varF h M := by
  rw [S.varF_eq, S.varF_eq, S.varJet_smul]
  funext y
  simp only [Pi.smul_apply, map_smul]

lemma varF_echo (h : TenF) (k : ℤ) :
    varF (shift (mark k) h) (fun i => M (i+k)) = shift (mark k) (varF h M) := by
  let d := mark k
  let v := shift d h
  let m := fun i => M (i+k)
  have inp {s t : Frozen} (a : s.a = shift d t.a) (l : s.lam = shift d t.lam)
      (f : s.f = shift d t.f) : s.input v = shift d (t.input h) := by
    funext y
    rw [Frozen.input, Frozen.data, a, l, f, grad4_shift]
    unfold v
    rw [grad4_shift, hes4_shift]
    rfl
  have j : shift d (frozenStar.input gStar) = frozenStar.input gStar :=
    shift_periods (funext S.tuned.periodic_jet) k
  have a : varA v m = shift d (varA h M) := by
    rw [varA, show gaugeMap v = _ from S.gauge.echo k h,
      show scaleAux m = _ from scaleAux_shift M k]
    rfl
  have c : varC v m = shift d (varC h M) := by
    have e := inp (s := settingWith v m 0) (t := settingWith h M 0) a rfl rfl
    funext y
    change frozenStar.varC gStar (settingWith v m 0) v y = _
    rw [Frozen.varC, e, ← j]
    rfl
  have f : (varFreeze v m).f = shift d (varFreeze h M).f := by
    change -law.ic (varC v m) = _
    rw [c, show law.ic (shift d _) = _ from S.ic.echo k _]
    rfl
  funext y
  change varF v m y = _
  rw [varF, Frozen.varF, inp a rfl f, ← j]
  rfl

lemma scale_add [ScaleOK] (hh : ReadsThrough q h) (hg : ReadsThrough q g)
    {i} (hi : scaleStamp i ≤ q) :
    scaleCoeff (h+g) i = scaleCoeff h i + scaleCoeff g i := by
  have e (y : X 4) (hy : y ∈ onSensor i) : y 0 ≤ q := by price only [hi, onSensor_before hy]
  exact scaleCoeff_add
    (fun y hy => (hh y (S.sensor _ hy) (e _ hy)).continuousAt.continuousWithinAt)
    (fun y hy => (hg y (S.sensor _ hy) (e _ hy)).continuousAt.continuousWithinAt)

end Scene

/-- Inputs for power estimates at a given fee. -/
structure Sensors (fee : ℝ) : Prop extends ScaleOK where
  nonneg : 0 ≤ fee
  scene : Ev Scene
  fir : TunedFIR
  dc : (workV 55).Band root (2*p) fee Dc
  df : (workV 55).Band root (2*p) fee Df

omit [Epoch] in
theorem sensors (fee : ℝ) (hp : 0 < fee) : Usually (Sensors fee) := by
  generic e =>
    have dc := demand% Inp.vreg_localC.fderiv.jetStar' hp
    have f := demand% tunedFIR
    refine ⟨demand% scaleOK, hp.le, ?_, f, dc, demand% Inp.vreg_localF.fderiv.jetStar' hp⟩
    have base := demand% patchBase
    have cont : Ev (∀ x ∈ work 55, ContinuousAt Dc x) := by
      apply Ev.forall_iff.mpr
      intro x
      apply Ev.imp_iff.mpr
      intro hx
      exact (dc.cap.uc x hx 0 le_top).mono (fun c => c.continuousAt)
    have patch := f.station.patch_periodic
    have inside : tsupport ampSensor ⊆ readPatch :=
      (demand% flatStation_safePatch).sensor.trans interior_subset
    have temporal := (demand% Fill.nominal).actual.temporal
    evt [base.wedge, base.work, f.now, f.gauge.exact, f.ic.exact, cont, temporal]
      with wg work now g i c temporal
    refine ⟨now, g, i, wg _ (levN 20), work _ (levN 55), ?_, temporal, c⟩
    intro i x hx
    have t : x - i • X.cons Δ 0 ∈ readPatch := by
      rw [← tick_z]
      exact inside hx
    have e := (Function.Periodic.zsmul patch i _).mpr t
    rwa [sub_add_cancel] at e

end

/-! ## The domains for sensor estimates

We do the global, through-a-time and local (halo) estimates by the
same argument. The through-estimate also has a version with lag.
-/

/-- Which times to test. A halo is all times a bounded distance from t. -/
inductive Window
  | all
  | past (t : ℋ ℝ)
  | halo (t : ℋ ℝ)

namespace Window

@[expose] section

def has : Window → (ℋ ℝ) → Prop
  | all, _ => True
  | past t, s => Ev (s ≤ t)
  | halo t, s => ∃ R : ℝ, Ev (|s - t| ≤ R)

def timed {E : Type} (w : Window) (stamp : ℋ (E → ℝ)) (d : View K E) : View K E where
  has x :=
    match w with
    | all => d.has x
    | past _ | halo _ => d.has x ∧ w.has (stamp x)
  w := d.w

def cut (w : Window) := timed (E := X 4) w (fun x => x 0)

variable [Epoch]

def stream (w : Window) (γ : ℋ ℝ) := w.timed scaleStamp (streamV γ)

def patch (w : Window) (γ : ℋ ℝ) := w.cut ((View.of K readPatch).growth γ)

def space (w : Window) (γ : ℋ ℝ) := w.cut (globalV γ)

/-- v extends w, with enough recent past in w up to any fixed positive lag.
Thus delayed operations can be tested from w to v. -/
structure Extends (v w : Window) : Prop where
  sub {t : ℋ ℝ} : w.has t → v.has t
  back {s t : ℋ ℝ} {d : ℝ} : v.has t → 0 < d → Ev (s + d ≤ t) → Ev (t - Δ ≤ s) → w.has s

end

variable {v w : Window}

lemma timed_mem {E : Type} {stamp : ℋ (E → ℝ)} {d : View K E} {x : ℋ E} :
    (w.timed stamp d).has x ↔ d.has x ∧ w.has (stamp x) := by
  cases w with
  | all => exact ⟨fun h => ⟨h, trivial⟩, And.left⟩
  | _ => rfl

lemma mem {d : View K (X 4)} {x : ℋ (X 4)} :
    (w.cut d).has x ↔ d.has x ∧ w.has (x 0) := timed_mem

lemma mono {d d' : View K (X 4)} (s : d.Sub d') :
    (w.cut d).Sub (w.cut d') := by
  intro x hx
  obtain ⟨hx, hx'⟩ := mem.mp hx
  exact ⟨mem.mpr ⟨(s x hx).1, hx'⟩, (s x hx).2⟩

lemma cut_sub {d : View K (X 4)} : (w.cut d).Sub d :=
  fun _ hx => ⟨(mem.mp hx).1, .refl⟩

variable [Epoch] {γ : ℋ ℝ}

lemma stream_mem {i : ℋ ℤ} : (w.stream γ).has i ↔ w.has (scaleStamp i) :=
  timed_mem.trans ⟨And.right, fun h => ⟨trivial, h⟩⟩

lemma patch_mem {x : ℋ (X 4)} :
    (w.patch γ).has x ↔ Ev (x ∈ readPatch) ∧ w.has (x 0) := mem

lemma stream_sub : (w.stream γ).Sub (streamV γ) :=
  fun _ _ => ⟨trivial, .refl⟩

lemma refl : w.Extends w := by
  refine ⟨id, fun {s t d} ht hl a b => ?_⟩
  cases w with
  | all => trivial
  | past x =>
    change Ev (t ≤ x) at ht
    change Ev (s ≤ x)
    evt [ht, a] with ht a
    price only [hl, ht, a]
  | halo x =>
    obtain ⟨R, h⟩ := ht
    refine ⟨R + |Δ|, ?_⟩
    evt [h, a, b] with h a b
    rw [abs_le] at h ⊢
    constructor <;> price only [hl, a, b, h.1, h.2, le_abs_self Δ, abs_nonneg Δ]

/-- Can extend any past with a positive, at least inverse-subpower delay
(in fact we may use any infinitesimal such delay). -/
lemma lag (t : ℋ ℝ) : ∃ q : ℋ ℝ, Ev (t < q) ∧ K.Lo 0 (q - t) ∧ (past q).Extends (past t) := by
  let l : ℋ ℝ := (Real.log K.val)⁻¹
  have pos : Ev (0 < l) :=
    (K.log_tendsto.eventually (eventually_gt_atTop 0)).mono fun _ h => inv_pos.mpr h
  have mag : K.Mag 0 l := by simpa only [neg_zero] using K.log_mag.inv
  have ht : Ev (t < t + l) := pos.mono fun h => lt_add_of_pos_right _ h
  refine ⟨_, ht, mag.lo.congr (Ev.all (add_sub_cancel_left ..).symm), ?_, ?_⟩
  · exact fun h => (Ev.and h ht).mono fun p => le_trans p.1 p.2.le
  · intro s u d hu hd h _
    have le : Ev (l ≤ d) := K.log_tendsto.inv_tendsto_atTop.eventually (ge_mem_nhds hd)
    exact ((h.and hu).and le).mono fun p => le_of_add_le_add_right
      (le_trans (add_le_add le_rfl p.2) (p.1.1.trans p.1.2))

end Window

/-! ## Sensor estimates -/

variable [Epoch]

open Window

variable {v w : Window} {fee c : ℝ} {γ : ℋ ℝ}

lemma reader_lag {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℋ ((X 4 → ι → ℝ) → X 4 → F)} (h : Reader K Δ readPatch R)
    {f : ℋ (X 4 → ι → ℝ)} (wt : Weight γ) (e : v.Extends w) (hf : (w.patch γ).Bd c f) :
    (v.space γ).Band 0 0 c (R f) := by
  obtain ⟨d, p, sym⟩ := h.delay
  refine View.band_slow_iff.mpr fun m x hx => ?_
  refine (sym (fun y hy yt => ?_)).lower le_top
  have a := e.back (mem.mp hx).2 p yt (hy.mono fun h => h.2.1)
  exact (hf y (patch_mem.mpr ⟨hy.mono fun h => h.1, a⟩)).trans
    ((wt.exp_mono (s := y 0) (t := x 0) (yt.mono fun h => by price only [p, h])).mul_right _)

lemma stamp (i : ℤ) : scaleStamp i ∈ Icc (mark i) (mark i + Δ) := by
  have h := scaleStamp_window i
  rw [mark_add] at h
  have : mark 1 = Δ := by simp [mark]
  constructor <;> price only [this, h.1, h.2]

variable {M : ℋ (ℤ → ℝ)}

private lemma aux_lag (wt : Weight γ) (e : v.Extends w)
    (hf : (w.stream γ).Bd c M) : (v.space γ).Band 0 0 c (scaleAux M) := by
  refine View.band_slow_iff.mpr fun m x hx => ?_
  refine (scaleAux_sym (fun i hi => ?_)).lower le_top
  have a : w.has (scaleStamp i) := e.back (mem.mp hx).2
    (by norm_num : (0:ℝ) < 0.25) (hi.mono fun h => by price only [h.before])
    (hi.mono fun h => by price only [h.window.2, (stamp i).1])
  exact (hf i (stream_mem.mpr a)).trans
    ((wt.exp_mono (s := mark i) (t := x 0) (hi.mono fun h => by price only [h.window.1])).mul_right _)

namespace Sensors

variable (s : Sensors fee)
include s

lemma patch_wed : (w.patch γ).Sub (w.cut (wed 20 γ)) :=
  mono fun _ hx => ⟨(Ev.and s.scene hx).mono (fun h => h.1.wedge_in h.2), .refl⟩

lemma patch_work {x : ℋ (X 4)} (hx : (w.patch γ).has x) : Ev (x ∈ work 55) :=
  (s.scene.and (patch_mem.mp hx).1).mono fun h => h.1.work_in h.2

variable {h : ℋ TenF}

lemma scale (wt : Weight γ) (hf : (w.patch γ).Bd c h) :
    (w.stream γ).Bd (c - 0.01) (scaleCoeff h) := by
  have := s.toScaleOK
  intro i hi
  refine (scaleCoeff_dom (b := Real.exp (γ * mark i) * K.val ^ c) (fun x hx => ?_)).congr_right ?_
  · have a : w.has (x 0) := Window.refl.back (stream_mem.mp hi)
      (by norm_num : (0:ℝ) < 0.25)
      (hx.mono fun h => by price only [onSensor_before h])
      (hx.mono fun h => by price only [(stamp i).2, (onSensor_window h).1])
    have hh := hf x (patch_mem.mpr ⟨(s.scene.and hx).mono fun h => h.1.sensor _ h.2, a⟩)
    exact hh.trans ((wt.exp_le (s := x 0) (t := mark i) (r := Δ)
      (hx.mono fun h => (onSensor_window h).2)).mul_right _)
  · change Ev (scaleFee * _ = Real.exp (γ * mark i) * K.val ^ _)
    evt []
    rw [sub_eq_add_neg, Real.rpow_add K.pos, scaleFee]
    ring

/-- Bounds for all parts of the settings variation. For example, these apply
when testing the input through t and output through an infinitesimally later time. -/
lemma setting (wt : Weight γ) (e : v.Extends w)
    (hf : (w.patch γ).Low 2 c h) (hm : (w.stream γ).Bd c M) :
    (v.space γ).Band 0 0 (c+fee) (varFreeze h M).data ∧
    (v.space γ).Band 0 0 (c+fee) (varFreeze h M).a ∧
    (v.space γ).Band 0 0 (c+fee) (varFreeze h M).f := by
  have a : (v.space γ).Band 0 0 c (varA h M) :=
    (reader_lag s.fir.gauge wt e hf.bd).add (aux_lag wt e hm)
  have J : (w.patch γ).Low 0 c ((settingWith h M 0).input h) := by
    have sub : (w.patch γ).Sub (v.space γ) := fun _ hx =>
      ⟨mem.mpr ⟨trivial, e.sub (patch_mem.mp hx).2⟩, .refl⟩
    exact hf.input (View.Low.data ((View.band_slow_iff.mp (a.restrict sub)) _) .zero .zero)
  have b : (w.patch γ).Low 0 (fee+c) (varC h M) := by
    have sub : (w.patch γ).bare.Sub (workV 55) := fun _ hx => ⟨s.patch_work hx, .refl⟩
    apply (J.apply (((s.dc.restrict sub).low).lower (Nat.zero_le _))).congr
    exact s.scene.mono fun S => (S.varC_eq ..).symm
  rw [add_comm] at b
  have A : (v.space γ).Band 0 0 (c+fee) (varFreeze h M).a :=
    a.grow (by price only [s.nonneg])
  have F : (v.space γ).Band 0 0 (c+fee) (varFreeze h M).f := (reader_lag s.fir.ic wt e b.bd).neg
  exact ⟨A.of_slow.data .zero F, A, F⟩

lemma bounds [Ladder] {ε : ℝ} (he : 2*fee ≤ ε) : VariationBounds ε := by
  refine ⟨s.scene.mono Scene.exact, ?_, ?_, ?_⟩
  · intro h m γ c wt hf hm
    obtain ⟨u, a, b⟩ := s.setting wt (Window.refl (w := .all))
      (hf.restrict s.patch_wed) hm
    have le : c + fee ≤ c + ε := by price only [he, s.nonneg]
    exact ⟨u.grow le, a.grow le, b.grow le⟩
  · intro h γ c wt hf
    exact s.scale (w := .all) wt (hf.restrict s.patch_wed)
  · intro h m γ x c n z wt hz z55 n1 n2 hx hf hm
    have u := (s.setting wt (Window.refl (w := .all))
      (((hf.restrict hz).restrict s.patch_wed).low.lower n1) hm).1
    have space : z.Sub (all.space γ) := z55.trans (fun _ _ => ⟨trivial, .refl⟩)
    have bare : z.bare.Sub (workV 55) := fun x hx => ⟨(z55 x hx).1, .refl⟩
    have px : 0 ≤ x := by price only [hx]
    have J : z.Band n x (c + fee + 2*x) (varJet h m) := by
      refine ((hf.trade (n+2)).grow ?_).input
        ((u.restrict space).of_slow.grow (by price only [px]))
      rw [Nat.add_sub_cancel_left, max_eq_left px]
      price only [s.nonneg]
    refine ⟨J.grow (by price only [he, s.nonneg]), ?_⟩
    have df := s.df.weaken bare n2 (max_le_max hx le_rfl) le_rfl
    apply ((J.apply df).grow (by price only [he])).congr
    exact s.scene.mono fun S => (S.varF_eq ..).symm

/-! ## Additivity and congruence -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℋ (X 4 → E)} {x : ℝ}

lemma reads_through {t : ℋ ℝ} (hc : ((wed 20 γ).through t).Cap x u) :
    Ev (ReadsThrough t u) := by
  apply Ev.forall_iff.mpr
  intro y
  apply Ev.imp_iff.mpr
  intro hy
  apply Ev.imp_iff.mpr
  intro ht
  exact hc.uc y ⟨(s.scene.and hy).mono (fun p => p.1.wedge_in p.2), ht⟩ 2 le_top

lemma reads (hc : (wed 20 γ).Cap x u) :
    Ev (COn 2 u readPatch) := by
  apply Ev.forall_iff.mpr
  intro y
  apply Ev.imp_iff.mpr
  intro hy
  exact hc.uc y ((s.scene.and hy).mono (fun p => p.1.wedge_in p.2)) 2 le_top

end

variable {d : View K (X 4)} {g : ℋ TenF} {x : ℝ}

lemma varF_add (small : (wed 20 γ).Sub d)
    (hh : d.Cap x h) (hg : d.Cap x g) (M N : ℋ (ℤ → ℝ)) :
    d.Null (varF (h+g) (M+N) - (varF h M + varF g N)) := by
  apply View.Null.zero.germ
  intro y hy
  evt [s.scene, s.reads (hh.restrict small), s.reads (hg.restrict small),
       hh.uc _ hy 2 le_top, hg.uc _ hy 2 le_top] with S uh ug fh fg
  exact (S.varF_add M N uh ug fh fg).mono fun _ e => (sub_eq_zero.mpr e).symm

lemma scale_add (hh : (wed 20 γ).Cap x h) (hg : (wed 20 γ).Cap x g) :
    Ev (scaleCoeff (h+g) = scaleCoeff h + scaleCoeff g) := by
  have := s.toScaleOK
  evt [s.scene, s.reads hh, s.reads hg] with S hh hg
  exact funext fun i => S.scale_add (fun x hx _ => hh x hx) (fun x hx _ => hg x hx) le_rfl

lemma congr [Ladder] (wt : Weight γ)
    (small : (wed 20 γ).Sub d) (big : d.Sub (full 55 γ)) {m n : ℋ (ℤ → ℝ)}
    (hh : d.Cap x h) (hd : d.Null (h - g)) (ht : (streamV γ).Tiny (m-n)) :
    d.Null (varF h m - varF g n) := by
  have b : d.Null (varF (h-g) (m-n)) := by
    refine (View.null_iff_band 2 1).mpr fun c => ?_
    exact ((s.bounds le_rfl).band wt small big (x := 1) (c := c - 2*fee - 2)
      le_rfl (by price) (by price) hd.band (ht _)).2.grow (by price)
  have hg := hh.of_null hd
  refine ((s.varF_add small hg hd.cap n (m-n)).add b).congr ?_
  evt []
  rw [add_sub_cancel, add_sub_cancel, ← sub_sub]
  exact funext fun _ => sub_add_cancel ..

end Sensors

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
