module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralStabilizer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reality
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRSupp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
public import Mathlib.MeasureTheory.Function.Holder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Timed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import Mathlib.MeasureTheory.Function.UniformIntegrable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRSliceEst
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Transfer for the free wave system

V E4, feedback stabilization. On either cylinder (outflow or inflow supported),
at level one:

* Construct two transfer operators for the free wave. Send a forcing profile
  (gain × actuator) and receive the final state; or send an initial state
  and receive a jet profile to sense. Profiles use ordinary L² on spacetime.
  Both operators follow by continuity from the classical estimates.
* If we implement delayed feedback, monodromy changes by a sum of outer
  products built from the transfer operators.
* Under richness and localization hypotheses, there exists a choice
  stabilizing monodromy. Apply the Wave spectral lemma in either its
  sensor or actuator version, using time cutoff (reproduce the return
  by forcing in a window) to get the needed approximation properties.

Here “free” means no feedback. Location and Calibration
verify the hypotheses.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Wave
open Weak (Test)
open scoped Topology Accelerate FastAdditive

/-! ## L² toolkit -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {D U : Set (X 4)} {f : X 4 → E}

abbrev μ (D : Set (X 4)) : Measure (X 4) := volume.restrict D
abbrev H (D : Set (X 4)) (E : Type) [NormedAddCommGroup E] : Type :=
  Lp E 2 (μ D)

def lift (D : Set (X 4)) (f : X 4 → E) : H D E := by
  classical
  exact if h : MemLp f 2 (μ D) then h.toLp f else 0

lemma lift_ae (hD : IsCompact D) (hf : ContinuousOn f D) :
    lift D f =ᵐ[μ D] f := by
  rw [lift, dite_eq_left (show MemLp f 2 (μ D) from memLp_compact hD hf)]
  exact MemLp.coeFn_toLp _

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma multiplier {B : X 4 → E →L[ℝ] F}
    (hD : IsCompact D) (h : ContinuousOn B D) :
    ∃ L : H D E →L[ℝ] H D F, ∀ v, L v =ᵐ[μ D] fun x => B x (v x) := by
  have hB : MemLp B ⊤ (μ D) := memLp_compact hD h
  let I := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
  refine ⟨I.holderL _ _ _ _ (hB.toLp _), fun v => ?_⟩
  refine (I.coeFn_holder (hB.toLp _) v (r := 2)).trans ?_
  filter_upwards [hB.coeFn_toLp] with x hx
  rw [hx]
  rfl

omit [NormedSpace ℝ E] in
lemma exists_restrict (hU : MeasurableSet U) (v : H D E) :
    ∃ w : H D E, w =ᵐ[μ D] U.indicator v :=
  ⟨_, ((Lp.memLp v).indicator hU).coeFn_toLp⟩

omit [NormedSpace ℝ E] in
lemma norm_H (v : H D E) : ‖v‖ = norm2 (μ D) v := by
  have h := Lp.aestronglyMeasurable v
  rw [Lp.norm_def, toReal_eLpNorm, norm2_eq_lpNorm h]

/-- Approximate by smooth tests in the same zone. -/
lemma test_closure (hD : IsCompact D) (hU : IsOpen U) (v : H D E)
    (hv : ∀ᵐ x ∂μ D, x ∉ U → v x = 0) :
    v ∈ closure (lift D '' {f | Test U f}) := by
  -- First trim the input to a closed set inside U.
  have : IsFiniteMeasure (μ D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  rw [← closure_closure, Metric.mem_closure_iff]
  intro ε hp
  obtain ⟨δ, pos, hδ⟩ := (Lp.memLp v).eLpNorm_indicator_le (by norm_num) (by simp)
    (ENNReal.ofReal_pos.mpr (half_pos hp))
  obtain ⟨K, sub, c, m⟩ := hU.measurableSet.exists_isClosed_sdiff_lt (measure_ne_top (μ D) U)
    pos.ne'
  obtain ⟨w, hw⟩ := exists_restrict c.measurableSet v
  have d : dist v w ≤ ε / 2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (half_pos hp).le).mp ?_
    rw [← edist_dist, Lp.edist_def]
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (hδ _ (hU.measurableSet.diff c.measurableSet) m.le)
    filter_upwards [hv, hw] with x hx e
    by_cases k : x ∈ K
    · simp [k, e]
    by_cases u : x ∈ U
    · simp [k, e, u]
    · simp [e, u, hx u]
  refine ⟨w, ?_, d.trans_lt (half_lt_self hp)⟩
  -- On L², multiply by a smooth cutoff: fixes w and maps tests to tests localized in U.
  obtain ⟨f, hf, hs, he, _⟩ := cutoff_closed c hU sub
  obtain ⟨L, hL⟩ := multiplier (B := fun x => f x • ContinuousLinearMap.id ℝ E)
    hD (hf.continuous.smul continuous_const).continuousOn
  change ∀ z, L z =ᵐ[μ D] fun x => f x • z x at hL
  have eq : L w = w := by
    apply Lp.ext
    filter_upwards [hL w, hw] with x hx e
    by_cases k : x ∈ K
    · rw [hx, (he x k).self_of_nhds, one_smul]
    · simp [hx, e, k]
  have hc := image_closure_subset_closure_image L.continuous
    ⟨w, Lp.dense_hasCompactSupport_contDiff (by simp) w, eq⟩
  refine closure_mono ?_ hc
  rintro _ ⟨z, ⟨g, hz, compact, cd⟩, rfl⟩
  have ht : Test U (f • g) := ⟨hf.smul cd, compact.smul_left,
    (tsupport_smul_subset_left f g).trans hs⟩
  refine ⟨_, ht, Lp.ext ((lift_ae hD ht.smooth.continuous.continuousOn).trans ?_)⟩
  filter_upwards [hz, hL z] with x hx hx'
  rw [hx', hx]
  rfl

/-- The tests detect vanishing in U. -/
lemma test_ae {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ x ≠ 0, 0 < b x x)
    (hD : IsCompact D) (hU : IsOpen U) (v : H D E)
    (hv : ∀ f, Test U f → b.lpPairing (μ D) 2 2 (lift D f) v = 0) :
    ∀ᵐ x ∂μ D, x ∈ U → v x = 0 := by
  obtain ⟨w, hw⟩ := exists_restrict hU.measurableSet v
  have hcl := test_closure hD hU w
    (hw.mono (fun x hx h => hx.trans (indicator_of_notMem h _)))
  have he : b.lpPairing (μ D) 2 2 w v = 0 := by
    let L := (b.lpPairing (μ D) 2 2).flip v
    exact closure_minimal (by rintro _ ⟨f, hf, rfl⟩; exact hv f hf)
      (isClosed_eq L.continuous (continuous_const (y := 0))) hcl
  rw [ContinuousLinearMap.lpPairing_eq_integral] at he
  have hn : ∀ᵐ x ∂μ D, 0 ≤ b (w x) (v x) := by
    filter_upwards [hw] with x hx
    rw [hx]
    by_cases hx : x ∈ U
    · by_cases hz : v x = 0
      · simp [hx, hz]
      · rw [indicator_of_mem hx]
        exact (hb _ hz).le
    · simp [hx]
  have hi := memLp_one_iff_integrable.mp (b.memLp_of_bilin 1 (Lp.memLp w) (Lp.memLp v))
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp he, hw] with x hx hwx hu
  rw [hwx, indicator_of_mem hu] at hx
  by_contra hz
  exact (hb _ hz).ne' hx

end

/-- Extend by continuity, testing a linear map on its graph. This formulation
avoids giving the dense subspace and map additional structure: just check
closure under subtraction, then get real linearity by continuity. -/
private lemma extend_rel {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]
    (r : E → F → Prop)
    (s : ∀ {x y a b}, r x a → r y b → r (x-y) (a-b))
    (d : Dense {x | ∃ y, r x y})
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ {x y}, r x y → ‖y‖ ≤ C * ‖x‖) :
    ∃ L : E →L[ℝ] F, ∀ {x y}, r x y → L x = y := by
  choose f hf using fun x : {x | ∃ y, r x y} => x.property
  have hl : LipschitzWith ⟨C, hc⟩ f := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact h (s (hf x) (hf y))
  let g := d.extend f
  have hg : Continuous g := (d.uniformContinuous_extend hl.uniformContinuous).continuous
  have he {x y} (hx : r x y) : g x = y := by
    let z : {x | ∃ y, r x y} := ⟨x, _, hx⟩
    refine (d.extend_eq hl.continuous z).trans ?_
    have := h (s (hf z) hx)
    change ‖_‖ ≤ _ * ‖x-x‖ at this
    simpa [sub_eq_zero] using this
  have hs x y : g (x-y) = g x - g y := by
    refine (d.prod d).induction (P := fun z => g (z.1-z.2) = g z.1 - g z.2) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) (x, y)
    rintro z ⟨⟨a, ha⟩, b, hb⟩
    rw [he ha, he hb, he (s ha hb)]
  let G : E →+ F :=
    { toFun := g
      map_zero' := by simpa using hs 0 0
      map_add' := fun x y => sub_eq_iff_eq_add.mp (by rw [←hs, add_sub_cancel_right]) }
  exact ⟨G.toRealLinearMap hg, he⟩

/-! ## Transfer -/

abbrev K := Option (Fin 4)

-- Values V and jets J. Level-one complex state space S with reality R,
-- and real states E. As in Wave we use the full torus state space: the
-- cylinder boundary condition is encoded by a projection (`cut`).

abbrev V (ι : Type) := ι → ℝ
abbrev J (ι : Type) := K → V ι
abbrev S (ι : Type) [Fintype ι] := (Y ι).Space 1
abbrev R (ι : Type) [Fintype ι] := (Y ι).reality 1
abbrev E (ι : Type) [Fintype ι] : Type := (R ι).real

variable {ι : Type} [Fintype ι]

def free (L : LinearEq ι) : LinearBlock ι := ⟨L, []⟩

/-- A free equation on a cylinder. -/
structure Stage (ι : Type) [Fintype ι] where
  L : LinearEq ι
  bc : Boundary
  Ω : Set (X 3)
  a : ℝ
  b : ℝ
  valid : (free L).CylValid (200 : ℕ) bc Ω a b
  deep : ∀ᵐ x ∂μ (cyl Ω a b), x ∈ interior (cyl Ω a b)

abbrev j (u : X 4 → V ι) := jet u (pd 0 u)

lemma free_resid (L : LinearEq ι) (u : X 4 → V ι) (x : X 4) :
    (free L).resid u x = pds [0, 0] u x - (L x).acc u x := by
  change pd 0 (pd 0 u) x - ((L x).acc u x + 0) = _
  rw [add_zero]
  rfl

namespace Stage
variable (w : Stage ι)

abbrev D := cyl w.Ω w.a w.b
abbrev Reg := CylReg (E := V ι) 2 w.bc w.Ω w.a w.b
abbrev res := (free w.L).resid
abbrev tr := cylTrace (ι := ι) w.bc w.Ω

lemma lt : w.a < w.b := w.valid.lt

abbrev cut := w.bc.cutOp ι 1 w.Ω

lemma dom : CylDomain w.Ω := w.valid.domain
lemma comp : IsCompact w.D := w.dom.compact_cyl ..
lemma aeD : ∀ᵐ x ∂μ w.D, x ∈ w.D := ae_restrict_mem w.comp.measurableSet
lemma left : w.a ∈ Icc w.a w.b := ⟨le_rfl, w.lt.le⟩
lemma right : w.b ∈ Icc w.a w.b := ⟨w.lt.le, le_rfl⟩

variable {u v : X 4 → V ι}

lemma jet_cont (hu : w.Reg u) : ContinuousOn (j u) w.D := by
  refine COn.continuousOn (k := 1) (fun x hx => ?_)
  have h := hu.smooth x hx
  exact h.jet (h.pd _ le_rfl)

/-- Trace as a real state. -/
lemma trace_exists (hu : w.Reg u) {t} (ht : t ∈ Icc w.a w.b) :
    ∃ y : E ι, w.tr u t = y.val.val := by
  let x : S ι := ⟨_, hu.trace_has w.dom w.lt ht⟩
  exact ⟨⟨x, HScale.Space.ext (hu.trace_bar w.dom w.lt ht)⟩, rfl⟩

abbrev A := (free w.L).mono 1 w.bc w.Ω w.a w.b
lemma A_bar (x : S ι) : w.A ((R ι).conj x) = (R ι).conj (w.A x) :=
  (w.valid.mono_bar le_rfl le_rfl (by norm_num) x).symm

/-- Return on real states. -/
def U : E ι →L[ℝ] E ι := Reality.restrict _ _ w.A w.A_bar

/-! ### A common dense set of inputs -/

abbrev Fast (x : E ι) := (Y ι).Fast x.val.val

private lemma real (x : E ι) : (Y ι).bar x.val.val = x.val.val :=
  congrArg HScale.Space.val ((R ι).mem_real.mp x.property)

lemma dense_fast : Dense {x : E ι | Fast x} := by
  intro x
  have hx := x.val.property
  have r := real x
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨n, hn⟩ := (hx.tendsto_cut.eventually (gt_mem_nhds he)).exists
  refine ⟨⟨⟨_, hx.cut n⟩, ?_⟩, hx.reg.fast_cut _, ?_⟩
  · exact HScale.Space.ext ((hx.bar_cut n).trans (congrArg _ r))
  rw [dist_comm, dist_eq_norm]
  exact hn

private lemma solve {B : LinearBlock ι} (hB : B.CylValid (200 : ℕ) w.bc w.Ω w.a w.b)
    {x : E ι} (hx : Fast x) {p : X 4 → V ι} (hp : Test w.D p) :
    ∃ u, w.Reg u ∧ w.tr u w.a = (w.cut x.val).val ∧ EqOn (B.resid u) p w.D := by
  have rp : CylReg 22 w.bc w.Ω w.a w.b p :=
    ⟨fun _ _ => CAt.lower hp.smooth.contDiffAt le_top, fun _ _ h =>
      image_eq_zero_of_notMem_tsupport (fun hm => h.2 (hp.supp hm).2)⟩
  have bd := JetsBd.eventually_compact (n := 22) rp.smooth w.comp
  obtain ⟨_, _, step⟩ := hB.cauchy le_rfl 2 le_rfl (by decide)
  obtain ⟨_, hb, hj⟩ := ((eventually_ge_atTop ((Y ι).norm (2+10) x.val.val)).and bd).exists
  obtain ⟨u, hu, _, sol, e⟩ := step (real x) ((hx _).bd.mono hb) rp hj
  exact ⟨_, hu, e.trans (w.dom.cutOp_val ..).symm, sol⟩

/-- A classical homogeneous run. -/
structure Run (B : LinearBlock ι) (x : E ι) (u : X 4 → V ι) : Prop where
  reg : w.Reg u
  src : ∀ p ∈ w.D, B.resid u p = 0
  init : w.tr u w.a = (w.cut x.val).val

abbrev Free := w.Run (free w.L)

lemma run {B} (h : LinearBlock.CylValid B (200 : ℕ) w.bc w.Ω w.a w.b)
    {x} (hx : Fast x) : ∃ u, w.Run B x u := by
  obtain ⟨u, hu, e, f⟩ := w.solve h hx Weak.Test.zero
  exact ⟨u, hu, fun _ hp => f hp, e⟩

lemma last {B} (h : LinearBlock.CylValid B (200 : ℕ) w.bc w.Ω w.a w.b)
    {x} (hu : w.Run B x u) : w.tr u w.b = (B.mono 1 w.bc w.Ω w.a w.b x.val).val :=
  h.trace_end le_rfl ⟨hu.reg.smooth, hu.reg.supported, hu.src⟩
    (hu.init.trans (w.dom.cutOp_val ..))

lemma free_last {x} (hu : w.Free x u) : w.tr u w.b = (w.U x).val.val :=
  w.last w.valid hu

lemma forced {p} (hp : Test w.D p) :
    ∃ u, w.Reg u ∧ w.tr u w.a = 0 ∧ EqOn (w.res u) p w.D := by
  obtain ⟨u, hu, e, f⟩ := w.solve w.valid (x := 0) (Y ι).fast_zero hp
  change _ = (w.cut 0).val at e
  rw [map_zero] at e
  exact ⟨u, hu, e, f⟩

/-! ### Transfer operators

`watch` and `send` are the two off-diagonal blocks of

    (initial, driver) → (final, jet).

We already have U (initial → final); we don't need the fourth block.
Both extensions here follow the same pattern:

* relation given by classical solution;
* dense domain (fast data or test drivers);
* controlled by the energy estimate.
-/

variable {w}

private lemma reg_sub (hu : w.Reg u) (hv : w.Reg v) : w.Reg (u-v) := by
  refine ⟨fun x hx => (hu.smooth x hx).sub (hv.smooth x hx), fun h x hx => ?_⟩
  rw [Pi.sub_apply, hu.supported h _ hx, hv.supported h _ hx, sub_self]

private lemma src_sub (hu : w.Reg u) (hv : w.Reg v) {x} (hx : x ∈ w.D) :
    w.res (u-v) x = w.res u x - w.res v x := by
  have ps : pds [0, 0] (u-v) x = _ := pds_sub _ (hu.smooth x hx) (hv.smooth x hx)
  simp only [res, free_resid]
  rw [Coeff.acc_sub _ (hu.smooth x hx) (hv.smooth x hx), ps, sub_sub_sub_comm]

private lemma j_sub (hu : w.Reg u) (hv : w.Reg v) {x} (hx : x ∈ w.D) :
    j (u-v) x = j u x - j v x := by
  funext k
  cases k with
  | none => rfl
  | some k =>
    simp only [j, Pi.sub_apply, jet_pd]
    exact pd_sub _ ((hu.smooth x hx).diff (by decide)) ((hv.smooth x hx).diff (by decide))

variable (w)

private lemma energy :
    ∃ C > 0, ∀ {u}, w.Reg u →
      (Y ι).norm 1 (w.tr u w.b) + norm2 (μ w.D) (j u) ≤
        C * ((Y ι).norm 1 (w.tr u w.a) + norm2 (μ w.D) (w.res u)) := by
  obtain ⟨C, hC, h⟩ := w.valid.energy le_rfl
  exact ⟨C, hC, fun hu => h hu _ w.right⟩

private lemma tr_sub (hu : w.Reg u) (hv : w.Reg v) {t} (ht : t ∈ Icc w.a w.b) :
    w.tr (u-v) t = w.tr u t - w.tr v t :=
  hu.trace_sub hv w.dom w.lt ht

lemma can_watch :
    ∃ L : E ι →L[ℝ] H w.D (J ι), ∀ {x z},
      (∃ u, w.Free x u ∧ (z : H w.D (J ι)) =ᵐ[μ w.D] j u) → L x = z := by
  obtain ⟨C, hC, h⟩ := w.energy
  apply extend_rel (C := C * ‖w.cut‖)
  · rintro x y z z' ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    refine ⟨u-v, ⟨reg_sub hu.reg hv.reg, fun p hp => ?_, ?_⟩, ?_⟩
    · exact (src_sub hu.reg hv.reg hp).trans
        (sub_eq_zero.mpr ((hu.src p hp).trans (hv.src p hp).symm))
    · change _ = (w.cut (x.val - y.val)).val
      rw [map_sub, w.tr_sub hu.reg hv.reg w.left, hu.init, hv.init]
      rfl
    · filter_upwards [w.aeD, Lp.coeFn_sub z z', eu, ev] with p hp a b c
      rw [a, Pi.sub_apply, b, c, j_sub hu.reg hv.reg hp]
  · refine dense_fast.mono (fun x hx => ?_)
    obtain ⟨u, hu⟩ := w.run w.valid hx
    exact ⟨_, u, hu, lift_ae w.comp (w.jet_cont hu.reg)⟩
  · positivity
  · rintro x z ⟨u, hu, e⟩
    have r : w.res u =ᵐ[μ w.D] 0 := w.aeD.mono hu.src
    have bd := le_trans (le_add_of_nonneg_left (HScale.norm_nonneg ..)) (h hu.reg)
    rw [hu.init, norm2_congr_ae r, norm2_zero, add_zero] at bd
    rw [norm_H, norm2_congr_ae e, mul_assoc]
    exact bd.trans (mul_le_mul_of_nonneg_left (w.cut.le_opNorm _) hC.le)

/-- State to jet on the free wave. -/
def watch := w.can_watch.choose

lemma watches {x} (hu : w.Free x u) : w.watch x =ᵐ[μ w.D] j u := by
  have e := lift_ae w.comp (w.jet_cont hu.reg)
  rw [watch, w.can_watch.choose_spec ⟨u, hu, e⟩]
  exact e

lemma can_send :
    ∃ L : H w.D (V ι) →L[ℝ] E ι, ∀ {f y},
      (∃ u, w.Reg u ∧ w.tr u w.a = 0 ∧ (f : H w.D (V ι)) =ᵐ[μ w.D] w.res u ∧
        w.tr u w.b = (y : E ι).val.val) → L f = y := by
  obtain ⟨C, hC, h⟩ := w.energy
  apply extend_rel (C := C)
  · rintro f g y z ⟨u, hu, iu, eu, t⟩ ⟨v, hv, iv, ev, t'⟩
    refine ⟨u-v, reg_sub hu hv, ?_, ?_, ?_⟩
    · rw [w.tr_sub hu hv w.left, iu, iv, sub_self]
    · filter_upwards [w.aeD, Lp.coeFn_sub f g, eu, ev] with p hp a b c
      rw [a, Pi.sub_apply, b, c, src_sub hu hv hp]
    · rw [w.tr_sub hu hv w.right, t, t']; rfl
  · have d : Dense (lift w.D '' {p : X 4 → V ι | Test (interior w.D) p}) :=
      fun f => test_closure w.comp isOpen_interior f (w.deep.mono fun _ hx h => (h hx).elim)
    refine d.mono ?_
    rintro _ ⟨p, (hp : Test _ p), rfl⟩
    obtain ⟨u, hu, iu, eq⟩ := w.forced (hp.mono interior_subset)
    obtain ⟨y, t⟩ := w.trace_exists hu w.right
    exact ⟨y, u, hu, iu, (lift_ae w.comp hp.smooth.continuous.continuousOn).trans
      (w.aeD.mono fun _ hx => (eq hx).symm), t⟩
  · exact hC.le
  · rintro f y ⟨u, hu, i, e, t⟩
    have bd := le_trans (le_add_of_nonneg_right (norm2_nonneg ..)) (h hu)
    rw [t, i, HScale.norm_zero, zero_add] at bd
    rw [norm_H, norm2_congr_ae e]
    exact bd

/-- Driver to final state on the free wave. -/
def send := w.can_send.choose

lemma sends (hu : w.Reg u) (i : w.tr u w.a = 0) {f : H w.D (V ι)}
    (e : f =ᵐ[μ w.D] w.res u) :
    w.tr u w.b = (w.send f).val.val := by
  obtain ⟨y, t⟩ := w.trace_exists hu w.right
  rw [send, w.can_send.choose_spec ⟨u, hu, i, e, t⟩]
  exact t

/-! ### Causality -/

lemma zero_reg : w.Reg 0 := ⟨fun _ _ => CAt.const _, fun _ _ _ => rfl⟩

lemma tr_zero {t} (ht : t ∈ Icc w.a w.b) : w.tr 0 t = 0 := by
  simpa using w.zero_reg.trace_sub w.zero_reg w.dom w.lt ht

private lemma valid_to {t} (ha : w.a < t) (hb : t ≤ w.b) :
    (free w.L).CylValid (200 : ℕ) w.bc w.Ω w.a t := by
  have sub (s) : cyl s w.a t ⊆ cyl s w.a w.b :=
    fun _ h => ⟨⟨h.1.1, h.1.2.trans hb⟩, h.2⟩
  refine ⟨⟨fun _ hx => w.valid.eqnCD _ (sub _ hx), fun _ hx => w.valid.good _ (sub _ hx),
    fun _ hf => (List.not_mem_nil hf).elim⟩, w.dom, ha, ?_, fun _ _ hf =>
      (List.not_mem_nil hf).elim⟩
  intro x hx
  obtain ⟨f, hf, hb, hd⟩ := w.valid.barrier x (sub _ hx)
  exact ⟨_, hf, hb.filter_mono (nhdsWithin_mono x (sub _)), hd⟩

lemma zero_before (hu : w.Reg u) (he : w.tr u w.a = 0) (t : ℝ)
    (hf : ∀ x ∈ w.D, x 0 ≤ t → w.res u x = 0)
    {x : X 4} (hx : x ∈ w.D) (ht : x 0 ≤ t) :
    u x = 0 ∧ pd 0 u x = 0 := by
  have e : w.tr u (x 0) = 0 := by
    rcases hx.1.1.lt_or_eq with ha|ha
    · have sub (s) : cyl s w.a (x 0) ⊆ cyl s w.a w.b :=
        fun _ h => ⟨⟨h.1.1, h.1.2.trans hx.1.2⟩, h.2⟩
      have sol : ClassicalSol w.res 2 w.bc w.Ω w.a (x 0) u :=
        ⟨fun _ hy => hu.smooth _ (sub _ hy), fun h _ hy => hu.supported h _ (sub _ hy),
          fun _ hy => hf _ (sub _ hy) (hy.1.2.trans ht)⟩
      have hx' := w.dom.cutOp_val w.bc (0 : S ι)
      rw [map_zero] at hx'
      have h := (w.valid_to ha hx.1.2).trace_end le_rfl sol (x := 0) (he.trans hx')
      rw [map_zero] at h
      exact h
    · rw [←ha]
      exact he
  have eq := (hu.trace_eq_iff w.dom w.lt hx.1 w.zero_reg hx.1).mp
    (e.trans (w.tr_zero hx.1).symm)
  have c : X.cons (x 0) x.tail = x := Fin.cons_self_tail x
  have z : pd 0 (0 : X 4 → V ι) x = 0 := pd_const _ _
  exact ⟨by simpa [slice, c] using eq.1 hx.2,
    by simpa [slice, c, z] using eq.2 hx.2⟩

/-! ## Reproduction by time cutoff -/

section Comm
open ContinuousLinearMap

variable {g : ℝ → ℝ}

private def low (a : Coeff ι) : J ι →L[ℝ] V ι :=
  ContinuousLinearMap.pi (fun i =>
    ∑ j, a.low (some 0) i j • (proj j : V ι →L[ℝ] ℝ).comp (proj none : J ι →L[ℝ] V ι))

private lemma low_eq (a : Coeff ι) (z : J ι) :
    low a z = fun i => ∑ j, a.low (some 0) i j • z none j := by
  funext i
  simp [low, sum_apply]

/-- Wave commutator with a scalar function of time. -/
private def comm (g : ℝ → ℝ) (x : X 4) : J ι →L[ℝ] V ι :=
  deriv (deriv g) (x 0) • proj none +
    deriv g (x 0) • ((2 : ℝ) • proj (some 0) -
      ((∑ m, (2 * (w.L x).p.d m) • proj (some m.succ)) + low (w.L x)))

private lemma comm_cont (h : ContDiff ℝ 2 g) : ContinuousOn (w.comm g) w.D := by
  have d : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (h.of_le (by decide))
  have d₁ := d.continuous.comp (continuous_apply 0 : Continuous (fun x : X 4 => x 0))
  have d₂ := (d.continuous_deriv le_rfl).comp
    (continuous_apply 0 : Continuous (fun x : X 4 => x 0))
  have hl : ContinuousOn w.L w.D := w.valid.eqnCD.continuousOn
  rw [continuousOn_clm_apply]
  intro z
  simp only [comm, smul_apply, add_apply, sub_apply, sum_apply, low_eq,
    Coeff.low, Coeff.p, WP.d]
  refine (d₂.continuousOn.smul continuousOn_const).add
    (d₁.continuousOn.smul (continuousOn_const.sub (ContinuousOn.add ?_ ?_)))
  · exact continuousOn_finsetSum _ (fun m _ =>
      (continuousOn_const.mul (continuousOn_pi.mp hl.fst.snd m)).smul continuousOn_const)
  · refine continuousOn_pi.mpr fun i => continuousOn_finsetSum _ (fun j _ => ?_)
    exact (continuousOn_pi.mp
      (continuousOn_pi.mp (continuousOn_pi.mp hl.snd _) i) j).smul continuousOn_const

private lemma commute {x : X 4} (h : ContDiff ℝ 2 g) (hu : CAt 2 u x) :
    w.res (fun y => g (y 0) • u y) x =
      g (x 0) • w.res u x + w.comm g x (j u x) := by
  simp only [res, free_resid, comm, smul_apply, add_apply, sub_apply, sum_apply,
    low_eq, proj_apply, j, jet_pd, jet_none]
  exact (w.L x).timed h.contDiffAt hu

private lemma comm_zero {x : X 4} {c : ℝ} (h : g =ᶠ[𝓝 (x 0)] fun _ => c) (z : J ι) :
    w.comm g x z = 0 := by
  simp [comm, h.deriv_eq, h.deriv.deriv_eq]

end Comm

/-- Trace depends only on the germ at each slice point. -/
lemma tr_congr {t} (h : ∀ x : X 4, x 0 = t → u =ᶠ[𝓝 x] v) :
    w.tr u t = w.tr v t := by
  have e : slice u t = slice v t := funext fun y =>
    (h (X.cons t y) rfl).eq_of_nhds
  have e' : slice (pd 0 u) t = slice (pd 0 v) t := funext fun y =>
    pd_congr _ (h (X.cons t y) rfl)
  rw [tr, cylTrace, e, e']
  rfl

private lemma ramp (r s : ℝ) (h : r < s) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
      (∀ t ≤ r, g =ᶠ[𝓝 t] fun _ => 0) ∧ (∀ t ≥ s, g =ᶠ[𝓝 t] fun _ => 1) := by
  obtain ⟨_, hr, hs, ho, _⟩ := cutoff_closed (K := Ici s) (U := Ioi r)
    isClosed_Ici isOpen_Ioi (fun _ hx => h.trans_le hx)
  exact ⟨_, hr.of_le (by decide), fun x hx => notMem_tsupport_iff_eventuallyEq.mp
      (fun m => hx.not_gt (hs m)), ho⟩

/-- Reproduce the return map with forcing, localized in space like
the homogeneous solution and in time to an arbitrary window. -/
lemma reproduce {r s} (har : w.a ≤ r) (h : r < s) (hsb : s ≤ w.b)
    (x : E ι) :
    ∃ f, w.send f = w.U x ∧
      ∀ᵐ p ∂μ w.D, (p 0 ∉ Ioo r s ∨ w.watch x p = 0) → f p = 0 := by
  obtain ⟨g, hg, h₀, h₁⟩ := ramp r s h
  have c := contDiff_apply ℝ ℝ (0 : Fin 4) (n := 2)
  obtain ⟨L, hL⟩ := multiplier w.comp (w.comm_cont hg)
  refine ⟨L (w.watch x), ?_, ?_⟩
  · refine dense_fast.induction
      (P := fun x => w.send (L (w.watch x)) = w.U x) ?_
      (isClosed_eq (by fun_prop) w.U.continuous) x
    intro y hy
    obtain ⟨u, hu⟩ := w.run w.valid hy
    have p : w.tr (fun z => g (z 0) • u z) w.b =
        (w.send (L (w.watch y))).val.val := by
      refine w.sends (u := fun z => g (z 0) • u z)
        ⟨fun z hz => (hg.comp c).contDiffAt.smul (hu.reg.smooth z hz), ?_⟩ ?_ ?_
      · intro hc z hz
        rw [hu.reg.supported hc _ hz, smul_zero]
      · refine (w.tr_congr ?_).trans (w.tr_zero w.left)
        intro z hz
        filter_upwards [c.continuous.continuousAt.eventually (h₀ _ (hz.trans_le har))] with q hq
        change _ = 0
        rw [hq, zero_smul]
      · filter_upwards [hL (w.watch y), w.watches hu, w.aeD] with z hl hj hz
        have hz' : w.res u z = 0 := hu.src _ hz
        rw [hl, hj, w.commute hg (hu.reg.smooth z hz), hz', smul_zero, zero_add]
    refine Subtype.ext (HScale.Space.ext (p.symm.trans ((w.tr_congr ?_).trans (w.free_last hu))))
    intro z hz
    filter_upwards [c.continuous.continuousAt.eventually (h₁ _ (hsb.trans_eq hz.symm))] with q hq
    rw [hq, one_smul]
  · filter_upwards [hL (w.watch x)] with p hp hz
    rw [hp]
    rcases hz with hz|hz
    · rcases lt_or_ge r (p 0) with ht|ht
      · exact w.comm_zero (h₁ (p 0) (le_of_not_gt fun hl => hz ⟨ht, hl⟩)) _
      · exact w.comm_zero (h₀ (p 0) ht) _
    · rw [hz, map_zero]

end Stage

/-! ## Readings -/

def dotJ : J ι →L[ℝ] J ι →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ (fun z y => ∑ k, z k ⬝ᵥ y k)
    (fun _ _ _ => by simp only [Pi.add_apply, add_dotProduct, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_dotProduct, Finset.smul_sum])
    (fun _ _ _ => by simp only [Pi.add_apply, dotProduct_add, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, dotProduct_smul, Finset.smul_sum]))

lemma dotJ_eq (z y : J ι) : dotJ z y = ∑ k, dotCLM ι (z k) (y k) := rfl

lemma dotJ_pos (z : J ι) (hz : z ≠ 0) : 0 < dotJ z z := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  change 0 < ∑ k, ∑ i, z k i * z k i
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    ⟨k, Finset.mem_univ k, ?_⟩
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Read an arbitrary profile. -/
def read (f : X 4 → J ι) (u : X 4 → V ι) : ℝ :=
  ∫ x, dotJ (f x) (j u x)

lemma read_congr {f : X 4 → J ι} {u v : X 4 → V ι}
    (h : ∀ x ∈ tsupport f, u =ᶠ[𝓝 x] v) : read f u = read f v := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  change dotJ (f x) (j u x) = dotJ (f x) (j v x)
  by_cases hx : x ∈ tsupport f
  · refine congrArg _ (funext fun k => ?_)
    cases k with
    | none => exact (h x hx).eq_of_nhds
    | some i =>
      simp only [j, jet_pd]
      exact pd_congr _ (h x hx)
  · rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
    rfl

lemma read_zero (f : X 4 → J ι) : read f 0 = 0 := by
  have e (x) : j (ι := ι) 0 x = 0 := by
    funext k
    cases k with
    | none => rfl
    | some i =>
      rw [j, jet_pd]
      exact pd_const _ _
  simp [read, e]

/-- Smooth tests on the first jet only read the displacement. -/
lemma transfer {U : Set (X 4)} {f : X 4 → J ι} (h : Test U f) :
    ∃ φ, Test U φ ∧ ∀ u : X 4 → V ι, COn 1 u U →
      read f u = ∫ x, dotCLM ι (φ x) (u x) := by
  let F (k) x := f x k
  have t (k) : Test U (F k) := h.clm (.proj k)
  let G i := pd i (F (some i))
  have g (i) : Test U (G i) := (t _).pd i
  refine ⟨_, (t none).sub (Weak.Test.sum (s := Finset.univ) (fun i _ => g i)), fun u hu => ?_⟩
  simp only [read, dotJ_eq, Fintype.sum_option, j, jet_pd, jet_none,
    Pi.sub_apply, Finset.sum_apply, map_sub, map_sum, sub_apply, sum_apply]
  exact by_parts_sum volume (dotCLM ι) (fun x => dotCLM ι (F none x) (u x))
    (f := fun i => F (some i)) (g := fun _ => u)
    (fun i => (t (some i)).compact) (fun _ => inter_subset_left)
    (fun _ _ _ => CAt.lower (t _).smooth.contDiffAt le_top)
    (fun _ x hx => hu x ((t _).supp hx))

namespace Stage
variable (w : Stage ι)

abbrev pair := (dotJ (ι := ι)).lpPairing (μ w.D) 2 2

def observe (f : X 4 → J ι) : E ι →L[ℝ] ℝ :=
  (w.pair (lift w.D f)).comp w.watch

lemma observes {f : X 4 → J ι} (hf : ContinuousOn f w.D) (hs : tsupport f ⊆ w.D)
    {x u} (hu : w.Free x u) :
    w.observe f x = read f u := by
  rw [observe, ContinuousLinearMap.comp_apply, pair, ContinuousLinearMap.lpPairing_eq_integral,
    read]
  calc
    _ = ∫ x, dotJ (f x) (j u x) ∂μ w.D := by
      refine integral_congr_ae ?_
      filter_upwards [lift_ae w.comp hf, w.watches hu] with x hx hx'
      rw [hx, hx']
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), map_zero]; rfl)

variable {α β : Type}

/-- Sensors located in an open set U. Their readings should be rich enough
to detect the displacement on U: this may involve an L² closure in the
sensor slot, and integration by parts (equal readings instead of equal sensors). -/
structure Sensors (U : Set (X 4)) (sensor : α → X 4 → J ι) : Prop where
  cont : ∀ s, ContinuousOn (sensor s) w.D
  ts : ∀ s, tsupport (sensor s) ⊆ U
  rich : ∀ φ : X 4 → V ι, Test U φ →
    ∃ f, ContinuousOn f w.D ∧ tsupport f ⊆ U ∧
      lift w.D f ∈ closure (range fun s => lift w.D (sensor s)) ∧
      ∀ u : X 4 → V ι, COn 1 u U →
        read f u = ∫ x, dotCLM ι (φ x) (u x)

/-- Actuators located in U, reaching all smooth test forcings up to closure. -/
structure Acts (U : Set (X 4)) (act : β → X 4 → V ι) : Prop where
  cont : ∀ s, ContinuousOn (act s) w.D
  ts : ∀ s, tsupport (act s) ⊆ U
  rich : ∀ φ, Test U φ → lift w.D φ ∈ closure (range fun s => lift w.D (act s))

variable {w} {U : Set (X 4)}

lemma Sensors.detect {sensor : α → X 4 → J ι} (hs : w.Sensors U sensor)
    (ho : IsOpen U) (hu : U ⊆ w.D)
    (x : E ι) (hx : ∀ s, w.observe (sensor s) x = 0) :
    ∀ᵐ p ∂μ w.D, p ∈ U → w.watch x p = 0 := by
  refine test_ae dotJ_pos w.comp ho _ ?_
  intro f hf
  obtain ⟨φ, hφ, e⟩ := transfer hf
  obtain ⟨g, hg, ht, hc, e'⟩ := hs.rich φ hφ
  have eq y : w.observe f y = w.observe g y := by
    refine dense_fast.induction (P := fun y => w.observe f y = w.observe g y)
      ?_ (isClosed_eq (w.observe f).continuous (w.observe g).continuous) y
    intro z hz
    obtain ⟨v, hv⟩ := w.run w.valid hz
    have reg : COn 1 v U := fun _ h => (hv.reg.smooth _ (hu h)).lower (by decide)
    rw [w.observes hf.smooth.continuous.continuousOn (hf.supp.trans hu) hv, w.observes hg
      (ht.trans hu) hv, e _ reg, e' _ reg]
  let L := w.pair.flip (w.watch x)
  refine (eq x).trans ?_
  exact closure_minimal (by rintro _ ⟨s, rfl⟩; exact hx s)
    (isClosed_eq L.continuous (continuous_const (y := 0))) hc

lemma Acts.reaches {act : β → X 4 → V ι} (hs : w.Acts U act)
    (ho : IsOpen U) (v : H w.D (V ι)) (hv : ∀ᵐ x ∂μ w.D, x ∉ U → v x = 0) :
    v ∈ closure (range fun s => lift w.D (act s)) :=
  closure_minimal (by rintro _ ⟨f, hf, rfl⟩; exact hs.rich f hf) isClosed_closure
    (test_closure w.comp ho v hv)

/-! ## Superposition and monodromy -/

variable (w)

/-- A good zone. Together with the bad zone, covers a whole time window up to null sets. -/
structure Room (w : Stage ι) (bad good : Set (X 4)) : Prop where
  op : IsOpen good
  sub : good ⊆ w.D
  cover : ∃ r s, w.a ≤ r ∧ r < s ∧ s ≤ w.b ∧
    ∀ᵐ p ∂μ w.D, p 0 ∈ Ioo r s → p ∈ bad ∨ p ∈ good

/-- Delayed channels restricted to good zones at either end. -/
structure Layout (sensor : α → X 4 → J ι) (act : β → X 4 → V ι)
    (bad early late : Set (X 4)) : Prop where
  fst : w.Room bad early
  snd : w.Room bad late
  split : ∃ r, (∀ x ∈ early, x 0 < r) ∧ ∀ x ∈ late, r < x 0
  sensor_ok : w.Sensors early sensor
  act_ok : w.Acts late act

abbrev Mix (α β : Type) := List (α × β × ℝ)

/-- Generic feedback sum of readings times actuators. -/
def blend {F : Type} [AddCommMonoid F] [Module ℝ F] (cs : Mix α β)
    (s : α → ℝ) (a : β → F) : F :=
  (cs.map fun p => (p.2.2 * s p.1) • a p.2.1).sum

def loadForce (sensor : α → X 4 → J ι) (act : β → X 4 → V ι)
    (cs : Mix α β) (u : X 4 → V ι) (x : X 4) : V ι :=
  blend cs (fun s => read (sensor s) u) (fun t => act t x)

/-- Meaning of installing channels; at the operator level so we also cover
more complicated compilations of the wave equation with feedback. -/
structure Installs (sensor : α → X 4 → J ι) (act : β → X 4 → V ι)
    (cs : Mix α β) (B : LinearBlock ι) : Prop where
  valid : B.CylValid (200 : ℕ) w.bc w.Ω w.a w.b
  eqn : ∀ u, COn 2 u w.D → ∀ x ∈ w.D,
    B.resid u x = w.res u x - loadForce sensor act cs u x

def Gains (sensor : α → X 4 → J ι) (act : β → X 4 → V ι)
    (cs : Mix α β) : Prop :=
  ∀ B, w.Installs sensor act cs B → B.Stable 1 w.bc w.Ω w.a w.b

def drive (a : X 4 → V ι) : E ι :=
  w.send (lift w.D a)

variable {w} {sensor : α → X 4 → J ι} {act : β → X 4 → V ι}
  {cs : Mix α β}

lemma blend_nil {F : Type} [AddCommMonoid F] [Module ℝ F] (s : α → ℝ) (a : β → F) :
    blend [] s a = 0 := rfl

lemma blend_cons {F : Type} [AddCommMonoid F] [Module ℝ F] (p : α × β × ℝ)
    (cs : Mix α β) (s : α → ℝ) (a : β → F) :
    blend (p :: cs) s a = (p.2.2 * s p.1) • a p.2.1 + blend cs s a := by simp [blend]

lemma map_blend {F G : Type} [AddCommMonoid F] [Module ℝ F]
    [AddCommMonoid G] [Module ℝ G] {M : Type} [FunLike M F G] [LinearMapClass M ℝ F G]
    (L : M) (cs : Mix α β) (s : α → ℝ) (a : β → F) :
    L (blend cs s a) = blend cs s (fun t => L (a t)) := by
  induction cs <;> simp_all only [blend_nil, blend_cons, map_zero, map_add, map_smul]

lemma blend_zero {F : Type} [AddCommMonoid F] [Module ℝ F] (cs : Mix α β) (s : α → ℝ)
    {a : β → F} (ha : ∀ t, a t = 0) : blend cs s a = 0 := by
  induction cs <;> simp_all only [blend_nil, blend_cons, smul_zero, add_zero]

variable {bad early late : Set (X 4)}

private lemma Acts.blend_ae (h : w.Acts late act) (cs : Mix α β) (l : α → ℝ) :
    (blend cs l (fun t => lift w.D (act t)) : H w.D (V ι)) =ᵐ[μ w.D]
      fun x => blend cs l (fun t => act t x) := by
  induction cs with
  | nil =>
    simp only [blend_nil]
    exact Lp.coeFn_zero ..
  | cons p cs ih =>
    simp only [blend_cons]
    refine (Lp.coeFn_add ..).trans ?_
    filter_upwards [Lp.coeFn_smul (p.2.2 * l p.1) (lift w.D (act p.2.1)), ih,
      lift_ae w.comp (h.cont p.2.1)] with x hx hx' hx''
    rw [Pi.add_apply, hx, hx', Pi.smul_apply, hx'']

/-- Real return on a common dense domain. Compare installed and free runs
on matched data: the difference has zero data and its driver is the blend.
Causality computes the readings from the free run. -/
lemma Installs.fast {B} (hB : w.Installs sensor act cs B)
    (h : w.Layout sensor act bad early late) {x} (hx : Fast x) :
    B.mono 1 w.bc w.Ω w.a w.b x.val =
      (w.U x + blend cs (fun s => w.observe (sensor s) x) (fun t => w.drive (act t))).val := by
  obtain ⟨u, hu⟩ := w.run hB.valid hx
  obtain ⟨v, hv⟩ := w.run w.valid hx
  have reg := reg_sub hu.reg hv.reg
  have i : w.tr (u-v) w.a = 0 := by rw [w.tr_sub hu.reg hv.reg w.left, hu.init, hv.init, sub_self]
  have src : EqOn (w.res (u-v)) (loadForce sensor act cs u) w.D := by
    intro p hp
    have z : w.res v p = 0 := hv.src p hp
    rw [src_sub hu.reg hv.reg hp, z, sub_zero]
    exact sub_eq_zero.mp ((hB.eqn u hu.reg.smooth p hp).symm.trans (hu.src p hp))
  have readings : (fun s => w.observe (sensor s) x) = (fun s => read (sensor s) u) := by
    obtain ⟨r, hr, hl⟩ := h.split
    have z p (hp : p ∈ w.D) (ht : p 0 ≤ r) : w.res (u-v) p = 0 :=
      (src hp).trans (blend_zero _ _ fun t => image_eq_zero_of_notMem_tsupport
        (fun m => ht.not_gt (hl _ (h.act_ok.ts t m))))
    funext s
    refine (w.observes (h.sensor_ok.cont s) ((h.sensor_ok.ts s).trans h.fst.sub) hv).trans ?_
    refine (read_congr ?_).symm
    intro p hp
    filter_upwards [h.fst.op.mem_nhds (h.sensor_ok.ts s hp)] with y hy
    exact sub_eq_zero.mp (w.zero_before reg i r z (h.fst.sub hy) (hr _ hy).le).1
  have endeq := w.sends reg i ((h.act_ok.blend_ae cs (fun s => read (sensor s) u)).trans
    (w.aeD.mono fun _ hp => (src hp).symm))
  rw [map_blend, w.tr_sub hu.reg hv.reg w.right, w.last hB.valid hu, w.free_last hv] at endeq
  rw [readings]
  exact HScale.Space.ext (sub_eq_iff_eq_add'.mp endeq)

/-! ## The real test for the feedback criteria

* Projector and invertibility on real states.
* `RealTest.Criterion`: real form of the Wave spectral criteria.
* `Layout.gains`: if it holds for our delayed feedback, the chosen
  gains work for any installation.
-/

/-- Unstable spectral projection on real states. Here unstable includes
the unit circle and refers to forward iteration. -/
def P (q : QuasiCompact w.A 1) : E ι →L[ℝ] E ι :=
  Reality.restrict _ _ _ (q.left.conj _ w.A_bar)

section Projector
variable (q : QuasiCompact w.A 1)

lemma coe_P (x : E ι) : (P q x).val = outerProj w.A 1 x.val := rfl

lemma PP (x : E ι) : P q (P q x) = P q x :=
  Subtype.ext (DFunLike.congr_fun q.left.idempotent x.val)

lemma predecessor (x : E ι) : ∃ y, w.U (P q y) = P q x := by
  let y := Reality.restrict _ _ _ (q.left.conj_outerInv _ w.A_bar) x
  have e : P q y = y := Subtype.ext (DFunLike.congr_fun q.left.proj_outerInv x.val)
  exact ⟨y, (congrArg _ e).trans (Subtype.ext (DFunLike.congr_fun q.left.mul_outerInv x.val))⟩

lemma ancestor (n : ℕ) (x : E ι) : ∃ y, w.U^[n] y = P q x := by
  induction n generalizing x with
  | zero => exact ⟨P q x, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := predecessor q x
    obtain ⟨y, hy⟩ := ih z
    exact ⟨y, by rw [Function.iterate_succ_apply', hy, hz]⟩

lemma kernel {x} (h : P q (w.U x) = 0) : P q x = 0 := by
  let M := outerInv w.A 1
  have e : M ((P q (w.U x)).val) = (P q x).val :=
    (DFunLike.congr_fun q.left.outerInv_proj _).trans (DFunLike.congr_fun q.left.outerInv_mul _)
  exact Subtype.ext (by rw [←e, h, ZeroMemClass.coe_zero, map_zero])

lemma P_nil {n : ℕ} {x} (h : w.U^[n] x = 0) : P q x = 0 := by
  induction n generalizing x with
  | zero =>
    change x = 0 at h
    rw [h, map_zero]
  | succ n ih => exact kernel q (ih (x := w.U x) h)

end Projector

namespace RealTest

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {C : Reality G}

private lemma real_induction (C : Reality G) {p : G → Prop} (x : G)
    (h : ∀ u v : C.real, p (u.val + Complex.I • v.val)) : p x := by
  rw [← C.re_add_I_im x]
  exact h _ _

private def extL (l : C.real →L[ℝ] ℝ) : G →L[ℂ] ℂ :=
  StrongDual.extendRCLike (l.comp C.re)

private lemma extL_real (l : C.real →L[ℝ] ℝ) (x : C.real) :
    extL l x.val = l x := by
  have hz : C.re (Complex.I • x.val) = 0 := by
    apply Subtype.ext
    rw [Reality.coe_re, map_smulₛₗ, C.mem_real.mp x.property, Complex.conj_I]
    simp
  change (l (C.re x.val) : ℂ) - Complex.I * l (C.re (Complex.I • x.val)) = _
  simp [hz]

private lemma extL_bar (l : C.real →L[ℝ] ℝ) (x : G) :
    extL l (C.conj x) = star (extL l x) := by
  induction x using real_induction C with
  | _ u v =>
    rw [map_add, map_smulₛₗ, C.mem_real.mp u.property, C.mem_real.mp v.property]
    simp [extL_real]

private lemma extL_sep (l : C.real →L[ℝ] ℝ) {u v : C.real}
    (h : extL l (u.val + Complex.I • v.val) = 0) : l u = 0 ∧ l v = 0 := by
  rw [map_add, map_smul, extL_real, extL_real] at h
  exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

/-- Complex feedback sum. -/
private def kick (l : α → C.real →L[ℝ] ℝ) (v : β → C.real) (cs : Mix α β) :
    G →L[ℂ] G :=
  (cs.map (fun (s, t, c) => c • (extL (l s)).smulRight (v t).val)).sum

private lemma kick_real (l : α → C.real →L[ℝ] ℝ) (v : β → C.real)
    (cs : Mix α β) (x : C.real) :
    kick l v cs x.val = (blend cs (fun s => l s x) v).val := by
  unfold kick
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    rw [List.map_cons, List.sum_cons, blend_cons, add_apply, ih]
    simp [extL_real, smul_smul]

/-- The two control tests on the real space. P is the unstable projection.
Either

* the measurements separate all states modulo the stable subspace,
  and actuators are complete modulo the stable subspace; or
* they separate the unstable subspace and actuator closure contains that subspace. -/
def Criterion (proj : C.real → C.real) (l : α → C.real →L[ℝ] ℝ) (v : β → C.real) : Prop :=
  ((∀ x, (∀ s, l s x = 0) → proj x = 0) ∧
    ∀ x, proj x ∈ closure (range fun t => proj (v t))) ∨
  ((∀ x, (∀ s, l s (proj x) = 0) → proj x = 0) ∧
    ∀ x, proj x ∈ closure (range v))

/-- Real criterion for stability. Also incorporates
the (dense) real-space test for the monodromy correction. -/
lemma stabilize [CompleteSpace G] {M : G →L[ℂ] G} (q : QuasiCompact M 1) (r : DualSurj G)
    (hM : ∀ x, M (C.conj x) = C.conj (M x))
    (p : C.real → C.real) (hp : ∀ x, outerProj M 1 x.val = (p x).val)
    {l : α → C.real →L[ℝ] ℝ} {v : β → C.real}
    (h : Criterion p l v) {D : Set C.real} (hD : Dense D) :
    ∃ cs, ∀ Y : G →L[ℂ] G,
      (∀ x ∈ D, Y x.val = M x.val + (blend cs (fun s => l s x) v).val) →
      IsStable Y := by
  suffices hs : ∃ cs, IsStable (M + kick l v cs) by
    obtain ⟨cs, hs⟩ := hs
    refine ⟨cs, fun Y hY => ?_⟩
    let Z := M + kick l v cs
    have e (x : C.real) : Y x.val = Z x.val := by
      refine hD.induction (P := fun x => Y x.val = Z x.val) ?_
        (isClosed_eq (Y.continuous.comp continuous_subtype_val)
          (Z.continuous.comp continuous_subtype_val)) x
      intro x hx
      rw [hY x hx, show Z = _ from rfl, add_apply, kick_real]
    have eq : Y = Z := by
      refine ContinuousLinearMap.ext (fun x => ?_)
      induction x using real_induction C
      rw [map_add, map_smul, e, e, map_add, map_smul]
    rw [eq]
    exact hs
  -- Real approximation suffices for the complex dual test.
  have dual {a : β → C.real} (ha : ∀ x, p x ∈ closure (range a)) (f : G →L[ℂ] ℂ)
      (hf : ∀ t, f (a t).val = 0) (x : G) : f (outerProj M 1 x) = 0 := by
    have hc : IsClosed {u : C.real | f u.val = 0} :=
      isClosed_eq (f.continuous.comp continuous_subtype_val) continuous_const
    have e (u) : f (p u).val = 0 :=
      closure_minimal (by rintro _ ⟨t, rfl⟩; exact hf t) hc (ha u)
    induction x using real_induction C
    rw [map_add, map_smul, map_add, map_smul, hp, hp, e, e, smul_zero, add_zero]
  -- Likewise for separation (z = identity or p).
  have sep {z : C.real → C.real} (hz : ∀ x, (∀ s, l s (z x) = 0) → p x = 0)
      (x y) (h : ∀ s, extL (l s) ((z x).val + Complex.I • (z y).val) = 0) :
      (p x).val + Complex.I • (p y).val = 0 := by
    rw [hz x (fun s => (extL_sep _ (h s)).1), hz y (fun s => (extL_sep _ (h s)).2)]
    simp
  let L s := extL (l s)
  let V t := (v t).val
  have hl (s x) : L s (C.conj x) = star (L s x) := extL_bar _ _
  have hv (t) : C.conj (V t) = V t := (v t).property
  rcases h with ⟨hs, ha⟩ | ⟨hs, ha⟩
  · refine q.stabilize_sensors r C hM L V hl hv ?_ ?_
    · intro x
      induction x using real_induction C
      rw [map_add, map_smul, hp, hp]
      exact sep (z := id) hs _ _
    · exact fun f hf => dual ha f (fun t => (congrArg f (hp (v t)).symm).trans (hf t))
  · refine q.stabilize_actuators C hM L V hl hv ?_ (dual ha)
    intro x
    induction x using real_induction C
    rw [map_add, map_smul, hp, hp]
    exact sep hs _ _

end RealTest

lemma Layout.gains (h : w.Layout sensor act bad early late) (q : QuasiCompact w.A 1)
    (c : RealTest.Criterion (P q) (fun s => w.observe (sensor s)) (fun t => w.drive (act t))) :
    ∃ cs, w.Gains sensor act cs := by
  obtain ⟨cs, r⟩ := RealTest.stabilize q dualSurj_hilbert w.A_bar (P q)
    (fun _ => (coe_P q _).symm) c dense_fast
  exact ⟨cs, fun B hB => r _ (fun _ hx => hB.fast h hx)⟩

/-! ## Two-zone argument -/

/-- Forcing localized further than the free solution, and in a given zone. -/
def Spot (w : Stage ι) (Z : Set (X 4)) (x : E ι) (f : H w.D (V ι)) : Prop :=
  ∀ᵐ p ∂μ w.D, (p ∉ Z ∨ w.watch x p = 0) → f p = 0

lemma Room.play (h : w.Room bad U) (x : E ι) :
    ∃ b g, w.Spot bad x b ∧ w.Spot U x g ∧ w.U x = w.send b + w.send g := by
  obtain ⟨_, _, hr, hrs, hs, c⟩ := h.cover
  obtain ⟨f, hf, z⟩ := w.reproduce hr hrs hs x
  obtain ⟨g, e⟩ := exists_restrict h.op.measurableSet f
  refine ⟨f-g, g, ?_, ?_, by rw [← map_add, sub_add_cancel, hf]⟩
  · filter_upwards [Lp.coeFn_sub f g, e, c, z] with p hs e c z hz
    rw [hs, Pi.sub_apply, e]
    by_cases u : p ∈ U
    · rw [indicator_of_mem u, sub_self]
    rw [indicator_of_notMem u, sub_zero]
    exact z (hz.imp_left (fun b h => (c h).elim b u))
  · filter_upwards [e, z] with p e z hz
    rw [e]
    by_cases u : p ∈ U
    · rw [indicator_of_mem u]
      exact z (.inr (hz.resolve_left (not_not.mpr u)))
    · rw [indicator_of_notMem u]

variable {x : E ι} {f : H w.D (V ι)}

lemma Spot.off (h : w.Spot U x f) :
    ∀ᵐ p ∂μ w.D, p ∉ U → f p = 0 :=
  h.mono fun _ h u => h (.inl u)

lemma Spot.zero (h : w.Spot U x f) (hx : ∀ᵐ p ∂μ w.D, p ∈ U → w.watch x p = 0) :
    w.send f = 0 := by
  refine (congrArg _ (show f = 0 from ?_)).trans (map_zero w.send)
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm)
  filter_upwards [h, hx] with p h hx
  exact h (imp_iff_not_or.mp hx)

namespace Layout
variable (h : w.Layout sensor act bad early late)
include h

lemma miss (hx : ∀ s, w.observe (sensor s) x = 0) :
    ∃ b, w.Spot bad x b ∧ w.U x = w.send b := by
  obtain ⟨b, g, hb, hg, e⟩ := h.fst.play x
  rw [hg.zero (h.sensor_ok.detect h.fst.op h.fst.sub x hx), add_zero] at e
  exact ⟨b, hb, e⟩

lemma aim (x : E ι) :
    ∃ b v, w.Spot bad x b ∧ w.U x = w.send b + v ∧
      v ∈ closure (range fun t => w.drive (act t)) := by
  obtain ⟨b, g, hb, hg, e⟩ := h.snd.play x
  refine ⟨b, _, hb, e, ?_⟩
  have := image_closure_subset_closure_image w.send.continuous
    ⟨_, h.act_ok.reaches h.snd.op g hg.off, rfl⟩
  rwa [← range_comp] at this

/-- Exterior: solutions from the unstable space vanish in the bad zone. -/
lemma gains_of_blind (q : QuasiCompact w.A 1)
    (blind : ∀ x, ∀ᵐ p ∂μ w.D, p ∈ bad → w.watch (P q x) p = 0) :
    ∃ cs, w.Gains sensor act cs := by
  refine h.gains q (.inr ⟨?_, ?_⟩)
  · intro x hx
    obtain ⟨_, hb, e⟩ := h.miss hx
    rw [← PP q x]
    exact kernel q (by rw [e, hb.zero (blind x), map_zero])
  · intro x
    obtain ⟨y, hy⟩ := predecessor q x
    obtain ⟨_, _, hb, e, hv⟩ := h.aim (P q y)
    rwa [← hy, e, hb.zero (blind y), zero_add]

/-- Interior: bad-zone forces can't affect the unstable space. -/
lemma gains_of_dead (q : QuasiCompact w.A 1) (ho : IsOpen bad)
    (dead : ∀ f, Test bad f → P q (w.drive f) = 0) :
    ∃ cs, w.Gains sensor act cs := by
  have z {x f} (hf : w.Spot bad x f) : P q (w.send f) = 0 :=
    closure_minimal (by rintro _ ⟨g, hg, rfl⟩; exact dead g hg)
      (isClosed_eq ((P q).continuous.comp w.send.continuous) (continuous_const (y := 0)))
      (test_closure w.comp ho f hf.off)
  refine h.gains q (.inl ⟨?_, ?_⟩)
  · intro x hx
    obtain ⟨_, hb, e⟩ := h.miss hx
    exact kernel q (by rw [e, z hb])
  · intro x
    obtain ⟨y, hy⟩ := predecessor q x
    obtain ⟨_, v, hb, e, hv⟩ := h.aim (P q y)
    rw [← PP q x, ← hy, e, map_add, z hb, zero_add]
    have := image_closure_subset_closure_image (P q).continuous ⟨v, hv, rfl⟩
    rwa [← range_comp] at this

end Layout
end Stage

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Phone
