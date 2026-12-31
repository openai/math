module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.RetardedGlass
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserPhaseFoundation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Paladin
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.CableAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.PatrolSlice
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Vault
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Measure
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Retarded

open scoped Names

open_stabilization_methods

/-!
# Retarded estimate on the exterior chamber

The low-level linear estimate for the two instances of
exterior continuation. See the retarded estimate paragraph of
Hn4.1, also Hn4.2, V.N4. We use single linearizations, not mean
linearizations, and an a priori estimate for any bounded ancient
wave rather than solvability at level one. The rim is implemented
here by a support condition in a chamber with a height function;
compare also Xo for outflow. The argument:

* Start at any aligned early time from zero, on any slab. Baseline
  response with a mild zeroth order term: solve in high regularity
  and use exponential decay bounds at level 1 (including the delay).
  Weight slightly less than the decay rate.
* Use the Laser phase theory: with actual zeroth order term, one still
  has uniform retarded bounds up to a power loss.
* Cut off very far in the past using the spacetime tools, to estimate
  any bounded ancient wave by its residual. Includes triviality in the
  homogeneous case.

We start with tools through the abstract cutoff argument (`ancient`),
then the application to a Deck (reducing to `Past`, then showing it).
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Phase (Coeff weight)
open Phase.Residual (Echo op)
open MeasureTheory _root_.Set _root_.Filter SmoothBranching.Ultra SmoothBranching.Gauge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
open scoped SmoothBranching.RealArith

/-!
# Exponential spacetime estimates

Tools to convert retarded bounds into exponentially weighted L² estimates.
We use fields continuous through closed cylinders (so measurability is
unproblematic), and one-dimensional convolution estimates proved via
differential inequalities.

* `weighted_response` is the baseline response when the solution operator has
  exponentially decaying energy bounds.
* `weighted_echo` is for a finite delay cost bounded by the L² norm of the field
  over a short time history. The exponent can be arbitrarily negative here.

The constants are uniform in slab length, crucial for cutoff arguments and
for solutions not assumed to have temporal periodicity.
-/

/-! ## Time integrals -/

def back (δ a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..t, Real.exp (δ * (s - t)) * h s

namespace back

variable {a b t : ℝ} {h : ℝ → ℝ} (δ : ℝ)

lemma factor (a h t) :
    back δ a h t = Real.exp (-δ * t) * ∫ s in a..t, Real.exp (δ * s) * h s := by
  rw [back, ← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc, ← Real.exp_add]
  congr 1
  funext s
  rw [show δ * (s - t) = -δ * t + δ * s by ring]

lemma initial (a h) : back δ a h a = 0 :=
  intervalIntegral.integral_same

lemma nonneg (hat : a ≤ t) (h0 : ∀ s ∈ Icc a t, 0 ≤ h s) :
    0 ≤ back δ a h t :=
  intervalIntegral.integral_nonneg hat fun s hs => mul_nonneg (Real.exp_pos _).le (h0 s hs)

lemma cont (hab : a ≤ b) (hh : ContinuousOn h (Icc a b)) :
    ContinuousOn (back δ a h) (Icc a b) := by
  rw [funext (factor δ a h)]
  have hj : ContinuousOn (fun s => Real.exp (δ * s) * h s) (Icc a b) := by fun_prop
  apply ContinuousOn.mul (by fun_prop)
  simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval'
    (μ := volume) (hj.intervalIntegrable_of_Icc hab) left_mem_uIcc

lemma deriv (hh : ContinuousOn h (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (back δ a h) (h t - δ * back δ a h t) t := by
  rw [funext (factor δ a h)]
  have hj : ContinuousOn (fun s => Real.exp (δ * s) * h s) (Icc a b) := by fun_prop
  have nh := Icc_mem_nhds ht.1 ht.2
  have dh := intervalIntegral.integral_hasDerivAt_right
    ((hj.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ⟨Icc a b, nh, hj.aestronglyMeasurable measurableSet_Icc⟩ (hj.continuousAt nh)
  apply (((hasDerivAt_id' t).const_mul (-δ)).exp.mul dh).congr_deriv
  rw [← mul_assoc (Real.exp _) _ (h t), ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero]
  ring

/-- An inequality `g' ≤ f - j` and nonnegative endpoint difference. -/
lemma barrier (hab : a ≤ b) {f j g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hj : ContinuousOn j (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hle : ∀ s ∈ Icc a b, g' s ≤ f s - j s) (hend : g a ≤ g b) :
    (∫ s in Icc a b, j s) ≤ ∫ s in Icc a b, f s := by
  rw [← sub_nonneg, ← integral_sub hf.integrableOn_Icc hj.integrableOn_Icc]
  apply (sub_nonneg.mpr hend).trans
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg hd
      (hg'.intervalIntegrable_of_Icc hab)]
  exact intervalIntegral.integral_mono_on hab (hg'.intervalIntegrable_of_Icc hab)
    ((hf.sub hj).intervalIntegrable_of_Icc hab) hle

variable {δ}

/-- L¹ bound. -/
lemma integral_le (hδ : 0 < δ) (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) (h0 : ∀ s ∈ Icc a b, 0 ≤ h s) :
    (∫ s in Icc a b, back δ a h s) ≤ δ⁻¹ * ∫ s in Icc a b, h s := by
  have bg := cont δ hab hh
  rw [le_inv_mul_iff₀ hδ, ← integral_const_mul]
  exact barrier hab hh (continuousOn_const.mul bg) bg
    (hh.sub (continuousOn_const.mul bg)) (fun _ => deriv δ hh) (fun _ _ => le_rfl)
    (by rw [initial]; exact nonneg δ hab h0)

/-- L² bound. -/
lemma square_le (hδ : 0 < δ) (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) :
    (∫ s in Icc a b, back δ a h s ^ 2) ≤
      (δ ^ 2)⁻¹ * ∫ s in Icc a b, h s ^ 2 := by
  have bg := cont δ hab hh
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hδ), ← integral_const_mul]
  apply barrier hab (g := fun s => δ * back δ a h s ^ 2)
    (g' := fun s => δ * 2 * back δ a h s * (h s - δ * back δ a h s))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · intro s hs
    exact (((deriv δ hh hs).pow 2).const_mul δ).congr_deriv (by ring)
  · intro s _
    rarith [sq_nonneg (h s - δ * back δ a h s)]
  · rw [initial, zero_pow (by decide), mul_zero]; positivity

/-- Conjugating the convolution by the exponential weight. -/
lemma shift (μ δ a h t) :
    Real.exp (μ * t) * back δ a h t =
      back (δ - μ) a (fun s => Real.exp (μ * s) * h s) t := by
  rw [back, back, ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  simp only [← mul_assoc, ← Real.exp_add]
  rw [show μ * t + δ * (s - t) = (δ - μ) * (s - t) + μ * s by ring]

end back

section

/-! ## Slice costs -/

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {B : Set (V 3)}

/-- Spatial slice L² cost. -/
def cost (B : Set (V 3)) (u : V 4 → E) (t : ℝ) : ℝ :=
  √(∫ y in B, ‖u (tx t y)‖ ^ 2)

lemma cost_nonneg (u : V 4 → E) (t : ℝ) : 0 ≤ cost B u t :=
  Real.sqrt_nonneg _

lemma cost_sq (u : V 4 → E) (t : ℝ) :
    cost B u t ^ 2 = ∫ y in B, ‖u (tx t y)‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

section

variable {a b t : ℝ} {u : V 4 → E}

lemma cost_cont (hB : IsCompact B) (hu : ContinuousOn u (txProd (Icc a b) B)) :
    ContinuousOn (cost B u) (Icc a b) := by
  have h2 := hu.norm.pow 2
  obtain ⟨C, hC⟩ := (isCompact_txProd isCompact_Icc hB).exists_bound_of_continuousOn h2
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have ae := ae_restrict_mem (μ := volume) hB.measurableSet
  apply ContinuousOn.sqrt
  refine continuousOn_of_dominated (fun t ht => ?_) ?_ (integrable_const C) ?_
  · exact (h2.comp ((txCLE 3).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
      (fun _ hy => tx_mem_txProd.mpr ⟨ht, hy⟩)).aestronglyMeasurable hB.measurableSet
  · exact fun t ht => ae.mono fun y hy => hC _ (tx_mem_txProd.mpr ⟨ht, hy⟩)
  · exact ae.mono fun y hy => h2.comp
      ((txCLE 3).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun _ ht => tx_mem_txProd.mpr ⟨ht, hy⟩

lemma cost_space (hB : IsCompact B) (hu : ContinuousOn u (txProd (Icc a b) B)) :
    (∫ x in txProd (Icc a b) B, ‖u x‖ ^ 2) = ∫ t in Icc a b, ‖cost B u t‖ ^ 2 := by
  rw [integral_txProd (f := fun x => ‖u x‖ ^ 2)
    ((hu.norm.pow 2).integrableOn_compact (isCompact_txProd isCompact_Icc hB))]
  simp only [Real.norm_eq_abs, sq_abs, cost_sq]

end

abbrev slab (B : Set (V 3)) (a b : ℝ) := txProd (Icc a b) B

abbrev Sq {X : Type} [MeasureSpace X] (S : Set X) : Gauge (X → E) :=
  L2 (volume.restrict S)

variable {a b t r : Hy ℝ} {u : Hy (V 4 → E)} {v : Hy (V 4 → F)}

lemma sq_of_integral {X : Type} [MeasureSpace X] {S : Hy (Set X)} {u : Hy (X → E)}
    (hu : Ev (IntegrableOn (fun x => ‖u x‖ ^ 2) S))
    (h : (∫ x in S, ‖u x‖ ^ 2) ≲ r ^ 2) : u ≲g[Sq S] r :=
  .lof_integral_sq hu (Budget.base.of_bound h)

lemma integral_sq {X : Type} [MeasureSpace X] {S : Hy (Set X)} {u : Hy (X → E)}
    (h : u ≲g[Sq S] r) : (∫ x in S, ‖u x‖ ^ 2) ≲ r ^ 2 :=
  Budget.bound_base.mp h.lintegral_sq

lemma slice_cost (h : (fun y => u (tx t y)) ≲g[Sq B] r) :
    cost B u t ≲ r := by
  apply Budget.bound_base.mp
  apply GRel.of_lpow OneTwo.two
  simp only [OneTwo.pow_two, cost_sq]
  exact h.lintegral_sq

lemma cost_iff (hB : IsCompact B) (hu : Ev (ContinuousOn u (slab B a b))) :
    u ≲g[Sq (slab B a b)] r ↔ cost B u ≲g[Sq (Icc a b)] r := by
  have eqn := hu.mono (fun hu => cost_space hB hu)
  constructor <;> intro h <;> apply sq_of_integral
  · exact hu.mono fun h => ((cost_cont hB h).norm.pow 2).integrableOn_Icc
  · exact (integral_sq h).congr eqn (.of_forall rfl)
  · exact hu.mono fun h => (h.norm.pow 2).integrableOn_compact (isCompact_txProd isCompact_Icc hB)
  · exact (Bound.of_ev_eq eqn).trans (integral_sq h)

/-- Asymptotic domination on a measurable set. -/
lemma sq_dom {X : Type} [MeasureSpace X] [Nonempty X] {S : Hy (Set X)}
    {u : Hy (X → E)} {v : Hy (X → F)} (hm : Ev (MeasurableSet S))
    (h : u ≲g[Sq S] r) (hp : ∀ x : Hy X, Ev (x ∈ S) → ‖v x‖ ≲ ‖u x‖) :
    v ≲g[Sq S] r :=
  h.ldomOn (· ∈ S) (hm.mono fun h => ae_restrict_mem h)
    fun x hx => Budget.base.of_bound (hp x hx)

lemma sq_time {u v : Hy (ℝ → ℝ)} (h : u ≲g[Sq (Icc a b)] r)
    (hp : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → v t ≲ u t) :
    v ≲g[Sq (Icc a b)] r :=
  sq_dom (.of_forall measurableSet_Icc) h fun t ht =>
    (hp t ht).abs.trans (abs_same _).2

/-- Pointwise bound suffices on a fixed spatial region. -/
lemma sq_spatial {w : Hy (V 3 → E)} (hB : IsCompact B)
    (h : ∀ y : Hy (V 3), Ev (y ∈ B) → ‖w y‖ ≲ r) :
    w ≲g[Sq B] r := by
  refine (GBound.lboundOn (.of_forall (isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne))
    (· ∈ B) (.of_forall (ae_restrict_mem hB.measurableSet)) (fun y hy =>
      Budget.base.of_bound (h y hy))).trans (Budget.base.of_bound ?_)
  rw [show (fun [UIdx] => r * _) = _ from funext fun _ => mul_comm _ _]
  exact Bound.const_mul _ Bound.rfl

/-! ## One-dimensional convolutions -/

variable {δ : ℝ} {f : Hy (ℝ → ℝ)}

lemma sq_back (hab : Ev (a ≤ b)) (hδ : 0 < δ) (hc : Ev (ContinuousOn f (Icc a b)))
    (hf : f ≲g[Sq (Icc a b)] r) :
    back δ a f ≲g[Sq (Icc a b)] r := by
  refine sq_of_integral ((hab.and hc).mono fun ⟨h, c⟩ =>
    ((back.cont δ h c).norm.pow 2).integrableOn_Icc) ?_
  simp only [Real.norm_eq_abs, sq_abs] at *
  have h := integral_sq hf
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact Bound.trans (.of_le (.of_forall (integral_nonneg (fun _ => sq_nonneg _)))
    ((hab.and hc).mono fun ⟨hab, hc⟩ => back.square_le hδ hab hc)) (h.const_mul _)

lemma sq_back_root (hab : Ev (a ≤ b)) (hδ : 0 < δ) (hc : Ev (ContinuousOn f (Icc a b)))
    (hf : f ≲g[Sq (Icc a b)] r) :
    (fun t => √(back δ a (fun s => f s ^ 2) t)) ≲g[Sq (Icc a b)] r := by
  refine sq_of_integral ((hab.and hc).mono fun ⟨h, c⟩ =>
    ((back.cont δ h (c.pow 2)).sqrt.norm.pow 2).integrableOn_Icc) ?_
  simp only [Real.norm_eq_abs, sq_abs]
  have h := integral_sq hf
  simp only [Real.norm_eq_abs, sq_abs] at h
  refine Bound.trans (.of_le (.of_forall (integral_nonneg fun _ => sq_nonneg _)) ?_)
    (h.const_mul δ⁻¹)
  filter_upwards [hab, hc] with i hab hc
  apply le_trans (le_of_eq _)
    (back.integral_le hδ hab (hc.pow 2) fun _ _ => sq_nonneg _)
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    Real.sq_sqrt (back.nonneg δ ht.1 fun _ _ => sq_nonneg _)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma weight_cost (κ : ℝ) (u : V 4 → E) :
    cost B (weight κ u) = fun t => Real.exp (κ * t) * cost B u t := by
  funext t
  simp only [cost, weight, tx_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

lemma weight_cont (κ : Hy ℝ) {S : Hy (Set (V 4))} (hu : Ev (ContinuousOn u S)) :
    Ev (ContinuousOn (weight κ u) S) :=
  hu.mono fun h => Phase.weight_continuousOn h _

/-- Weighted response from an unweighted convolution price. -/
lemma weighted_response (hB : IsCompact B) (hab : Ev (a ≤ b)) {κ : ℝ} (hδ : κ < δ)
    (hu : Ev (ContinuousOn u (slab B a b)))
    (hv : Ev (ContinuousOn v (slab B a b)))
    (price : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) →
      (fun y => v (tx t y)) ≲g[Sq B] back δ a (cost B u) t)
    (h : weight κ u ≲g[Sq (slab B a b)] r) : weight κ v ≲g[Sq (slab B a b)] r := by
  have c := weight_cont κ hu
  refine (cost_iff hB (weight_cont κ hv)).mpr (sq_time
    (sq_back hab (sub_pos.mpr hδ) (c.mono (cost_cont hB)) ((cost_iff hB c).mp h))
    (fun t ht => ?_))
  simp only [weight_cost, ← back.shift]
  exact Bound.mul .rfl (slice_cost (price t ht))

/-! ## Finite delay -/

/-- Unweighted L² cost over a history window. -/
def tape (B : Set (V 3)) (u : V 4 → E) (s t : ℝ) : ℝ :=
  √(∫ x in slab B s t, ‖u x‖ ^ 2)

section

omit [NormedSpace ℝ E]

lemma slab_sub {s t a b : ℝ} (l : a ≤ s) (r : t ≤ b) : slab B s t ⊆ slab B a b :=
  fun _ hx => ⟨Icc_subset_Icc l r hx.1, hx.2⟩

lemma tape_prod {u : V 4 → E} {s t : ℝ}
    (hB : IsCompact B) (hu : ContinuousOn u (slab B s t)) :
    L2 ((volume.restrict (Icc s t)).prod (volume.restrict B))
      (fun p => u (tx p.1 p.2)) (tape B u s t) :=
  (ball.lof_integrable_sq ((hu.norm.pow 2).integrableOn_compact
    (isCompact_txProd isCompact_Icc hB))).lmp (measure_txProd _ _)

end

lemma tape_le {u : V 4 → E} {a s t κ K D : ℝ}
    (hB : IsCompact B) (hu : ContinuousOn u (slab B a t)) (hs : s ∈ Icc a t)
    (lag : t - s ≤ D) (hK : 0 ≤ K) (hk : κ ≤ K) :
    Real.exp (κ * t) * tape B u s t ≤
      √(Real.exp ((2 * K + 1) * D)) * √(back 1 a (fun r => cost B (weight κ u) r ^ 2) t) := by
  have c := cost_cont hB hu
  have sub : Icc s t ⊆ Icc a t := Icc_subset_Icc hs.1 le_rfl
  rw [tape, cost_space hB (hu.mono (slab_sub hs.1 le_rfl)), weight_cost,
    ← Real.sqrt_mul (Real.exp_pos _).le, ← Real.sqrt_sq (Real.exp_pos (κ * t)).le,
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  rw [back, intervalIntegral.integral_of_le (hs.1.trans hs.2),
    ← integral_Icc_eq_integral_Ioc, ← integral_const_mul, ← integral_const_mul]
  have j : IntegrableOn (fun r => Real.exp ((2 * K + 1) * D) *
      (Real.exp (1 * (r - t)) * (Real.exp (κ * r) * cost B u r) ^ 2)) (Icc a t) :=
    ContinuousOn.integrableOn_Icc (by fun_prop)
  refine le_trans ?_ (setIntegral_mono_set j (.of_forall fun _ => by simp; positivity)
    (.of_forall sub))
  refine setIntegral_mono_on ((continuousOn_const.mul ((c.mono sub).pow 2)).integrableOn_Icc)
    (j.mono_set sub) measurableSet_Icc (fun r hr => ?_)
  simp only [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  norm_num
  rarith [hr.2 * hk, hK * lag, hK * hr.1, lag, hr.1]

/-- A short-window price at each time yields a spacetime bound.
The exponent is allowed to be arbitrarily negative. -/
lemma weighted_echo (hB : IsCompact B) (hab : Ev (a ≤ b)) {κ : Hy ℝ}
    (hκ : ∃ K : ℝ, 0 ≤ K ∧ Ev (κ ≤ K))
    (hu : Ev (ContinuousOn u (slab B a b))) (hv : Ev (ContinuousOn v (slab B a b)))
    (price : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → ∃ s : Hy ℝ, Ev (s ∈ Icc a t) ∧
      t - s ≲ 1 ∧ (fun y => v (tx t y)) ≲g[Sq B] tape B u s t)
    (h : weight κ u ≲g[Sq (slab B a b)] r) : weight κ v ≲g[Sq (slab B a b)] r := by
  obtain ⟨K, hK, hκ⟩ := hκ
  have c := weight_cont κ hu
  refine (cost_iff hB (weight_cont κ hv)).mpr (sq_time
    (sq_back_root hab zero_lt_one (c.mono (cost_cont hB)) ((cost_iff hB c).mp h))
    (fun t ht => ?_))
  obtain ⟨s, hs, d, ps⟩ := price t ht
  obtain ⟨D, hD⟩ := bound_one_iff.mp d
  conv_lhs => enter [i]; rw [weight_cost]
  refine Bound.trans (.mul .rfl (slice_cost ps)) (.of_at (√(Real.exp ((2 * K + 1) * D))) ?_)
  filter_upwards [hκ, hu, ht, hs, hD] with i hk hu ht hs hd
  simp only [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (show 0 ≤ tape B u s t from Real.sqrt_nonneg _))]
  exact tape_le hB (hu.mono (slab_sub le_rfl ht.2)) hs ((le_abs_self _).trans hd) hK hk

/-! ## Endpoint control -/

/-- Control spacetime by uniform slice costs. Here `c` can be either
endpoint depending on sign (`δ` is fixed and nonzero). -/
lemma weighted_endpoint (hB : IsCompact B) (hab : Ev (a ≤ b))
    (hd : δ ≠ 0) {c : Hy ℝ}
    (hc : Ev (δ * a ≤ δ * c ∧ δ * b ≤ δ * c))
    (hu : Ev (ContinuousOn u (slab B a b)))
    (hs : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → (fun y => u (tx t y)) ≲g[Sq B] r) :
    weight δ u ≲g[Sq (slab B a b)] Real.exp (δ * c) * r := by
  have ex (a b : ℝ) (h : a ≤ b) :
      (∫ t in Icc a b, ‖Real.exp (δ * t)‖ ^ 2) =
        (2 * δ)⁻¹ * Real.exp (δ * b) ^ 2 - (2 * δ)⁻¹ * Real.exp (δ * a) ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
    simp only [Real.norm_eq_abs, sq_abs]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (2 * δ)⁻¹ * Real.exp (δ * t) ^ 2)
    · intro t ht
      exact ((((hasDerivAt_id' t).const_mul δ).exp.pow 2).const_mul _).congr_deriv
        (by norm_num; field_simp)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have up (s : Hy ℝ) (h : Ev (δ * s ≤ δ * c)) :
      Real.exp (δ * s) ≲ Real.exp (δ * c) :=
    .of_le (.of_forall (Real.exp_pos _).le) (h.mono fun h => Real.exp_le_exp.mpr h)
  have he : (fun t => Real.exp (δ * t)) ≲g[Sq (Icc a b)] Real.exp (δ * c) :=
    sq_of_integral (.of_forall (ContinuousOn.integrableOn_Icc (by fun_prop)))
      (.trans (.of_ev_eq (hab.mono (fun h => ex _ _ h)))
        (.sub (.const_mul _ ((up b (hc.mono And.right)).pow 2))
          (.const_mul _ ((up a (hc.mono And.left)).pow 2))))
  refine (cost_iff hB (weight_cont δ hu)).mpr ?_
  simp only [weight_cost]
  conv_rhs => enter [i]; rw [mul_comm]
  refine he.lscaleOn (· ∈ Icc a b) (.of_forall (ae_restrict_mem measurableSet_Icc))
    (fun t ht => Budget.base.of_bound ?_)
  conv_rhs => enter [i]; rw [mul_comm]
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Bound.abs (.mul .rfl (slice_cost (hs t ht)))

lemma weighted_forward (hB : IsCompact B) (hab : Ev (a ≤ b)) (hd : 0 < δ)
    (hu : Ev (ContinuousOn u (slab B a b)))
    (hs : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → (fun y => u (tx t y)) ≲g[Sq B] r) :
    weight δ u ≲g[Sq (slab B a b)] Real.exp (δ * b) * r :=
  weighted_endpoint hB hab hd.ne'
    (hab.mono fun h => ⟨mul_le_mul_of_nonneg_left h hd.le, le_rfl⟩) hu hs

lemma weighted_backward (hB : IsCompact B) (hab : Ev (a ≤ b)) (hd : 0 < δ)
    (hu : Ev (ContinuousOn u (slab B a b)))
    (hs : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → (fun y => u (tx t y)) ≲g[Sq B] r) :
    weight (-δ) u ≲g[Sq (slab B a b)] Real.exp (-δ * a) * r :=
  weighted_endpoint hB hab (neg_ne_zero.mpr hd.ne')
    (hab.mono fun h => ⟨le_rfl, mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hd.le)⟩) hu hs

lemma weighted_dom (hB : IsCompact B) {κ : Hy ℝ}
    (h : weight κ u ≲g[Sq (slab B a b)] r)
    (hp : ∀ x : Hy (V 4), Ev (x ∈ slab B a b) → ‖v x‖ ≲ ‖u x‖) :
    weight κ v ≲g[Sq (slab B a b)] r :=
  sq_dom (.of_forall (isCompact_txProd isCompact_Icc hB).measurableSet)
    h fun x hx => by simp only [Phase.weight_norm]; exact .mul .rfl (hp x hx)

/-- Reverse the exponential weight for terms supported near the bottom.
We only need to pay for these terms at the bottom scale. -/
lemma weighted_early (hB : IsCompact B) (hd : 0 < δ)
    (h : weight (-δ) u ≲g[Sq (slab B a b)] Real.exp (-δ * a) * r) (D : ℝ)
    (hp : ∀ x : Hy (V 4), Ev (x ∈ slab B a b) → Ev (v x ≠ 0) →
      Ev (x 0 ≤ a + D) ∧ ‖v x‖ ≲ ‖u x‖) :
    weight δ v ≲g[Sq (slab B a b)] Real.exp (δ * a) * r := by
  conv_rhs =>
    enter [i]
    rw [show δ * a = 2 * (δ * a) + -δ * a by ring, Real.exp_add, mul_assoc]
  refine h.lscaleOn (· ∈ slab B a b)
    (.of_forall (ae_restrict_mem (isCompact_txProd isCompact_Icc hB).measurableSet))
    (fun x hx => Budget.base.of_bound ?_)
  simp only [Phase.weight_norm, ← mul_assoc, ← Real.exp_add]
  by_cases hz : Ev (v x = 0)
  · exact Bound.trans (.of_ev_eq (hz.mono fun h => by rw [h, norm_zero, mul_zero])) Bound.zero
  obtain ⟨e, hb⟩ := hp x hx (ev_not.mpr hz)
  refine Bound.mul (.of_at (Real.exp (2 * δ * D)) ?_) hb
  filter_upwards [e] with i e
  simp only [abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  rarith [hd * e]

end

/-! ## Smooth startup -/

open Branching.WJ SmoothBranching.WJ
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

sb_fix_matrix

def cut (a : ℝ) (x : V 4) : ℝ := Real.smoothTransition (x 0 - a - 1)

lemma cut_cd (a : ℝ) : ContDiff ℝ 2 (cut a) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma cut_range (a : ℝ) (x : V 4) : cut a x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cut_bottom {a : ℝ} {x : V 4} (hx : x 0 = a) :
    cut a =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually
    (gt_mem_nhds (show x 0 < a + 1 by rarith [hx]))] with y hy
  exact Real.smoothTransition.zero_of_nonpos (by rarith [hy])

lemma cut_top {a : ℝ} {x : V 4} (hx : a + 2 < x 0) :
    cut a =ᶠ[𝓝 x] 1 := by
  filter_upwards [(continuous_apply (0 : Fin 4)).continuousAt.eventually
    (lt_mem_nhds hx)] with y hy
  exact Real.smoothTransition.one_of_one_le (by rarith [hy])

lemma translate (u : V 4 → ℝ) (z x : V 4) :
    j2 (fun y => u (y + z)) x = j2 u (x + z) := by
  have h (i) : pd i (fun y => u (y + z)) = fun y => pd i u (y + z) :=
    funext fun y => congrFun (grad_translate u z y) i
  refine Prod.ext (Prod.ext rfl (grad_translate u z x)) (funext fun i => funext fun j => ?_)
  change pd i (pd j (fun y => u (y + z))) x = _
  rw [h]
  exact congrFun (grad_translate (pd j u) z x) i

lemma cut_j2 {a : Hy ℝ} {x : Hy (V 4)} (hx : Ev (x 0 ∈ Icc a (a + 2))) :
    ‖j2 (cut a) x‖ ≲ 1 := by
  have hc : Continuous (j2 (cut 0)) := continuous_iff_continuousAt.mpr fun _ =>
    (j2_cd (m := 0) (cut_cd 0).contDiffAt (by decide)).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_txProd (isCompact_Icc (a := 0) (b := 2))
    (isCompact_singleton (x := (0 : V 3)))).exists_bound_of_continuousOn hc.continuousOn
  refine bound_one_iff.mpr ⟨C, ?_⟩
  filter_upwards [hx] with i hx
  let z : V 4 := tx (x 0 - a) 0
  have e : cut a = fun y => cut 0 (y + (z - x)) := funext fun y => by
    simp only [cut, Pi.add_apply, Pi.sub_apply, z, tx_zero]
    congr 1
    ring
  rw [abs_norm, e, translate, add_sub_cancel]
  exact hC _ (tx_mem_txProd.mpr ⟨⟨by rarith [hx.1], by rarith [hx.2]⟩, rfl⟩)

variable {I : Type} [Fintype I]

lemma comm_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Jet2 ℝ) (v : Jet1 E) : ‖jcomm k v‖ ≤ 3 * (‖k‖ * ‖v‖) := by
  have k1 i : ‖k.1.2 i‖ ≤ ‖k‖ := (norm_le_pi_norm _ _).trans
    ((norm_snd_le _).trans (norm_fst_le _))
  have k2 i j : ‖k.2 i j‖ ≤ ‖k‖ :=
    (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_snd_le _))
  have v1 i : ‖v.2 i‖ ≤ ‖v‖ := (norm_le_pi_norm _ _).trans (norm_snd_le _)
  unfold jcomm
  have step {x : ℝ} {y : E} (hx : ‖x‖ ≤ ‖k‖) (hy : ‖y‖ ≤ ‖v‖) :
      ‖x • y‖ ≤ ‖k‖ * ‖v‖ :=
    (norm_smul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _))
  rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul,
    Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  simp only [norm_zero]
  refine ⟨⟨by positivity, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_⟩
  · exact (step (k1 i) (norm_fst_le v)).trans (le_add_of_nonneg_left (by positivity))
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        (step (k2 i j) (norm_fst_le v)) (step (k1 j) (v1 i)))) (step (k1 i) (v1 j)))

lemma cut_resid {l : Hy (LC I ℝ)} (ha : ‖l.a‖ ≲ 1) (hb : ‖l.b‖ ≲ 1)
    {k : Hy (Jet2 ℝ)} (hk : ‖k‖ ≲ 1) (v : Hy (Jet1 (I → ℝ))) :
    ‖l.resid (jcomm k v)‖ ≲ ‖v‖ := by
  let b : Hy (LC I ℝ) := (l.a, l.b, 0)
  have eq : Ev (l.resid (jcomm k v) = b.resid (jcomm k v)) := by
    refine .of_forall ?_
    intro i
    simp only [b, LC.resid, jcomm, LC.lower, Matrix.mulVec_zero]
  have hb' : ‖b‖ ≲ 1 := by
    refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (ha.add hb)
    refine .of_forall ?_
    intro i
    rw [Prod.norm_def, show b = (l.a, l.b, 0) from rfl]
    change max _ ‖(l.b, (0 : Matrix I I ℝ))‖ ≤ _
    rw [Prod.norm_def]
    simp only [norm_zero, max_eq_left (norm_nonneg _), max_le_iff]
    constructor <;> simp
  have hc : ‖jcomm k v‖ ≲ ‖v‖ :=
    Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (comm_bound k v)))
      (Bound.const_mul _ (by simpa only [one_mul] using hk.mul (.refl ‖v‖)))
  refine Bound.trans (.of_ev_eq (eq.mono fun h => congrArg Norm.norm h)) ?_
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((LC.residL I ℝ).le_opNorm₂ b _))) ?_
  simpa only [one_mul] using (hb'.const_mul ‖LC.residL I ℝ‖).mul hc

lemma cut_wc {a : Hy ℝ} {P : Hy (V 4 → LC I ℝ)}
    {x : Hy (V 4)} {u : Hy (V 4 → I → ℝ)}
    (ha : ‖(P x).a‖ ≲ 1) (hb : ‖(P x).b‖ ≲ 1) (hx : Ev (a ≤ x 0))
    (hu : Ev (ContDiffAt ℝ 2 u x))
    (hne : Ev ((wc P (cut a • u) - cut a • wc P u) x ≠ 0)) :
    Ev (x 0 ≤ a + 2) ∧ ‖(wc P (cut a • u) - cut a • wc P u) x‖ ≲ ‖j1 u x‖ := by
  have h : Ev (x 0 ≤ a + 2) := hne.mono fun hn => le_of_not_gt fun h => hn (by
    have e := cut_top h
    rw [Pi.sub_apply, Pi.smul_apply', show cut a x = 1 from e.self_of_nhds,
      one_smul, sub_eq_zero]
    apply wc_congr rfl
    exact e.mono fun y hy => by rw [Pi.smul_apply', hy, Pi.one_apply, one_smul])
  refine ⟨h, Bound.trans (.of_ev_eq ?_) (cut_resid ha hb (cut_j2 (hx.and h)) (j1 u x))⟩
  exact hu.mono fun g => by rw [Pi.sub_apply, Pi.smul_apply',
    wc_smul P (cut_cd a).contDiffAt g, add_sub_cancel_right]

/-! ## Cutting off solutions -/

def SmoothTwo (S : Set (V 4)) (u : V 4 → I → ℝ) : Prop :=
  ∀ x ∈ S, ContDiffAt ℝ 2 u x

/-- Compatibility of the echo term for cutting on a finite slab.
We only assume linearity on regular fields, pointwise on the slab. -/
structure Hears (S : Set (V 4)) (σ : V 4 → ℝ) (e : Echo I) : Prop where
  cont (u) (hu : SmoothTwo S u) : ContinuousOn (e u) S
  silent (u) (hu : SmoothTwo S u) (x) (hx : x ∈ S) (neg : σ x < 0) : e u x = 0
  add (u v) (hu : SmoothTwo S u) (hv : SmoothTwo S v) :
    EqOn (e (u + v)) (e u + e v) S
  smul (c : ℝ) (u) (hu : SmoothTwo S u) : EqOn (e (c • u)) (c • e u) S

structure Audible (S : Hy (Set (V 4))) (σ : Hy (V 4 → ℝ)) (e : Hy (Echo I)) : Prop where
  hears : Ev (Hears S σ e)
  cost (κ : Hy ℝ) (hκ : ∃ K : ℝ, 0 ≤ K ∧ Ev (κ ≤ K))
    (u : Hy (V 4 → I → ℝ)) (hu : Ev (SmoothTwo S u))
    {r : Hy ℝ} (h : weight κ u ≲g[Sq S] r) :
    weight κ (e u) ≲g[Sq S] r

variable {B : Set (V 3)} {a b r s : Hy ℝ} {δ : ℝ}
  {P : Hy (Coeff I)} {u : Hy (V 4 → I → ℝ)}
  {σ : Hy (V 4 → ℝ)} {e : Hy (Echo I)}

lemma audible_upper (c : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ Ev (c ≤ K) :=
  ⟨_, abs_nonneg c, .of_forall (le_abs_self c)⟩

lemma weighted_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (V 4 → E)} (hB : IsCompact B) (hd : 0 < δ)
    (h : weight (-δ) u ≲g[Sq (slab B a b)] Real.exp (-δ * a) * r) :
    weight δ (u - cut a • u) ≲g[Sq (slab B a b)] Real.exp (δ * a) * r := by
  refine weighted_early hB hd h 2 (fun x _ he => ⟨?_, ?_⟩)
  · exact he.mono fun h => le_of_not_gt fun g => h (by rw [Pi.sub_apply, Pi.smul_apply',
      show cut a x = 1 from (cut_top g).self_of_nhds, one_smul, sub_self])
  · refine Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro i
    rw [Pi.sub_apply, Pi.smul_apply',
      show u x - cut a x • u x = (1 - cut a x) • u x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (cut_range _ _).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (cut_range _ _).1)

lemma weighted_cut (hB : IsCompact B) (hab : Ev (a ≤ b)) (hd : 0 < δ)
    (reg : ∀ x : Hy (V 4), Ev (x ∈ slab B a b) →
      Ev (ContDiffAt ℝ 0 P x) ∧ ‖(P x).a‖ ≲ 1 ∧ ‖(P x).b‖ ≲ 1)
    (he : Audible (slab B a b) σ e)
    (hu : Ev (SmoothTwo (slab B a b) u))
    (uj : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → (fun y => j1 u (tx t y)) ≲g[Sq B] r)
    (up : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → (fun y => op P e u (tx t y)) ≲g[Sq B] s)
    (early : Real.exp (δ * a) * r ≲ Real.exp (δ * b) * s) :
    weight δ (op P e (cut a • u)) ≲g[Sq (slab B a b)] Real.exp (δ * b) * s := by
  -- Split into the original residual, a local wave commutator, and
  -- the echo commutator e(u) - cut*e(u) - e(u-cut*u).
  have hu' : Ev (SmoothTwo (slab B a b) (cut a • u)) := hu.mono fun h x hx =>
    (cut_cd _).contDiffAt.smul (h x hx)
  have hud : Ev (SmoothTwo (slab B a b) (u - cut a • u)) :=
    (hu.and hu').mono fun h x hx => (h.1 x hx).sub (h.2 x hx)
  have uc : Ev (ContinuousOn (op P e u) (slab B a b)) := by
    have cp : Ev (∀ x ∈ slab B a b, ContDiffAt ℝ 0 P x) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx => (reg x hx).1
    filter_upwards [cp, hu, he.hears] with i p u0 hh
    exact fun x hx =>
      (wc_cd (p x hx) (u0 x hx) (by decide)).continuousAt.continuousWithinAt.add
        (hh.cont _ u0 x hx)
  have bp : weight δ (cut a • op P e u) ≲g[Sq (slab B a b)] Real.exp (δ * b) * s := by
    refine weighted_dom hB (weighted_forward hB hab hd uc up) fun x _ =>
      Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro i
    rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut_range _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_range _ _).2

  have bj := weighted_backward hB hab hd (hu.mono fun h x hx =>
    (j1_cd (m := 0) (h x hx) (by decide)).continuousAt.continuousWithinAt) uj
  have bw := weighted_early (v := wc P (cut a • u) - cut a • wc P u) hB hd bj 2
    fun x hx => cut_wc (reg x hx).2.1 (reg x hx).2.2 (hx.mono fun h => h.1.1)
      ((hu.and hx).mono fun h => h.1 _ h.2)
  have bu := weighted_dom (v := u) hB bj fun x _ =>
    Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le (j1 u x)))
  have be := weighted_change hB hd (he.cost (-δ) (audible_upper _) u hu bu)
  have bd := he.cost δ (audible_upper _) _ hud (weighted_change hB hd bu)
  refine (bp.ladd (((bw.ladd be).lsub bd).trans (Budget.base.of_bound early))).lcongr ?_
  filter_upwards [hu', hud, he.hears] with i hu' hud hh
  filter_upwards [ae_restrict_mem (isCompact_txProd isCompact_Icc hB).measurableSet] with x hx
  have eq := hh.add _ _ hud hu' hx
  rw [sub_add_cancel, Pi.add_apply] at eq
  simp only [weight, Pi.sub_apply, Pi.smul_apply', Phase.Residual.op,
    ← smul_add, ← smul_sub, eq]
  congr 1
  simp only [smul_add]
  abel

/-- A finite-slab estimate for fields started from zero, in a positive
time weight. The factor `loss` can depend on high frequencies but not
on the slab length. -/
structure Startup (B : Set (V 3)) (a b : Hy ℝ) (P : Hy (Coeff I)) (σ : Hy (V 4 → ℝ))
    (e : Hy (Echo I)) (δ : ℝ) (loss : Hy ℝ) : Prop where
  audible : Audible (slab B a b) σ e
  reg (x : Hy (V 4)) (hx : Ev (x ∈ slab B a b)) :
    Ev (ContDiffAt ℝ 0 P x) ∧ ‖(P x).a‖ ≲ 1 ∧ ‖(P x).b‖ ≲ 1
  endcost (u : Hy (V 4 → I → ℝ))
    (hu : Ev (SmoothTwo (slab B a b) u))
    (hz : Ev (∀ x ∈ slab B a b, σ x < 0 → u x = 0))
    (start : Ev (∀ x ∈ slab B a b, x 0 = a → j1 u x = 0))
    (r : Hy ℝ) (h : weight δ (op P e u) ≲g[Sq (slab B a b)] r) :
    (fun y => weight δ (j1 u) (tx b y)) ≲g[Sq B] loss * r

variable {loss : Hy ℝ}

lemma positive_test {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {x : Hy E}
    (h : ∀ t : Hy ℝ, Ev (|s| < t) → x ≲g[p] loss * t) : x ≲g[p] loss * s := by
  have hpev : EvValid p := .of_forall hp
  obtain ⟨C, hC, -, hh⟩ := hpev.uniform (|s| < ·) (fun _ => x) (loss * ·) h
  refine ⟨_, hh.mono (fun h => hp.closed fun z hz => ?_), GRel.scale hC (loss * s)⟩
  have e : C * |loss * abs s| < z := by simpa only [abs_mul, abs_abs] using hz
  have ha : ContinuousAt (fun t => C * |loss * t|) |s| := by fun_prop
  obtain ⟨t, ht, ht'⟩ := ((show ∀ᶠ t in 𝓝[>] |s|, |s| < t from self_mem_nhdsWithin).and
    (ha.continuousWithinAt.eventually (gt_mem_nhds e))).exists
  exact hp.mono (h t ht) ht'.le

lemma small_early (hd : 0 < δ) (b r z : ℝ) (hz : 0 < z) :
    ∃ a₀, ∀ a : ℝ, a ≤ a₀ →
      a + 2 < b ∧ |Real.exp (δ * a) * r| ≤ |Real.exp (δ * b) * z| := by
  have ht : Tendsto (fun a => |Real.exp (δ * a) * r|) atBot (𝓝 0) := by
    simpa only [zero_mul, abs_zero, Function.comp_apply, id_eq] using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hd)).mul_const r).abs
  apply eventually_atBot.1
  filter_upwards [eventually_lt_atBot (b - 2),
    ht.eventually (gt_mem_nhds (show 0 < |Real.exp (δ * b) * z| by positivity))]
    with a h ha using ⟨by rarith [h], ha.le⟩

/-- Bound top energy by residual for a field with bounded past energy.
No size dependence on that energy: select an arbitrarily early start,
and use the positive weight to pay for cutoff errors at that scale only. -/
lemma ancient (hB : IsCompact B) (hd : 0 < δ)
    (slabs : ∀ t : Hy ℝ, ∃ a : Hy ℝ, Ev (a ≤ t) ∧ Startup B a b P σ e δ loss)
    (hu : Ev (SmoothTwo (txProd (Iic b) B) u))
    (hz : Ev (∀ x ∈ txProd (Iic b) B, σ x < 0 → u x = 0))
    (uj : ∀ t : Hy ℝ, Ev (t ≤ b) → (fun y => j1 u (tx t y)) ≲g[Sq B] r)
    (up : ∀ t : Hy ℝ, Ev (t ≤ b) → (fun y => op P e u (tx t y)) ≲g[Sq B] s) :
    (fun y => j1 u (tx b y)) ≲g[Sq B] loss * s := by
  refine positive_test L_valid fun z hzs => ?_
  have hz' : s ≲ z := .of_abs_le (hzs.mono fun h => h.le.trans (le_abs_self _))
  obtain ⟨t, ht⟩ := ev_exists.mp (hzs.mono fun h =>
    small_early hd b r z ((abs_nonneg _).trans_lt h))
  obtain ⟨a, ha, A⟩ := slabs t
  have pair := (ht.and ha).mono (fun h => h.1 _ h.2)
  have h := pair.mono And.left
  have reg : Ev (SmoothTwo (slab B a b) u) :=
    hu.mono fun u0 x hx => u0 x ⟨hx.1.2, hx.2⟩
  have wc := weighted_cut hB (h.mono (fun h => by rarith [h])) hd A.reg A.audible reg
    (fun t ht => uj t (ht.mono And.right))
    (fun t ht => (up t (ht.mono And.right)).trans (Budget.base.of_bound hz'))
    (.of_abs_le (pair.mono And.right))

  have ww := A.endcost _
    (reg.mono (fun u0 x hx => (cut_cd a).contDiffAt.smul (u0 x hx)))
    (hz.mono fun hz x hx hn => by
      rw [Pi.smul_apply', hz x ⟨hx.1.2, hx.2⟩ hn, smul_zero])
    (.of_forall fun x _ hx => (j1_congr (g := 0)
      ((cut_bottom hx).mono fun y hy => by
        rw [Pi.smul_apply', hy, Pi.zero_apply, zero_smul]
        rfl)).trans j1_zero)
    _ wc

  refine ((L_ev.smul (.refl (Real.exp (δ * b))⁻¹) ww).congr ?_).trans
    (Budget.base.of_bound (.of_ev_eq ?_))
  · refine h.mono fun h => funext fun y => ?_
    rw [Pi.smul_apply, weight, tx_zero, inv_smul_smul₀ (Real.exp_pos _).ne']
    exact j1_congr ((cut_top (show a + 2 < tx b y 0 by simpa only [tx_zero])).mono fun x hx => by
      rw [Pi.smul_apply', hx, Pi.one_apply, one_smul])
  · exact .of_forall
      (by intro i; rw [mul_left_comm loss, inv_mul_cancel_left₀ (Real.exp_pos _).ne'])

end

open Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {d : Deck} {q m : ℕ}

/-! # Application

## Spatial norms -/

def core (d : Deck) : Set (V 3) := {x | rad x ≤ d.R}

lemma compact : IsCompact (core d) := isCompact_rad_le _

lemma open_center : IsOpen d.center := isOpen_lt continuous_rad continuous_const

lemma inner : d.center ⊆ core d := fun x h => (show rad x < d.R from h).le

lemma closed_core (firm : d.Firm q m) : closure d.center = core d := by
  apply Subset.antisymm (closure_minimal inner compact.isClosed)
  intro x hx
  have h : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
    have k : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 ((1:ℝ) • x)) :=
      (continuousWithinAt_id.smul continuousWithinAt_const)
    simpa only [one_smul] using k
  apply mem_closure_of_tendsto h
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  change rad _ < _
  rw [rad_smul, abs_of_pos ht.1]
  exact (mul_le_mul_of_nonneg_left hx ht.1.le).trans_lt
    (mul_lt_of_lt_one_left ((by norm_num : (0:ℝ)<0.05).trans_le firm.radius.1) ht.2)

lemma core_ae (firm : d.Firm q m) : core d =ᵐ[volume] d.center := by
  have c : Convex ℝ d.center := Deck.chamber_cv
  rw [← closed_core firm]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (c.addHaar_frontier volume)]
    with x hx
  exact propext
    ⟨fun h => interior_subset (by_contra fun hz => hx ⟨h, hz⟩), fun h => subset_closure h⟩

lemma core_cell (firm : d.Firm q m) : core d ⊆ Metric.closedBall 0 (1 / 2) :=
  (closed_core firm).symm.subset.trans (closure_minimal firm.center_sub Metric.isClosed_closedBall)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slice_j1 (u : Ground E) (t : ℝ) :
    (fun y => WJ.j1 u.uncurry (tx t y)) = u.j1 t := by
  simp only [← uncurry_j1, uncurry_tx]

lemma iso_j1 [CompleteSpace E] {u : Ground E} {r : ℝ} (h : Iso 3 univ u r) (t y) :
    ‖WJ.j1 u.uncurry (tx t y)‖ ≤ r := by
  have b := Iso_jnorm (k := 2) h isOpen_univ (z := tx t y) (mem_univ _)
  rw [Prod.norm_def]
  refine max_le ((norm_le_jnorm 2 u.uncurry (tx t y)).trans b)
    ((pi_norm_le_iff_of_nonneg (Iso_valid.nonneg h)).mpr fun i => ?_)
  exact (norm_le_jnorm 1 (pd i u.uncurry) _).trans
    ((jnorm_pd (k := 1) (Iso_class (k := 2) h isOpen_univ _ (mem_univ _) _) i).trans b)

lemma deck_sl (firm : d.Firm q m) {u : Hy (Ground E)} {r : Hy ℝ} :
    u ≲g[d.sl] r ↔ ∀ t : Hy ℝ, u t ≲g[Sq (core d)] r := by
  unfold Deck.sl Sq
  simp only [Measure.restrict_congr_set (core_ae firm)]
  exact gbound_pi_iff (.of_forall fun _ => L_valid)

omit [NormedSpace ℝ E] in
lemma zero_core (firm : d.Firm q m) {u : Hy (V 3 → E)}
    (hc : Ev (ContinuousOn u (core d))) (h : u ≲g[Sq (core d)] 0) :
    Ev (EqOn u 0 (core d)) := by
  have z := integral_sq h
  simp only [zero_pow (by decide : 2 ≠ 0), bound_zero_iff] at z
  filter_upwards [hc, z] with _ c z
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ c continuousOn_const
    ((closed_core firm).symm.subset.trans (closure_mono
      (interior_maximal inner open_center)))
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((c.norm.pow 2).integrableOn_compact compact)).mp z).mono fun y hy => by simpa using hy

lemma canon_kill [ParaPhysAPI] [FiniteDimensional ℝ E]
    (firm : d.Firm q m) (hg : d.shop.Good) {f : V 3 → E} {t : ℝ} (hs : d.shop.Safe t f)
    (h : d.shop.Canon f) (hp : TPer f) (hc : Continuous f)
    (hz : EqOn f 0 (core d)) :
    f = 0 := by
  refine h.symm.trans (hg.out.extendPhys_zero hp hc ?_)
  intro x hx
  rcases firm.cover_out hx t with ⟨k, hk⟩|hy
  · exact (hp x k).symm.trans (hz (inner hk))
  · exact hs x hy

/-! ## Endgame -/

structure Past (d : Deck) (ω : Scale) (ξ : Hy Dial) (u : Hy State)
    (e : Hy (Echo SymIx)) (δ : ℝ) : Prop where
  good : d.shop.Good
  pos : 0 < δ
  slabs (b t : Hy ℝ) : ∃ a : Hy ℝ, Ev (a ≤ t) ∧
    Startup (core d) a b (d.lc ξ u).uncurry d.h e δ (ω.K ^ 10)
  split : Ev (∀ w : State, op (d.lc ξ u).uncurry e w.uncurry = (d.dF ξ u w 0).uncurry)

variable {ω : Scale} {ξ : Hy Dial} {u : Hy State} {e : Hy (Echo SymIx)} {δ : ℝ}

lemma Past.finish {b r s : Hy ℝ} {w : Hy State}
    (p : Past d ω ξ u e δ) (hc : Ev (w.Class 2 (Iic b)))
    (hz : Ev (∀ t ≤ b, d.shop.Safe t (w t)))
    (hj : ∀ t : Hy ℝ, Ev (t ≤ b) → w.j1 t ≲g[Sq (core d)] r)
    (hf : ∀ t : Hy ℝ, Ev (t ≤ b) → d.dF ξ u w 0 t ≲g[Sq (core d)] s) :
    w.j1 b ≲g[Sq (core d)] ω.K ^ 10 * s := by
  simp only [← slice_j1] at hj ⊢
  refine ancient compact p.pos (p.slabs b) (hc.mono fun h _ hx => h.at hx.1)
    (hz.mono fun h x hx hn => h _ hx.1 _ ?_) hj (fun t ht => ?_)
  · change d.h (tx (x 0) (sp x)) < 0
    simpa
  · exact (hf t ht).congr (p.split.mono fun h => funext fun _ => by rw [h, uncurry_tx])

omit [NormedSpace ℝ E] in
lemma core_homogeneous (firm : d.Firm q m) {f : Hy (V 3 → E)}
    (h : Ev (EqOn f 0 d.center)) :
    f ≲g[Sq (core d)] 0 := by
  unfold Sq
  simp only [Measure.restrict_congr_set (core_ae firm)]
  exact GBound.lzero.lcongr (h.mono fun h =>
    (ae_restrict_mem open_center.measurableSet).mono fun _ hx => (h hx).symm)

lemma phase_sq [RegAPI] [FiniteDimensional ℝ E] (firm : d.Firm q m)
    {T : Hy (Set ℝ)} {w : Hy (Ground E)} {t r : Hy ℝ}
    (hc : Ev (w.Class 1 T)) (ht : Ev (t ∈ T))
    (hp : Ev (Phase.gauge 1 (w.pair t) r)) :
    w.j1 t ≲g[Sq (core d)] r := by
  unfold Sq
  simp only [Measure.restrict_congr_set (core_ae firm)]
  obtain ⟨C, _, h⟩ := Deck.j1_bd (E := E) firm
  exact ⟨_, ((hc.and ht).and hp).mono (fun ⟨⟨c, t⟩, p⟩ =>
    h _ _ (c.mono (singleton_subset_iff.mpr t)) _ p),
    Budget.base.of_bound (Bound.const_mul C Bound.rfl)⟩

lemma Past.stable [RegAPI] [ParaPhysAPI] (firm : d.Firm q m) (p : Past d ω ξ u e δ) :
    Ev (d.Stable ξ u) := by
  refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ev_imp.mpr fun hc =>
    ev_imp.mpr fun hz => ev_imp.mpr fun hf => ev_forall.mpr fun b =>
    ev_imp.mpr fun hb => ?_
  obtain ⟨r, h⟩ := ev_exists.mp hw
  have hj : w.j1 b ≲g[Sq (core d)] ω.K ^ 10 * 0 := p.finish (r := r)
    (filter_all _ => (¡hc).mono (Iic_subset_Iic.mpr ¡hb))
    (filter_all _ => fun _ ht => ((¡hz) _ (ht.trans ¡hb)).1.2)
    (fun t ht => phase_sq firm (filter_all _ => (¡h).smooth)
      (filter_all _ => (¡ht).trans ¡hb)
      (filter_all _ => Phase.gauge_of_le ((¡h).pair _ ((¡ht).trans ¡hb)) (by norm_num)))
    (fun t ht => core_homogeneous firm
      (filter_all _ => fun _ hx => (¡hf) _ ((¡ht).trans ¡hb) _ hx))
  simp only [mul_zero] at hj
  have bw := sq_dom (v := w b) (.of_forall compact.measurableSet) hj fun x _ =>
    Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_fst_le (w.j1 b x)))
  have z := zero_core firm (filter_all _ => ((¡hc).space ¡hb).continuous.continuousOn) bw
  filter_upwards [z, hb, hz, h] with i z b fit h
  have tor := (h.pair _ b).1
  exact canon_kill firm p.good (fit _ b).1.2 (fit _ b).1.1 tor.per tor.continuous z

lemma Past.low [RegAPI] [ParaPhysAPI] (firm : d.Firm q m) (p : Past d ω ξ u e δ) :
    d.Low ω ξ u where
  stable := p.stable firm
  estimate w _ hw hz hf := by
    obtain ⟨r, h⟩ := ev_exists.mp (hw.mono fun h => h.iso)
    have h3 := h.mono fun h => Iso_of_le h (show 3 ≤ W by decide)
    refine (deck_sl firm).mpr fun b => p.finish (r := r)
      (h3.mono fun h => (Iso_class h isOpen_univ).mono (subset_univ _))
      (hz.mono fun h _ _ => h _) (fun t _ => ?_)
      (fun t _ => (deck_sl firm).mp hf t)
    simp only [← slice_j1]
    exact sq_spatial compact fun y _ =>
      Bound.of_le (.of_forall (norm_nonneg _)) (h3.mono fun h => iso_j1 h t y)

/-! ## Force extension to torus -/

lemma smooth_ws [FiniteDimensional ℝ E] {k : ℕ} {a b : ℝ} (hab : a < b)
    {v : Ground E} (hc : ContDiff ℝ (k + 1 : ℕ) v.uncurry)
    (hp : v.Per univ) :
    (WS k 0 (Icc a b)).mem v := by
  obtain ⟨C, h⟩ :=
    (PDE.isCompact_slabReps (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    hc.continuous_jnorm.continuousOn
  have p : PDE.PerOn univ v.uncurry := by
    intro t ht x n
    simp only [PDE.slice, uncurry_tx]
    exact hp _ ht x n
  have cl : v.Class (k + 1) (Icc a b) := fun _ _ _ => hc.contDiffAt
  have iso : Iso (k + 1) (Icc a b) v |C| := by
    refine (Iso_jnorm_iff (.Icc hab) cl).mpr ⟨abs_nonneg C, fun x hx => ?_⟩
    obtain ⟨n, e⟩ := PDE.exists_reduce4 x
    have j := h _ (PDE.reduce4_mem_slabReps (x := x) hx)
    rw [e, ← jnorm_comp_add_right, funext (fun x => p.add_latt4 (x := x) (mem_univ _) n)] at j
    exact (Real.le_norm_self _).trans (j.trans (le_abs_self _))
  refine ⟨_, WS_zero_iff.mpr ⟨?_, fun t ht => torBall_of_jnorm (hp t (mem_univ _))
    ((cl.of_le (Nat.le_succ k)).space ht)
    fun x => cube_jnorm ((cube_zero_iff.mp (Iso_rg iso le_rfl)).2 _ ht)
      isOpen_univ (mem_univ x)⟩⟩
  positivity

section

open scoped _root_.ContDiff
abbrev Row := Phase.Field SymIx

/-- Smooth force on the central copy, vanishing initially. -/
structure TestForce (d : Deck) (a : ℝ) (f : Row) : Prop where
  cd : ContDiff ℝ ∞ f
  support (x) (hx : f x ≠ 0) : sp x ∈ core d ∧ 0 ≤ d.h x ∧ a < x 0

def copies (f : Row) : State := Ground.curry (PDE.periodize4 f)

namespace TestForce

variable (firm : d.Firm q m) {a : ℝ} {f : Row}

lemma per (f : Row) : (copies f).Per univ :=
  PDE.perOn_periodize4 f

include firm
lemma cd_copies (h : TestForce d a f) :
    ContDiff ℝ ∞ (copies f).uncurry := by
  rw [copies, uncurry_curry]
  exact PDE.contDiff_periodize4 h.cd (firm.radius.2.trans_lt (by norm_num))
    (fun x hx => show f x = 0 from by_contra fun hn =>
      (hx.trans_le (norm_le_rad _)).not_ge (h.support x hn).1)

lemma smooth (h : TestForce d a f) (k : ℕ) (T) :
    (copies f).Class k T :=
  fun _ _ _ => ((h.cd_copies firm).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

lemma eq_core {x} (hx : sp x ∈ core d) :
    (copies f).uncurry x = f x := by
  rw [copies, uncurry_curry]
  exact PDE.periodize4_eq f <| (norm_le_rad _).trans_lt <|
    lt_of_le_of_lt hx (firm.radius.2.trans_lt (by norm_num))

lemma safe (h : TestForce d a f) (t) :
    d.shop.Safe t (copies f t) := by
  intro x hx
  change f (PDE.reduce4 (tx t x)) = 0
  simp only [PDE.reduce4, tx_zero, sp_tx]
  obtain ⟨n, e⟩ := PDE.exists_reduce x
  rw [e]
  exact by_contra fun hn => not_le_of_gt hx
    ((h.support _ hn).2.1.trans_eq (firm.height.per t x n))

lemma force (h : TestForce d a f) {A B : ℝ} (hAB : A < B) (s : ℝ) :
    (d.shop.force s (Icc A B)).mem (copies f) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (s - 1)
  obtain ⟨r, hr⟩ :=
    smooth_ws (k := k) hAB ((h.cd_copies firm).of_le (WithTop.coe_le_coe.mpr le_top)) (per f)
  refine ⟨r, fun t _ => h.safe firm t, ?_, WS_of_le hr hk.le le_rfl⟩
  apply Continuous.continuousOn
  exact continuous_pi fun x => continuous_iff_continuousAt.mpr fun t =>
    ((h.smooth firm 0 univ).time (mem_univ t) x).continuousAt

lemma tor (h : TestForce d a f) (t : ℝ) :
    TorBall (sob (1 - 1)) (copies f t) (cost (core d) f t) := by
  have hp := per f t (mem_univ _)
  have hc := ((h.smooth firm 0 univ).space (mem_univ t)).continuous
  have fc : Continuous (fun x => f (tx t x)) := h.cd.continuous.comp
    ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id))
  have eq : EqOn (copies f t) (fun x => f (tx t x)) (Metric.closedBall 0 (1 / 2)) := by
    rw [← closure_ball _ (by norm_num)]
    refine EqOn.closure (fun x hx => PDE.periodize4_eq f ?_) hc fc
    rw [sp_tx]
    exact mem_ball_zero_iff.mp hx
  rw [sub_self, sob_zero]
  refine torBall_of_integral hp hc (cost_nonneg ..) (le_of_eq ?_)
  rw [← (hp.map (fun y => ‖y‖ ^ 2)).integral_closedBall 0, cost_sq]
  exact (setIntegral_congr_fun measurableSet_closedBall (fun x hx =>
    congrArg (fun y => ‖y‖ ^ 2) (eq hx))).trans
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_closedBall.nullMeasurableSet
      (core_cell firm) (.of_forall fun x hx => by
        have z : f (tx t x) = 0 := by_contra fun hn =>
          hx.2 (by simpa only [sp_tx] using (h.support _ hn).1)
        simp [z]))

omit firm in
lemma back_early (h : TestForce d a f) {A t : ℝ} (hA : A ≤ a) (ht : a ≤ t) (δ : ℝ) :
    back δ A (cost (core d) f) t = back δ a (cost (core d) f) t := by
  rw [back, back, intervalIntegral.integral_of_le (hA.trans ht), intervalIntegral.integral_of_le ht]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
    (Ioc_subset_Ioc_left hA) (.of_forall fun s hs => ?_)
  have z (x) : f (tx s x) = 0 :=
    by_contra fun hn => hs.2 ⟨by simpa only [tx_zero] using (h.support _ hn).2.2, hs.1.2⟩
  simp [cost, z]

end TestForce
end

/-! ## Short-window echo price -/

open Branching.Ha SmoothBranching.Ha

def listen (d : Deck) (ξ : Dial) (u : State) : Echo SymIx :=
  fun v => (d.lag ξ u (Ground.curry v)).uncurry

/-- Start of sensing window. -/
def seam (d : Deck) (t : ℝ) : ℝ := slabNo d.setup.span t * d.setup.span

def Proper (d : Deck) (a : ℝ) : Prop :=
  ∀ t ≥ a, a ≤ seam d t

section

variable (firm : d.Firm q m)
include firm

lemma seam_le (t : ℝ) : seam d t ≤ t :=
  slabNo_le firm.periodic.span_pos t

lemma proper (t : ℝ) : Proper d (seam d t) :=
  fun _ hs => mul_le_mul_of_nonneg_right (Int.cast_le.mpr (Int.le_floor.mpr
    ((le_div_iff₀ firm.periodic.span_pos).mpr hs))) firm.periodic.span_pos.le

lemma seam_cost (t : Hy ℝ) : t - seam d t ≲ 1 :=
  bound_one_iff.mpr ⟨_, .of_forall ((abs_of_nonneg (sub_nonneg.mpr (seam_le firm t))).le.trans
    (sub_le_iff_le_add'.mpr (lt_slabNo_add firm.periodic.span_pos t).le))⟩

omit firm in
lemma near_bound {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {x : Hy E} {y : E} (hp : p.Valid) (h : x - y ≺₀g[p] 1) (hy : p.mem y) : x ≲g[p] 1 := by
  obtain ⟨C, hC⟩ := hy
  have hl : y ≲g[p] 1 := ⟨_, .of_forall hC, Budget.base.of_bound (.const C)⟩
  exact (EvValid.add (.of_forall hp) h.bound hl).congr (.of_forall (sub_add_cancel ..))

lemma dial (forecast : d.Forecast W ξ u) : ξ ≲g[slotsGauge] 1 :=
  near_bound slotsGauge_valid forecast.close.dial (firm.valid.mem_slots firm.periodic)

lemma min_q : W ≤ q :=
  (by decide : W ≤ 100 * W).trans firm.large

omit firm in
lemma smooth (forecast : d.Forecast W ξ u) : Ev (u.Class 1 univ) :=
  forecast.ext.mono fun h =>
    let ⟨_, h⟩ := h.iso
    Iso_class (Iso_of_le h (by decide)) isOpen_univ

lemma jb (forecast : d.Forecast W ξ u) : JB univ 1 1 u.uncurry := by
  obtain ⟨C, hC, b⟩ := near_bound Iso_valid forecast.close.state
    (firm.ext.iso.imp fun _ h => Iso_of_le h ((by decide : 1 ≤ W).trans (min_q firm)))
  exact fun x _ => ⟨(smooth forecast).mono (fun h => h.at (mem_univ _)),
    (Budget.base.of_bound <| .of_le (.of_forall (jnorm_nonneg ..))
      ((hC.and (smooth forecast)).mono fun ⟨h, c⟩ =>
        ((Iso_jnorm_iff .univ c).mp h).2 x trivial)).trans b⟩

omit firm in
lemma caught {v : Row} {a b t : ℝ} (ha : Proper d a) (ht : t ∈ Icc a b)
    (hv : SmoothTwo (slab (core d) a b) v) : d.Caught (Ground.curry v) t := by
  intro s hs y hy
  rw [uncurry_curry]
  exact (hv _ (tx_mem_txProd.mpr
    ⟨⟨(ha t ht.1).trans hs.1, hs.2.trans ht.2⟩, inner hy⟩)).of_le (by decide)

variable [CableAPI] (forecast : d.Forecast W ξ u) {a b : Hy ℝ}
include forecast

lemma hears (ha : Ev (Proper d a)) :
    Ev (Hears (slab (core d) a b) d.h (listen d ξ u)) := by
  filter_upwards [ha, smooth forecast] with i ha hc
  have h : ContDiff ℝ 1 u.uncurry :=
    contDiff_iff_contDiffAt.mpr fun _ => hc.at (mem_univ _)
  exact ⟨fun v _ => (firm.cable.delay_cont ξ (Ground.curry v) h).continuousOn,
    fun v _ x hx neg => firm.cable.delay_collar ξ u (Ground.curry v)
      (core_cell firm hx.2) (.inr (neg.trans (by norm_num))),
    fun _ _ hv hw x hx => congrFun (firm.cable.delay_add ξ h
      (caught ha hx.1 hv) (caught ha hx.1 hw)) (sp x),
    fun c v _ x _ => congrFun (congrFun (firm.cable.delay_smul ξ u (Ground.curry v) c) _) _⟩

lemma audible (ha : Ev (Proper d a)) (hab : Ev (a ≤ b)) :
    Audible (slab (core d) a b) d.h (listen d ξ u) := by
  have h := hears (b := b) firm forecast ha
  refine ⟨h, fun κ hκ v hv _ hw => ?_⟩
  have vc : Ev (ContinuousOn v (slab (core d) a b)) :=
    hv.mono (fun g x hx => (g x hx).continuousAt.continuousWithinAt)
  refine weighted_echo compact hab hκ vc (filter_all _ => (¡h).cont _ ¡hv)
    (fun t ht => ⟨seam d t, (filter_all _ => ⟨(¡ha) _ (¡ht).1, seam_le firm _⟩),
      seam_cost firm t, sq_spatial compact fun x _ => ?_⟩) hw
  simp only [listen, uncurry_tx]
  refine firm.cable.delay (a := seam d t) (dial firm forecast) (jb firm forecast)
    (.of_forall le_rfl) (filter_all _ => caught ¡ha ¡ht ¡hv) ?_ x
  apply GBound.of_ball
  filter_upwards [ha, ht, vc] with i ha ht vc
  rw [← Measure.restrict_congr_set (core_ae firm)]
  exact tape_prod compact (vc.mono (slab_sub (ha t ht.1) ht.2))

end

/-! ## Reading the machine equation -/

open SmoothBranching.WJ (LC)
open Phase.Residual (Test Force)

/-- The actual delay does not change with the potential replacement. -/
lemma act (d : Deck) (ξ : Dial) (u : State) (L : Ground (LC SymIx ℝ)) (v : State) :
    op L.uncurry (listen d ξ u) v.uncurry =
      (Deck.hit L v + d.lag ξ u v).uncurry := by
  unfold Phase.Residual.op listen
  rw [curry_uncurry]
  funext x
  change (L.uncurry x).resid (WJ.j2 v.uncurry x) + _ = _
  rw [← uncurry_j2]
  rfl

lemma raw (d : Deck) (ξ : Dial) (u v : State) :
    (d.mild ξ u).raw v = Deck.hit (d.mild ξ u).lc v + d.lag ξ u v := by
  simp only [Machine.raw, show (d.mild ξ u).damp = 0 from rfl, He.Damp.zero_op, add_zero]
  congr 1
  exact funext fun _ => funext fun _ => WaveChoice.op_actual ..

lemma lc_cont {I : Type} [Fintype I] {l : Machine I} {c : Shop} {r : ℝ} {T : Set ℝ}
    (h : l.Ready c r T) {t} (ht : t ∈ T) : Continuous (l.lc t) := by
  obtain ⟨_, h⟩ := h
  have m : Continuous (fun z : LC I ℂ =>
      (z.1, fun i => (z.2.1 i).map Complex.re, z.2.2.map Complex.re)) := by
    fun_prop
  exact m.comp (h.path.tor t ht).continuous

lemma equation [RunAPI] [CableAPI]
    (firm : d.Firm q m) {ξ : Dial} {u : State} (hc : u.Class 1 univ)
    {r s : ℝ} {T : Set ℝ} {v F : State}
    (h : (d.mild ξ u).Ready d.shop r T)
    (win : (d.mild ξ u).Window T)
    (hF : F.Class 0 T) (hv : (d.mild ξ u).Sol d.shop s T F v)
    {x : V 4} (hx : x 0 ∈ T) (hy : sp x ∈ core d) :
    op (d.mild ξ u).lc.uncurry (listen d ξ u) v.uncurry x = F.uncurry x := by
  let t := x 0
  have wl := hv.eqn t hx
  rw [h.op_eq win hv.smooth hx, raw] at wl
  have cl : Continuous (d.lag ξ u v t) := by
    have ct := firm.cable.delay_cont ξ v
      (contDiff_iff_contDiffAt.mpr fun _ => hc.at (mem_univ _))
    have cx : Continuous (tx t : V 3 → V 4) :=
      (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def, uncurry_tx] using ct.comp cx
  have sub : d.center ⊆ d.shop.out := Deck.center_out
  rw [act]
  rw [← closed_core firm] at hy
  refine ((wl.mono sub).closure ?_ (hF.space hx).continuous) hy
  exact (((LC.resid_cd (n := 0)).continuous.comp ((lc_cont h hx).prodMk
    ((hv.smooth.j2 (k := 0)).space hx).continuous)).add cl)

/-! ## Baseline solution with the mild potential

For the physical wave equation with the replaced potential, solve in high
regularity on a wider slab. At the same time use a low level grid to
estimate the solution by a convolution in time (with delay included).
-/

/-- The baseline solution for compact interior force, through both ends
of the time interval. -/
structure Baseline (d : Deck) (ξ : Dial) (u : State) (α C a b : ℝ)
    (f : Row) (v : State) : Prop where
  cd : v.Class 6 (Icc a b)
  safe : ∀ t ∈ Icc a b, d.shop.Safe t (v t)
  eqn : EqOn (op (d.mild ξ u).lc.uncurry (listen d ξ u) v.uncurry)
    f (slab (core d) a b)
  price (t) (ht : t ∈ Icc a b) :
    Phase.gauge 1 (v.pair t) (Machine.toll d.P α C * back (-α) a (cost (core d) f) t)

lemma baseline [RunAPI] [GridAPI] [CableAPI] (firm : d.Firm q m)
    {ξ : Dial} {u : State} (hc : u.Class 1 univ)
    (svc : d.Service (d.mild ξ u)) {α C a b : ℝ}
    (grid : (d.mild ξ u).Grid d.shop d.P 1 univ α C) (hab : a ≤ b)
    {f : Row} (hf : TestForce d a f) :
    ∃ v, Baseline d ξ u α C a b f v := by
  obtain ⟨i, hi⟩ := exists_int_lt (a / d.P)
  have early := (lt_div_iff₀ grid.period).mp hi
  have wide := ((early.trans_le hab).trans (lt_add_one b))
  have align := grid.aligned.int_mul i
  let T := Icc (i * d.P) (b + 1)
  have ready := svc.ready.mono (subset_univ T)
  have can := ready.can (s := 10000) (.inl (by norm_num))
  have level : (20 : ℝ) ≤ 10000 := by norm_num
  obtain ⟨v, sol, init⟩ :
      ∃ v, (d.mild ξ u).Sol d.shop 10000 T (copies f) v ∧ v.pair (i * d.P) = 0 :=
    ⟨_, can.solve wide align level Shop.state_valid.zero_mem (hf.force firm wide _)⟩

  have sub : Icc a b ⊆ Ioo (i * d.P) (b + 1) :=
    fun _ ht => ⟨early.trans_le ht.1, ht.2.trans_lt (lt_add_one _)⟩
  have sub' : Icc a b ⊆ T := sub.trans Ioo_subset_Icc_self
  refine ⟨v, (svc.boot _ _ _ _ align wide (fun _ _ => TestForce.per f _ (mem_univ _))
    (hf.smooth firm _ _) sol).mono sub, fun _ ht => (sol.fits _ (sub' ht)).1.2, ?_, ?_⟩
  · exact fun x hx => (equation firm hc ready (Delay.window_Icc align)
      (hf.smooth firm _ _) sol (sub' hx.1) hx.2).trans (TestForce.eq_core firm hx.2)

  intro t ht
  have hx : Phase.gauge 1 (v.pair (i * d.P)) 0 := init.symm ▸ Phase.gauge_valid.zero
  have price := GridAPI.weigh grid (subset_univ _) (sub' ht).1
    ((div_le_iff₀ grid.period).mp (Int.le_ceil _))
    ((sol.of_le level).mono (Icc_subset_Icc_right (sub' ht).2)) hx
    (Shop.force_mem_erase (hf.force firm (sub ht).1 _))
    (cost_cont compact hf.cd.continuous.continuousOn) (fun t _ => hf.tor firm t)
  rw [← hf.back_early early.le ht.1, back]
  simp only [neg_mul, neg_mul_eq_mul_neg, neg_sub]
  simpa only [mul_zero, zero_add] using price

lemma test_force {a b : ℝ} {f : Row}
    (hf : Force {x | x ∈ Phase.cylinder d.R a b ∧ 0 ≤ d.h x} f) :
    TestForce d a f := by
  refine ⟨hf.cd, fun x hx => ?_⟩
  have hi := hf.support (subset_closure hx)
  have e := interior_subset hi
  have mem : x 0 ∈ interior (Icc a b) := interior_mono
    (image_subset_iff.mpr fun _ h => h.1.1)
    ((isOpenMap_eval 0).image_interior_subset _ (mem_image_of_mem _ hi))
  rw [interior_Icc] at mem
  exact ⟨e.1.2, e.2, mem.1⟩

variable {a b : Hy ℝ}

lemma Baseline.retarded [RegAPI] (firm : d.Firm q m)
    {α C : ℝ} (hd : δ < -α) (hab : Ev (a ≤ b))
    {f : Hy Row} (hf : Ev (TestForce d a f)) (hw : weight δ f ≲g[L2 volume] 1)
    {v : Hy State} (hv : Ev (Baseline d ξ u α C a b f v)) :
    Ev (Test d.R a b d.h v.uncurry) ∧
    weight δ (WJ.j1 v.uncurry) ≲g[Sq (slab (core d) a b)] 1 := by
  have hc := hv.mono fun h => h.cd.of_le (by decide : 1 ≤ 6)
  have price (t : Hy ℝ) (ht : Ev (t ∈ Icc a b)) :
      v.j1 t ≲g[Sq (core d)] back (-α) a (cost (core d) f) t :=
    (phase_sq firm hc ht (filter_all _ => (¡hv).price _ ¡ht)).trans
      (Budget.base.of_bound (Bound.const_mul _ Bound.rfl))
  constructor
  · have pa := price a (hab.mono left_mem_Icc.mpr)
    simp only [back.initial] at pa
    have z := zero_core firm ((hc.and hab).mono fun ⟨c, h⟩ =>
      ((c.j1 (k := 0)).space (left_mem_Icc.mpr h)).continuous.continuousOn) pa
    filter_upwards [hv, z] with i h z
    exact ⟨fun x hx => (h.cd.at hx.1).of_le (by decide),
      fun x hx hn => h.safe _ hx.1 _ (show d.h (tx _ _) < 0 from by simpa),
      fun x hx e => by rw [← uncurry_j1, Ground.uncurry, e]; exact z hx.2⟩
  · exact weighted_response compact hab hd (hf.mono fun h => h.cd.continuous.continuousOn)
      (hc.mono fun c x hx => (WJ.j1_cd (m := 0)
        (c.at hx.1) (by decide)).continuousAt.continuousWithinAt)
      (fun t ht => (price t ht).congr (.of_forall (slice_j1 _ _).symm)) hw.lrestrict

/-! ## Chamber estimate applied -/

open Phase.Residual (Suitable Mild Theory)

lemma suitable (h : Audible (slab (core d) a b) d.h e) :
    Ev (Suitable d.R a b d.h e) :=
  h.hears.mono fun hh =>
    ⟨fun u hu => ⟨hh.cont u hu.cd, hh.silent u hu.cd⟩,
      fun u v hu hv => hh.add u v hu.cd hv.cd,
      fun t u hu => hh.smul t u hu.cd⟩

lemma bounded (h : Audible (slab (core d) a b) d.h e) {κ : Hy ℝ}
    (hk : ∃ K : ℝ, 0 ≤ K ∧ Ev (κ ≤ K)) :
    Phase.Residual.Bounded d.R a b d.h κ e :=
  fun u hu _ => h.cost κ hk u (hu.mono fun t => t.cd)

section
open scoped SmoothBranching.Ultra.Grow

variable [RegAPI] [RunAPI] [GridAPI] [CableAPI]
  (firm : d.Firm q m) (forecast : d.Forecast W ξ u)

include firm forecast

lemma startup [Theory]
    {z : Hy (Phase.Glass SymIx)} {t : ℝ} (c : d.Crystal ω ξ u z t) (ht : δ < t)
    (p : d.Ballast m W ξ u) {α C : ℝ} (hd : δ < -α)
    (grid : Ev ((d.mild ξ u).Grid d.shop d.P 1 univ α C))
    (ha : Ev (Proper d a)) (hab : Ev (a < b)) :
    Startup (core d) a b (d.lc ξ u).uncurry d.h (listen d ξ u) δ (ω.K ^ 10) := by
  have aud := audible firm forecast ha (hab.mono le_of_lt)
  have plus := hab.mono (fun h => (h.trans (lt_add_one _)).le)
  have mild : Mild ω (d.lc ξ u).uncurry z d.R a b d.h δ
      (fun x => (d.refLC.uncurry x).c) (listen d ξ u) := by
    refine ⟨fun x _ => ⟨p.surface.substrate x, p.surface.cost x⟩,
      fun x hx => c.close x (hx.mono fun h => ⟨h.1.2, h.2⟩), suitable aud, .const _,
      bounded aud (audible_upper _),
      bounded (audible firm forecast ha plus) (audible_upper _),
      bounded aud ⟨0, le_rfl, ω.K_pos.mono fun h => neg_nonpos.mpr (pow_nonneg h.le _)⟩, ?_⟩
    intro f hf hw
    have test := hf.mono test_force
    obtain ⟨v, hv⟩ := ev_exists.mp
      (filter_all _ => baseline firm ¡(smooth forecast) ¡p.mild ¡grid ¡plus ¡test)
    obtain ⟨t, w⟩ := Baseline.retarded firm hd plus test hw hv
    exact ⟨v.uncurry, (filter_all _ =>
      ⟨¡t, fun x hx => ⟨(¡hv).cd.at hx.1, (¡hv).eqn hx⟩⟩), w⟩

  refine ⟨aud, fun x _ => ?_, fun v cd hn init r hw => ?_⟩
  · have s := p.surface.substrate x
    obtain ⟨_, _, l⟩ := s.sound.limit
    obtain ⟨C, _, b⟩ := l.bounded
    exact ⟨s.cd.mono (fun h => h.of_le (by decide)),
      bound_one_iff.mpr ⟨C, b.mono fun h => by rw [abs_norm]; exact h.le⟩, s.b⟩
  · exact (Theory.estimate (c.chamber hab ht) mild v
      (filter_all _ => ⟨¡cd, ¡hn, ¡init⟩) r hw).2.trans
      (Budget.base.of_bound (by ugrow [ω.K_sub]))

lemma past [Theory] [PaladinAPI] [ChamberAPI] (portal : d.Portal ω ξ u) :
    ∃ δ : ℝ, Past d ω ξ u (listen d ξ u) δ := by
  have p := PaladinAPI.ballast firm le_rfl ((min_q firm).trans firm.levels) forecast
  obtain ⟨α, hα, C, g⟩ := p.brisk
  obtain ⟨_, _, c⟩ := ChamberAPI.crystal firm forecast portal
  obtain ⟨δ, dpos, lt⟩ := exists_between (lt_min (neg_pos.mpr hα) c.pos)
  obtain ⟨hd, small⟩ := lt_min_iff.mp lt
  refine ⟨δ, ?_, dpos, fun b t => ?_, ?_⟩
  · obtain ⟨i, s⟩ := p.mild.exists_point
    obtain ⟨_, r⟩ := s.ready
    exact r.shop
  · exact ⟨seam d (min t (b - 1)), .of_forall ((seam_le firm _).trans (min_le_left ..)),
      startup firm forecast c small p hd g (.of_forall (proper firm _))
        (.of_forall (((seam_le firm _).trans (min_le_right ..)).trans_lt (sub_one_lt _)))⟩
  · exact .of_forall fun w => by rw [act, PaladinAPI.delay]; rfl

end

public theorem makePortalAPI [RunAPI] [GridAPI] [CableAPI] [Theory] [PaladinAPI]
    [RegAPI] [ChamberAPI] [ParaPhysAPI] : PortalAPI where
  low firm h portal := (past firm h portal).elim fun _ p => p.low firm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Retarded.makePortalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Retarded
