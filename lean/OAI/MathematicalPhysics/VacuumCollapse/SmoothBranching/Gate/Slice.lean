module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.GrowOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Tactic.ScopedNS

/-!
# Slice estimates and gate regularity bootstrap

One ingredient replacing the higher regularity arguments
in `Aj2.1` and `Ic2.3` of the manuscript:
given the energy step for smooth approximants, induct to bound
all derivatives on slices inside the gate, passing to the
ancient limit. We propagate slow bounds only; we have no need
here for bounds by specific powers of the inverse calendar scale.

To estimate lower jets pointwise we use an elementary spatial
Sobolev inequality on each smaller gate, losing three derivatives.
This allows use of products with one high offending factor measured
in mean square.

We prove the slice estimate first, then give the bootstrap in
`Gate.Boot` and `makeBootAPI`.

## An elementary Sobolev bound on slices

For a jet norm of order `m`, get pointwise control by the integral of
the jet norm of order `m + n`, working on an `n`-dimensional cube.
The derivatives are in the ambient space; we only need to differentiate
in directions along the slice to convert integral to pointwise bounds.

* First a line estimate: along an interval of length `r`, if the size of a
  function and that of its derivative are bounded by `B`, then the sup
  is bounded by `(1 + 1/r)` times the integral of `B`.
* Propagate this estimate through the cube by marginal integrals
  (compare mathlib's `Analysis.FunctionalSpaces.SobolevInequality`).
* In particular this applies on spatial cubes in a single time slice.
* In the periodic setting, state also the squared version by Jensen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

open Extensions

set_option autoImplicit false

section

open Function _root_.Filter MeasureTheory _root_.Set
open scoped _root_.ContDiff

namespace Cube

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem line {a b : ℝ} (hab : a < b) {f : ℝ → E} {B : ℝ → ℝ}
    (hc : ContinuousOn B (Icc a b))
    (hf : ∀ x ∈ Icc a b,
      DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ B x ∧ ‖deriv f x‖ ≤ B x)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖f s‖ ≤ ((b - a)⁻¹ + 1) * ∫ x in Icc a b, B x := by
  have hi := hc.integrableOn_Icc (μ := volume)
  let A := ∫ x in Icc a b, B x
  -- The total change is at most A.
  have osc {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h : x ≤ y) :
      ‖f y - f x‖ ≤ A := by
    have sub := Icc_subset_Icc hx.1 hy.2
    have hd : DifferentiableOn ℝ f (Icc x y) :=
      fun _ hz => (hf _ (sub hz)).1.differentiableWithinAt
    refine (norm_sub_le_integral_of_norm_deriv_le_of_le h hd.continuousOn
      (hd.mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun _ hz => (hf _ (sub (Ioo_subset_Icc_self hz))).2.2)
      ((hc.mono sub).intervalIntegrable_of_Icc h)).trans ?_
    rw [intervalIntegral.integral_of_le h]
    exact setIntegral_mono_set hi
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ hz =>
        (norm_nonneg _).trans (hf _ hz).2.1)
      (Ioc_subset_Icc_self.trans sub).eventuallyLE
  rw [add_mul, one_mul, ← sub_le_iff_le_add, le_inv_mul_iff₀ (sub_pos.mpr hab)]
  have lower (x) (hx : x ∈ Icc a b) : ‖f s‖ - A ≤ B x := by
    refine le_trans ?_ (hf _ hx).2.1
    rw [sub_le_comm]
    refine (norm_sub_norm_le ..).trans ?_
    rcases le_total x s with h | h
    · exact osc hx hs h
    · rw [norm_sub_rev]
      exact osc hs hx h
  simpa only [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul] using
    setIntegral_mono_on (integrable_const _) hi measurableSet_Icc lower

end Line

variable {ι : Type*} {a b : ι → ℝ}

private theorem maps [DecidableEq ι] {x : ι → ℝ} (hx : x ∈ Icc a b) (i : ι) :
    MapsTo (update x i) (Icc (a i) (b i)) (Icc a b) := by
  intro t ht
  constructor
  · intro j
    by_cases h : j = i
    · rw [h, update_self]; exact ht.1
    · rw [update_of_ne h]; exact hx.1 j
  · intro j
    by_cases h : j = i
    · rw [h, update_self]; exact ht.2
    · rw [update_of_ne h]; exact hx.2 j

variable [Fintype ι]

-- A bound propagates through the cube by integrating one coordinate at a time.

private theorem propagate [DecidableEq ι] {F : ℕ → (ι → ℝ) → ℝ}
    (hn : ∀ k x, 0 ≤ F k x)
    (hc : ∀ k ≤ Fintype.card ι, ContinuousOn (F k) (Icc a b))
    (hstep : ∀ k < Fintype.card ι, ∀ i, ∀ x ∈ Icc a b,
      F k x ≤ ∫ t in Icc (a i) (b i), F (k + 1) (update x i t))
    {x : ι → ℝ} (hx : x ∈ Icc a b) :
    F 0 x ≤ ∫ y in Icc a b, F (Fintype.card ι) y := by
  let G k := (Icc a b).indicator (fun x => ENNReal.ofReal (F k x))
  have hm (k) (hk : k ≤ Fintype.card ι) : Measurable (G k) := by
    classical
    unfold G
    rw [← piecewise_eq_indicator]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hc _ hk)).measurable_piecewise
      continuousOn_const measurableSet_Icc
  have lineStep (k) (hk : k < Fintype.card ι) (i y) :
      G k y ≤ ∫⁻ t, G (k + 1) (update y i t) := by
    by_cases hy : y ∈ Icc a b
    · rw [show G k y = ENNReal.ofReal (F k y) from indicator_of_mem hy _]
      refine (ENNReal.ofReal_le_ofReal (hstep k hk i y hy)).trans ?_
      have hu := (contDiff_update (𝕜 := ℝ) 1 y i).continuous
      have h := (hc (k + 1) hk).comp' hu.continuousOn (maps hy i)
      rw [ofReal_integral_eq_lintegral_ofReal h.integrableOn_Icc (.of_forall fun _ => hn ..)]
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc ?_)).trans
        (lintegral_mono' Measure.restrict_le_self (le_refl _))
      intro t ht
      unfold G
      rw [indicator_of_mem (maps hy i ht)]
    · rw [show G k y = 0 from indicator_of_notMem hy _]
      exact zero_le
  let μ := fun _ : ι => (volume : Measure ℝ)
  have iter (s : Finset ι) : G 0 x ≤ (∫⋯∫⁻_s, G s.card ∂μ) x := by
    induction s using Finset.induction with
    | empty => rw [lmarginal_empty, Finset.card_empty]
    | @insert i s hi ih =>
      have hk := Finset.card_le_univ (insert i s)
      rw [Finset.card_insert_of_notMem hi] at hk ⊢
      rw [lmarginal_insert' _ (hm _ hk) hi]
      exact ih.trans (lmarginal_mono (lineStep _ hk i) x)
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (hn _))).mp
  rw [ofReal_integral_eq_lintegral_ofReal ((hc _ le_rfl).integrableOn_compact isCompact_Icc)
    (.of_forall (hn _))]
  simpa only [lmarginal_univ, Finset.card_univ, G,
    indicator_of_mem hx, lintegral_indicator measurableSet_Icc] using! iter Finset.univ

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jet_line {a b : ℝ} (hab : a < b)
    {p : ℝ → X} (hp : Differentiable ℝ p) (hd : ∀ t, ‖deriv p t‖ ≤ 1)
    {f : X → E} {m : ℕ}
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) f (p t))
    {s : ℝ} (hs : s ∈ Icc a b) :
    jnorm m f (p s) ≤ ((b - a)⁻¹ + 1) * ∫ t in Icc a b, jnorm (m + 1) f (p t) := by
  have hc : ContinuousOn (fun t => jnorm (m + 1) f (p t)) (Icc a b) :=
    fun t ht => ((hf t ht).continuousAt_jnorm.comp (hp t).continuousAt).continuousWithinAt
  refine jnorm_le_iff.mpr fun j hj =>
    line hab (f := iteratedFDeriv ℝ j f ∘ p) hc (fun t ht => ?_) hs
  have cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j f) (p t) :=
    (hf t ht).iteratedFDeriv_right (by
      rw [add_comm, ← Nat.cast_add_one]
      exact Nat.cast_le.mpr (Nat.succ_le_succ hj))
  have h := (cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (hp t).hasDerivAt
  refine ⟨h.differentiableAt, iteratedFDeriv_le_jnorm (Nat.le_succ_of_le hj), ?_⟩
  rw [h.deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_fderiv_iteratedFDeriv]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hd t)).trans
    (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hj))

/-- Estimate a jet pointwise from the integral of a higher jet over a cube
of side `r`. One may evaluate on a slice parametrized by a differentiable
map `p` with derivative of norm at most one (such as the inclusion of a
spatial slice). -/
public theorem estimate {r : ℝ} (hr : 0 < r) (hab : ∀ i, b i - a i = r)
    {p : (ι → ℝ) → X} (hp : Differentiable ℝ p) (hd : ∀ z, ‖fderiv ℝ p z‖ ≤ 1)
    {f : X → E} {m : ℕ}
    (hf : ∀ z ∈ Icc a b, ContDiffAt ℝ ((m + Fintype.card ι : ℕ) : ℕ∞ω) f (p z))
    {x} (hx : x ∈ Icc a b) :
    jnorm m f (p x) ≤ (r⁻¹ + 1) ^ Fintype.card ι *
      ∫ z in Icc a b, jnorm (m + Fintype.card ι) f (p z) := by
  classical
  -- Weight to absorb the line estimate cost.
  let C := r⁻¹ + 1
  have hC : 0 ≤ C := add_nonneg (inv_nonneg.mpr hr.le) zero_le_one
  have hc (k) (hk : k ≤ Fintype.card ι) :
      ContinuousOn (fun z => jnorm (m + k) f (p z)) (Icc a b) := by
    intro z hz
    have h := (hf z hz).of_le (Nat.cast_le.mpr (Nat.add_le_add_left hk m))
    exact (h.continuousAt_jnorm.comp (hp z).continuousAt).continuousWithinAt
  let F (k : ℕ) (z) := C ^ k * jnorm (m + k) f (p z)
  have hz : F 0 x = jnorm m f (p x) := by simp only [F, pow_zero, one_mul, Nat.add_zero]
  rw [← hz, ← integral_const_mul]
  refine propagate (F := F)
    (fun _ _ => mul_nonneg (pow_nonneg hC _) (jnorm_nonneg ..))
    (fun k hk => continuousOn_const.mul (hc k hk)) ?_ hx
  intro k hk i z hz'
  have hg : Differentiable ℝ (update z i) := fun t => (hasDerivAt_update z i t).differentiableAt
  have hpg (t) : ‖deriv (p ∘ update z i) t‖ ≤ 1 := by
    rw [((hp _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update z i t)).deriv]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hd _
  have hmk : m + k + 1 ≤ m + Fintype.card ι := Nat.add_le_add_left hk _
  have hline := jet_line (sub_pos.mp ((hab i).symm ▸ hr))
    (hp.comp hg) hpg
    (fun _ ht => (hf _ (maps hz' i ht)).of_le (Nat.cast_le.mpr hmk))
    ⟨hz'.1 i, hz'.2 i⟩
  rw [comp_apply, update_eq_self, hab i] at hline
  unfold F
  rw [integral_const_mul, pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hline (pow_nonneg hC _)

end Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On one spatial slice. -/
public theorem cube_spatial {r t : ℝ} (hr : 0 < r)
    {a b : V 3} (hab : ∀ i, b i - a i = r)
    {m : ℕ} {u : V 4 → E}
    (hu : ∀ z ∈ Icc a b, ContDiffAt ℝ ((m + 3 : ℕ) : ℕ∞ω) u (tx t z))
    {x} (hx : x ∈ Icc a b) :
    jnorm m u (tx t x) ≤ (r⁻¹ + 1) ^ 3 * ∫ z in Icc a b, jnorm (m + 3) u (tx t z) := by
  have hp : Differentiable ℝ (tx t : V 3 → V 4) :=
    (differentiable_const _).tx differentiable_id
  have hl : LipschitzWith 1 (tx t : V 3 → V 4) := by
    refine LipschitzWith.of_dist_le_mul fun _ _ => ?_
    rw [NNReal.coe_one, one_mul, dist_tx, dist_self, max_eq_right dist_nonneg]
  exact Cube.estimate hr hab hp (fun _ => norm_fderiv_le_of_lipschitz ℝ hl) hu hx

open PDE

variable (E)

/-- Spatial Sobolev bound for periodic functions on a slab. -/
public theorem slice_sobolev (m : ℕ) :
    ∃ C > 0, ∀ (I : Set ℝ) (u : V 4 → E), IsOpen I →
      ContDiffOn ℝ ∞ u (slab I) → PerOn I u →
      ∀ x ∈ slab I, jnorm m u x ^ 2 ≤
        C * ∫ z, jnorm (m + 3) u (tx (x 0) z) ^ 2 ∂vol := by
  let A := ((1 : ℝ)⁻¹ + 1) ^ 3
  refine ⟨A ^ 2, by unfold A; positivity, fun I u ho hu hp x hx => ?_⟩
  have cd (z : V 3) : ContDiffAt ℝ ((m + 3 : ℕ) : ℕ∞ω) u (tx (x 0) z) :=
    (hu.contDiffAt ((isOpen_slab ho).mem_nhds (show tx (x 0) z ∈ slab I from hx))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  -- Periodicity moves the point into the cube.
  have jp : PerOn I (jnorm m u) := by
    refine .mk fun y hy n => ?_
    rw [← jnorm_comp_add_right]
    exact jnorm_congr (hp.eventuallyEq ho hy n)
  obtain ⟨y, hy, heq⟩ := (jp (x 0) hx).exists_mem_cube (sp x)
  change jnorm m u (tx (x 0) y) = jnorm m u (tx (x 0) (sp x)) at heq
  rw [tx_sp] at heq
  let F z := jnorm (m + 3) u (tx (x 0) z)
  have h : jnorm m u x ≤ A * ∫ z, F z ∂vol := by
    rw [← heq]
    exact cube_spatial zero_lt_one (fun _ => sub_zero 1) (fun z _ => cd z) hy
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun z =>
    (cd z).continuousAt_jnorm.comp (continuousAt_const.tx continuousAt_id)
  -- Jensen.
  refine (pow_le_pow_left₀ (jnorm_nonneg ..) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((convexOn_pow 2).map_integral_le (continuousOn_id.pow 2) isClosed_Ici
      (.of_forall fun _ => jnorm_nonneg ..)
      (integrable_vol cf) (integrable_vol (cf.pow 2)))
    (sq_nonneg _)

end

/-! ## Regularity bootstrap -/

open _root_.Filter _root_.Set MeasureTheory
open scoped Topology _root_.ContDiff

attribute [local irreducible] jnorm

/-! ### Sobolev inside a smaller gate -/

namespace Boot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Band} {R : Region} {m k : ℕ} {r : ℝ}

-- Uniform collar by periodicity.

private theorem collar (R : Region) (hr : 0 < r) :
    ∃ δ > 0, ∀ x y, r ≤ R.rho x → dist x y ≤ δ → r / 2 ≤ R.rho y := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp
    (R.cell_compact.uniformContinuousAt_of_continuousAt R.rho
      (fun _ _ => R.smooth.continuous.continuousAt)
      (Metric.dist_mem_uniformity (half_pos hr)))
  refine ⟨δ / 2, half_pos hδ, fun x y hx hd => ?_⟩
  obtain ⟨n, hn⟩ := R.exists_add_zsmul_mem_cell (show x ∈ R.K from hr.le.trans hx)
  have hp : dist (x + n • R.step) (y + n • R.step) < δ :=
    (dist_add_right ..).trans_lt (hd.trans_lt (half_lt_self hδ))
  have hf : dist (R.rho x) (R.rho y) < r / 2 := by
    rw [← R.periodic.zsmul n x, ← R.periodic.zsmul n y]
    exact h hp hn
  linarith only [hx, (Real.sub_le_dist ..).trans hf.le]

variable {u : ℕ → V 4 → E}

private theorem jet_cont (h : Tame b R u) (k n : ℕ) :
    ∀ x ∈ b.zone R 0 n, ContinuousAt (jnorm k (u n)) x :=
  fun _ hx => ((h.smooth _ _ hx).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm

/-- Sobolev step: if all jets through order `m ≥ k + 3` have slow growth in mean square,
then through order `k` they also have slow growth pointwise. Use a larger
gate (margin `r / 2`) for the integral bound. -/
private theorem slower (h : Tame b R u) (hk : k + 3 ≤ m)
    (hs : SlowSq b R (fun n => jnorm m (u n))) (hr : 0 < r) :
    SlowOn (b.zone R r) (fun n => jnorm k (u n)) := by
  have hr' := half_pos hr
  obtain ⟨δ, hδ, collar'⟩ := collar R hr
  let C := (δ⁻¹ + 1) ^ 3
  let e (n : ℕ) (x : V 4) := 1 + jnorm m (u n) x
  have he : SlowSq b R e := (SlowSq.const 1).add hs
  -- Slow bound for a quantity that will majorize the lower-order jets.
  have hbound : SlowOn (b.zone R r)
      (fun n x => C * ∫ z in R.slice (r / 2) (x 0), e n (tx (x 0) z) ^ 2) :=
    SlowOn.mul (SlowOn.const C)
      ((he.slow _ hr').comp (m := principal {p : ℕ × V 4 | p.2 ∈ b.zone R r p.1})
        (r := fun p => (p.1, p.2 0))
        (tendsto_principal_principal.mpr fun _ hp => hp.1))
  refine hbound.of_le (fun n x hx => ?_)
  let t := x 0
  have ht : t ∈ b.times n := hx.1
  -- Place a cube in the larger gate.
  let a := sp x
  let a' : V 3 := fun i => a i + δ
  have haa : ∀ i, a' i - a i = δ := fun _ => add_sub_cancel_left ..
  have ha : a ∈ Icc a a' := ⟨le_rfl, fun _ => le_add_of_nonneg_right hδ.le⟩
  have sub : Icc a a' ⊆ R.slice (r / 2) t := by
    intro z hz
    apply collar' x _ hx.2
    rw [← tx_sp x, dist_tx, show x 0 = t from rfl, dist_self, max_eq_right dist_nonneg]
    refine (dist_pi_le_iff hδ.le).mpr fun i => ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hz.1 i))]
    exact (sub_le_sub_right (hz.2 i) (a i)).trans_eq (haa i)
  -- The pointwise estimate then follows from slice Sobolev.
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  conv_lhs => rw [← tx_sp x]
  refine (cube_spatial hδ haa
    (fun _ hz => (h.smooth n _ (Band.tx_mem hr'.le ht (sub hz))).of_le
      (WithTop.coe_le_coe.mpr le_top))
    ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hi := (slice_cont (jet_cont h (k + 3) n) hr'.le ht).integrableOn_compact
    (R.slice_compact hr'.le t) (μ := volume)
  refine (setIntegral_mono_set hi (.of_forall fun _ => jnorm_nonneg ..)
    sub.eventuallyLE).trans ?_
  refine integral_mono hi (he.integrable hr'.le ht) (fun z => (jnorm_mono hk).trans ?_)
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right (jnorm_nonneg ..)) two_ne_zero)

private theorem all_sq (h : Tame b R u) (step : Step b R u)
    (m : ℕ) (hm : 12 ≤ m) :
    SlowSq b R (fun n => jnorm m (u n)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact .of_slowOn (jet_cont h _) h.base
  | succ m hm ih =>
    exact step m hm ih (fun _ hr => slower h (by omega) ih hr)

private theorem all_slow (h : Tame b R u) (step : Step b R u)
    (k : ℕ) (hr : 0 < r) :
    SlowOn (b.zone R r) (fun n => jnorm k (u n)) :=
  slower h (le_max_left _ _) (all_sq h step _ (le_max_right ..)) hr

/-! ### Passing to the ancient limit -/

variable {x : V 4}

private theorem in_zone (lo : Tendsto b.lo atTop atBot)
    (hx : x 0 < b.hi) (hxr : r < R.rho x) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, z.2 ∈ b.zone R r z.1 := by
  have h0 : ContinuousAt (fun x : V 4 => x 0) x := (continuous_apply _).continuousAt
  filter_upwards [tendsto_fst.eventually (lo.eventually (eventually_le_atBot (x 0 - 1))),
    tendsto_snd.eventually (h0.eventually (Ioo_mem_nhds (sub_one_lt _) hx)),
    tendsto_snd.eventually
      (R.smooth.continuous.continuousAt.eventually (Ioi_mem_nhds hxr))] with z hl ht hr
  exact ⟨⟨hl.trans ht.1.le, ht.2⟩, le_of_lt hr⟩

variable [FiniteDimensional ℝ E] {v : V 4 → E}

-- Around each target point, fix a margin r and get locally uniform
-- bounds on all derivatives; use the Ascoli lemma.

private theorem tends (h : Tame b R u) (step : Step b R u) (lo : Tendsto b.lo atTop atBot)
    (lim : ∀ x ∈ R.target b.hi, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hx : x ∈ R.target b.hi) :
    TendsCAt ∞ atTop u v x := by
  obtain ⟨r, hr, hxr⟩ := exists_between hx.2
  refine TendsCAt.infty fun k => ?_
  obtain ⟨C, -, bound⟩ := slowOn_iff.mp (all_slow h step (k + 1) hr) 1 zero_lt_one
  let e (y : V 4) := C * Real.exp (1 * |y 0|)
  have ce : Continuous e :=
    continuous_const.mul (continuous_const.mul (continuous_apply _).abs).rexp
  refine TendsCAt.ascoli_of_pointwise (B := e x + 1) ?_
    ((eventually_mem_set.mpr ((R.isOpen_target b.hi).mem_nhds hx)).mono lim)
  filter_upwards [in_zone lo hx.1 hxr,
    tendsto_snd.eventually (ce.continuousAt.eventually (Iio_mem_nhds (lt_add_one (e x))))]
    with z hz hze
  exact ⟨(h.smooth _ _ (b.zone_anti hr.le _ hz)).of_le (WithTop.coe_le_coe.mpr le_top),
    (le_abs_self _).trans ((bound _ _ hz).trans (le_of_lt hze))⟩

end Boot

public theorem makeBootAPI : BootAPI where
  boot {E} _ _ _ {b R u v} h step lo lim := by
    have hv := fun x => Boot.tends (x := x) h step lo lim
    refine ⟨fun x hx => (hv x hx).contDiffAt, fun k r hr =>
      slow_principal_iff.mpr fun ε he => ?_⟩
    -- Pass to the limit in each jet bound.
    obtain ⟨C, hC, bound⟩ := slowOn_iff.mp (Boot.all_slow h step k hr) ε he
    refine ⟨C, hC, fun x hx => ?_⟩
    have ht : Tendsto (fun n => jnorm k (u n) x) atTop (𝓝 (jnorm k v x)) :=
      ((hv x ⟨hx.1, hr.trans_le hx.2⟩).tendsto_jnorm (k := k)
        (WithTop.coe_le_coe.mpr le_top)).comp (tendsto_id.prodMk tendsto_const_nhds)
    refine le_of_tendsto ht.norm ((lo.eventually (eventually_le_atBot (x 0))).mono
      fun n hlo => bound n x ⟨⟨hlo, hx.1⟩, hx.2⟩)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.makeBootAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
