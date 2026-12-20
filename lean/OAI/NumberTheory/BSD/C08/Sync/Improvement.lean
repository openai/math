module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.NumberTheory.BSD.C08.Sync.Statistics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NoncommRing

/-!
# Improvement estimate for synchronization

We improve a uniform approximately-unitary cocycle by applying a polynomial
to the matrices, then averaging paths through a pivot vertex.
After the estimate, we iterate the improvement, using good pivots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split.Sync
open MeasureTheory Filter

variable {A : Type*} [NormedRing A] [StarRing A] {ε : ℝ}

/-- ε-almost unitary. -/
structure Near (ε : ℝ) (x : A) : Prop where
  left : dist 1 (star x * x) ≤ ε
  right : dist 1 (x * star x) ≤ ε

/-- Uniform quality estimate on a set of vertices. -/
structure Valid (U : Set ℕ) (ε : ℝ) (S : ℕ → ℕ → A) : Prop where
  near : ∀ ⦃i j⦄, i ∈ U → j ∈ U → Near ε (S i j)
  path : ∀ ⦃i j k⦄, i ∈ U → j ∈ U → k ∈ U →
    dist (S i j) (S i k * star (S j k)) ≤ ε

theorem Valid.mk' {U : Set ℕ} {S : ℕ → ℕ → A} (d p : ℝ)
    (hs : ∀ i j, star (S i j) = S j i)
    (hd : ∀ i ∈ U, dist 1 (S i i) ≤ d)
    (hp : ∀ ⦃i j k⦄, i ∈ U → j ∈ U → k ∈ U → dist (S i j) (S i k * star (S j k)) ≤ p)
    (dp : d + p ≤ ε) : Valid U ε S := by
  have q {i j} (hi : i ∈ U) (hj : j ∈ U) : dist 1 (S i j * star (S i j)) ≤ ε :=
    (dist_triangle _ _ _).trans ((add_le_add (hd i hi) (hp hi hi hj)).trans dp)
  constructor
  · intro i j hi hj
    refine ⟨?_, q hi hj⟩
    simpa only [← hs i j, star_star] using q hj hi
  · intro i j k hi hj hk
    exact (hp hi hj hk).trans ((le_add_of_nonneg_left (dist_nonneg.trans (hd i hi))).trans dp)

variable [CStarRing A]

theorem norm_le_of_unitary {x : A} (hx : x ∈ unitary A) : ‖x‖ ≤ 1 := by
  cases subsingleton_or_nontrivial A with
  | inl h => rw [Subsingleton.elim x 0, norm_zero]; exact zero_le_one
  | inr h => exact (CStarRing.norm_of_mem_unitary hx).le

theorem dist_path {a b a' b' : A} {α β C : ℝ}
    (ha : dist a a' ≤ α) (hb : dist b b' ≤ β)
    (na : ‖a'‖ ≤ C) (nb : ‖b‖ ≤ C) :
    dist (a * star b) (a' * star b') ≤ C * (α + β) := by
  rw [mul_add, mul_comm C α]
  apply (dist_triangle _ (a' * star b) _).trans
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, ← mul_sub, ← star_sub]
  rw [dist_eq_norm] at ha hb
  exact add_le_add (norm_mul_le_of_le ha ((norm_star _).le.trans nb))
    (norm_mul_le_of_le na ((norm_star _).le.trans hb))

theorem Near.norm_le {x : A} (hx : Near ε x) (hε : ε ≤ 1) : ‖x‖ ≤ 2 := by
  have h : ‖star x * x‖ ≤ 1 + 1 := by
    rw [← dist_zero_left]
    refine (dist_triangle _ 1 _).trans (add_le_add ?_ (hx.left.trans hε))
    rw [dist_zero_left]; exact norm_le_of_unitary (unitary A).one_mem
  rw [CStarRing.norm_star_mul_self] at h
  nlinarith only [h]

variable [NormedAlgebra ℝ A]

private def linStar : A →ₗᵢ[ℝ] A where
  toLinearMap := (AddMonoidHom.toRealLinearMap (starAddEquiv : A ≃+ A).toAddMonoidHom
    continuous_star).toLinearMap
  norm_map' x := norm_star x

theorem integral_star [CompleteSpace A] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → A) :
    star (∫ ω, f ω ∂μ) = ∫ ω, star (f ω) ∂μ :=
  (linStar.integral_comp_comm f).symm

/-- First-order polar adjustment. -/
def polar (x : A) := x + (1/2 : ℝ) • ((1 - x * star x) * x)

@[fun_prop] theorem continuous_polar : Continuous (polar : A → A) := by
  unfold polar
  fun_prop

private theorem star_polar (x : A) : star (polar x) = polar (star x) := by
  have q (c : ℝ) (a : A) : star (c • a) = c • star a :=
    linStar.map_smul c a
  unfold polar
  rw [star_add, q, star_mul, star_sub, star_one, star_mul, star_star, mul_sub,
      mul_one, ← mul_assoc, sub_mul, one_mul]

theorem Near.dist {x : A} (hx : Near ε x) (hε : ε ≤ 1) : dist (polar x) x ≤ ε := by
  rw [dist_eq_norm, polar, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h := hx.right
  rw [dist_eq_norm] at h
  linarith only [norm_mul_le_of_le h (hx.norm_le hε)]

omit [CStarRing A] in
private theorem polar_sq (x : A) :
    let d := 1 - x * star x
    (4 : ℝ) • (1 - polar x * star (polar x)) = d * d * (1 + 1 + 1 + d) := by
  intro d
  let t := 1 + 1 + d
  have e : 1 - d = x * star x := sub_sub_cancel ..
  have dt : star d = d := by rw [show d = 1 - x * star x from rfl, star_sub, star_one, star_mul, star_star]
  have tt : star t = t := by simp [t, dt]
  have f : (2 : ℝ) • polar x = t * x := by
    unfold polar t
    rw [smul_add, smul_smul, mul_one_div_cancel (by norm_num : (2:ℝ) ≠ 0), one_smul,
        add_mul, add_mul, one_mul, two_smul ℝ]
  have g : (2 : ℝ) • star (polar x) = star x * t := by
    rw [two_smul ℝ, ← star_add, ← two_smul ℝ, f, star_mul, tt]
  rw [smul_sub, show (4 : ℝ) = 2 * 2 by norm_num, mul_smul, mul_smul,
      ← mul_smul_comm, ← smul_mul_assoc, f, g, mul_assoc, ← mul_assoc x, ← e,
      two_smul, two_smul]
  clear_value d
  dsimp [t]
  noncomm_ring

private theorem polar_sq_estimate (x : A) (hx : dist 1 (x * star x) ≤ ε)
    (hε : ε ≤ 1) : dist 1 (polar x * star (polar x)) ≤ ε ^ 2 := by
  let d := 1 - x * star x
  have hd : ‖d‖ ≤ ε := (dist_eq_norm _ _).symm.le.trans hx
  have u : ‖(1 : A)‖ ≤ 1 := norm_le_of_unitary (unitary A).one_mem
  have hn : ‖1 + 1 + 1 + d‖ ≤ 1 + 1 + 1 + 1 :=
    norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le u u) u) (hd.trans hε)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  conv_lhs =>
    rw [dist_eq_norm, ← Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
        ← norm_smul, polar_sq]
  have h := norm_mul_le_of_le (norm_mul_le_of_le hd hd) hn
  rwa [show (1:ℝ) + 1 + 1 + 1 = 4 by norm_num, ← sq ε, mul_comm _ 4] at h

theorem Near.adjust {x : A} (hx : Near ε x) (hε : ε ≤ 1) : Near (ε ^ 2) (polar x) := by
  refine ⟨?_, polar_sq_estimate x hx.right hε⟩
  simpa only [← star_polar, star_star] using
    polar_sq_estimate (star x) (by rw [star_star]; exact hx.left) hε

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem norm_mean_bound {f : Ω → B} {C : ℝ}
    (h : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) : ‖∫ ω, f ω ∂μ‖ ≤ C := by
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

variable [CompleteSpace B]

theorem mean_bound {f : Ω → B} (hf : Integrable f μ) {g : Ω → ℝ}
    (hg : Integrable g μ) {b : B} (h : ∀ᵐ ω ∂μ, dist (f ω) b ≤ g ω) :
    dist (∫ ω, f ω ∂μ) b ≤ ∫ ω, g ω ∂μ := by
  have q : ∀ᵐ ω ∂μ, ‖f ω - b‖ ≤ g ω :=
    h.mono fun _ e => (dist_eq_norm ..).symm.le.trans e
  have z := norm_integral_le_of_norm_le hg q
  rwa [integral_sub hf (integrable_const _), integral_const, probReal_univ,
    one_smul, ← dist_eq_norm] at z

theorem mean_bound_const {f : Ω → B} (hf : Integrable f μ) {C : ℝ}
    {b : B} (h : ∀ᵐ ω ∂μ, dist (f ω) b ≤ C) :
    dist (∫ ω, f ω ∂μ) b ≤ C := by
  simpa only [integral_const, probReal_univ, one_smul]
    using mean_bound hf (integrable_const _) h

end

variable [CompleteSpace A]

omit [StarRing A] [CStarRing A] in
/-- Linearize the product in the cocycle identity before taking averages.
A quadratic error suffices to absorb the covariance. -/
private theorem product_estimate {x y z : Ω → A}
    (ix : Integrable x μ) (iy : Integrable y μ) (iz : Integrable z μ)
    {α β γ : ℝ}
    (hx : ∀ᵐ ω ∂μ, dist (x ω) (∫ v, x v ∂μ) ≤ α)
    (hy : ∀ᵐ ω ∂μ, dist (y ω) (∫ v, y v ∂μ) ≤ β)
    (hz : ∀ᵐ ω ∂μ, dist (z ω) (x ω * y ω) ≤ γ) :
    dist (∫ ω, z ω ∂μ) ((∫ ω, x ω ∂μ) * (∫ ω, y ω ∂μ)) ≤ γ + α * β := by
  let a := ∫ ω, x ω ∂μ
  let b := ∫ ω, y ω ∂μ
  have i0 : Integrable (fun ω => y ω - b) μ := iy.sub (integrable_const b)
  have f : (∫ ω, z ω ∂μ) - a * b =
      ∫ ω, z ω - x ω * b - a * (y ω - b) ∂μ := by
    rw [integral_sub (iz.sub' (ix.mul_const b)) (i0.const_mul a),
        integral_sub iz (ix.mul_const b), integral_mul_const_of_integrable ix,
        integral_const_mul_of_integrable i0, integral_sub iy (integrable_const b),
        integral_const, probReal_univ, one_smul, sub_self, mul_zero, sub_zero]
  rw [dist_eq_norm, f]
  apply norm_mean_bound
  filter_upwards [hx, hy, hz] with ω p q r
  rw [dist_eq_norm] at p q r
  rw [← sub_add_sub_cancel (z ω) (x ω * y ω)]
  rw [add_sub_assoc, ← mul_sub, ← sub_mul]
  exact norm_add_le_of_le r (norm_mul_le_of_le p q)

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem path_path (x y z : A) {C d : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C)
    (hz : dist 1 (star z * z) ≤ d) :
    dist (x * star y) ((x * star z) * (z * star y)) ≤ C*d*C := by
  have e : x * star y - (x * star z) * (z * star y) =
      x * (1 - star z * z) * star y := by
    rw [mul_sub, sub_mul, mul_one]
    simp only [mul_assoc]
  rw [dist_eq_norm] at hz ⊢
  rw [e]
  exact norm_mul_le_of_le (norm_mul_le_of_le hx hz) ((norm_star y).le.trans hy)

/-- Given S and a random pivot, let X i be the paths from old vertices
to the pivot. They are almost unitary, and the compositions through the
pivot approximately give S. The new paths between old vertices, obtained
by adjusting these pivot paths then taking expectations, have quadratically
better errors. Here we record a factor 2 improvement. -/
theorem improvement (U : Set ℕ) (S : ℕ → ℕ → A) (X : ℕ → Ω → A)
    (hX : ∀ i, StronglyMeasurable (X i))
    (hε : 0 ≤ ε) (sm : ε ≤ 1/500)
    (near : ∀ i ∈ U, ∀ᵐ ω ∂μ, Near ε (X i ω))
    (paths : ∀ ⦃i j⦄, i ∈ U → j ∈ U →
      ∀ᵐ ω ∂μ, dist (S i j) (X i ω * star (X j ω)) ≤ ε) :
    let T i j := ∫ ω, polar (X i ω) * star (polar (X j ω)) ∂μ
    Valid U (ε/2) T ∧
    ∀ ⦃i j⦄, i ∈ U → j ∈ U → dist (T i j) (S i j) ≤ 5 * ε := by
  let P i ω := polar (X i ω)
  let Y i j ω := P i ω * star (P j ω)
  let T i j := ∫ ω, Y i j ω ∂μ
  have e1 : ε ≤ 1 := sm.trans (by norm_num)
  have e2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε e1
  have pn {i} (hi : i ∈ U) : ∀ᵐ ω ∂μ, Near (ε ^ 2) (P i ω) :=
    (near i hi).mono fun _ n => n.adjust e1
  have pm (i) : StronglyMeasurable (P i) :=
    continuous_polar.comp_stronglyMeasurable (hX i)
  have iy {i j} (hi : i ∈ U) (hj : j ∈ U) : Integrable (Y i j) μ := by
    apply Integrable.of_bound ((pm i).mul (pm j).star).aestronglyMeasurable (2*2)
    filter_upwards [pn hi, pn hj] with ω pi pj
    exact norm_mul_le_of_le (pi.norm_le e2) ((norm_star _).le.trans (pj.norm_le e2))
  have symm i j : star (T i j) = T j i := by
    simp only [T, integral_star, Y, star_mul, star_star]
  have shift {i j} (hi : i ∈ U) (hj : j ∈ U) :
      ∀ᵐ ω ∂μ, dist (Y i j ω) (S i j) ≤ 5*ε := by
    filter_upwards [paths hi hj, near i hi, near j hj, pn hj] with ω path xi xj pj
    rw [dist_comm] at path
    apply (dist_triangle _ _ _).trans
    rw [show 5*ε = 2 * (ε + ε) + ε by ring]
    exact add_le_add
      (dist_path (xi.dist e1) (xj.dist e1) (xi.norm_le e1) (pj.norm_le e2)) path
  have close {i j} (hi : i ∈ U) (hj : j ∈ U) :
      dist (T i j) (S i j) ≤ 5 * ε :=
    mean_bound_const (iy hi hj) (shift hi hj)
  have center {i j} (hi : i ∈ U) (hj : j ∈ U) :
      ∀ᵐ ω ∂μ, dist (Y i j ω) (T i j) ≤ 10 * ε := by
    filter_upwards [shift hi hj] with ω h
    rw [show 10*ε = 5 * ε + 5 * ε by ring]
    exact (dist_triangle _ _ _).trans (add_le_add h ((dist_comm ..).le.trans (close hi hj)))
  refine ⟨Valid.mk' (ε^2) (2*ε^2*2 + (10*ε)*(10*ε)) symm ?_ ?_ ?_, @close⟩
  · intro i hi
    rw [dist_comm]
    apply mean_bound_const (iy hi hi)
    filter_upwards [pn hi] with ω h
    rw [dist_comm]
    exact h.right
  · intro i j k hi hj hk
    rw [symm]
    apply product_estimate (iy hi hk) (iy hk hj) (iy hi hj) (center hi hk) (center hk hj)
    filter_upwards [pn hi, pn hj, pn hk] with ω pi pj pk
    exact path_path _ _ _ (pi.norm_le e2) (pj.norm_le e2) pk.left
  · linarith only [mul_le_mul_of_nonneg_right sm hε, hε]

end OAI.NumberTheory.BSD.C08.Split.Sync

namespace OAI.NumberTheory.BSD.C08.Split.Sync
open MeasureTheory ProbabilityTheory Filter Topology

variable {A K : Type*}
  [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace K] {μ : Measure (Arr K)}
  {U : Arr K → Set ℕ} {S : Arr K → ℕ → ℕ → A} {ε : ℝ}

private theorem geometric_limit {B : Type*} [MetricSpace B] [CompleteSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (C : ℝ) :
    ∃ f : (ℕ → B) → B, Measurable f ∧
      ∀ x, (∀ n, dist (x n) (x (n+1)) ≤ C * (1/2)^n) →
        Tendsto x atTop (𝓝 (f x)) ∧ dist (f x) (x 0) ≤ 2 * C := by
  classical
  let s := {x : ℕ → B | ∀ n, dist (x n) (x (n+1)) ≤ C * (1/2)^n}
  have ms : MeasurableSet s := by
    unfold s
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le ((measurable_pi_apply _).dist (measurable_pi_apply _)) measurable_const
  let g (n : ℕ) (x : ℕ → B) := if x ∈ s then x n else x 0
  have mg (n) : Measurable (g n) :=
    Measurable.ite ms (measurable_pi_apply _) (measurable_pi_apply _)
  have sm : (1:ℝ)/2 < 1 := by norm_num
  have conv (x) : ∃ b, Tendsto (fun n => g n x) atTop (𝓝 b) := by
    unfold g
    by_cases h : x ∈ s
    · simp_rw [ite_eq_left h]
      exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ C sm h)
    · simp_rw [ite_eq_right h]
      exact ⟨_, tendsto_const_nhds⟩
  choose f hf using conv
  refine ⟨f, measurable_of_tendsto_metrizable mg (tendsto_pi_nhds.mpr hf), ?_⟩
  intro x hx
  have t := hf x
  simp only [g, ite_eq_left (show x ∈ s from hx)] at t
  refine ⟨t, ?_⟩
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ sm hx t 0).trans (by ring_nf; exact le_rfl)

private def step (ν : Kernel (Arr K) (Arr K)) (S : Arr K → ℕ → ℕ → A)
    (ω : Arr K) (i j : ℕ) : A :=
  ∫ v, polar (S v (succ i) 0) * star (polar (S v (succ j) 0)) ∂ν ω

section step
variable {ν : Kernel (Arr K) (Arr K)}

omit [CompleteSpace A] in
private theorem step_statistic (g : Pivot μ ν) (s : Statistic μ S) :
    Statistic μ (step ν S) := by
  refine g.average (fun v i j => polar (S v (succ i) 0) * star (polar (S v (succ j) 0))) ?_ ?_
  · intro i j
    apply StronglyMeasurable.mul
    · exact continuous_polar.comp_stronglyMeasurable (s.meas _ _).stronglyMeasurable
    · exact (continuous_polar.comp_stronglyMeasurable (s.meas _ _).stronglyMeasurable).star
  · intro σ
    filter_upwards [s.natural (lift σ)] with v h i j
    rw [h, h]
    rfl

private theorem step_spec [IsMarkovKernel ν] (g : Pivot μ ν)
    (good : ∀ᵐ ω ∂μ, ∀ᵐ v ∂ν ω, (U ω).Nonempty → 0 ∈ U v)
    (hε : 0 ≤ ε) (sm : ε ≤ 1/500)
    (h : Flags μ U) (s : Statistic μ S)
    (hs : ∀ᵐ ω ∂μ, Valid (U ω) ε (S ω)) :
    ∀ᵐ ω ∂μ, Valid (U ω) (ε/2) (step ν S ω) ∧
      ∀ ⦃i j⦄, i ∈ U ω → j ∈ U ω → dist (step ν S ω i j) (S ω i j) ≤ 5 * ε := by
  filter_upwards [g.transfer hs, g.statistic s, g.flags h, good]
    with ω valid stat flags sharp
  refine improvement (μ := ν ω) _ _ (fun i v => S v (succ i) 0)
    (fun _ => (s.meas _ _).stronglyMeasurable) hε sm ?_ ?_
  · intro i hi
    filter_upwards [valid, flags, sharp] with v hv f q
    exact hv.near ((f i).mp hi) (q ⟨i, hi⟩)
  · intro i j hi hj
    filter_upwards [valid, stat, flags, sharp] with v hv e f q
    rw [e]
    exact hv.path ((f i).mp hi) ((f j).mp hj) (q ⟨i, hi⟩)

end step

omit [CompleteSpace A] [NormedAlgebra ℝ A] [MeasurableSpace A]
  [BorelSpace A] [SecondCountableTopology A] in
private theorem valid_limit {u : Set ℕ} {e : ℕ → ℝ}
    {x : ℕ → ℕ → ℕ → A} {z : ℕ → ℕ → A}
    (hx : ∀ n, Valid u (e n) (x n))
    (he : Tendsto e atTop (𝓝 ε))
    (hz : ∀ ⦃i j⦄, i ∈ u → j ∈ u → Tendsto (fun n => x n i j) atTop (𝓝 (z i j))) :
    Valid u ε z := by
  constructor
  · intro i j hi hj
    have t := hz hi hj
    constructor
    · exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (t.star.mul t)) he
        (fun n => ((hx n).near hi hj).left)
    · exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (t.mul t.star)) he
        (fun n => ((hx n).near hi hj).right)
  · intro i j k hi hj hk
    exact le_of_tendsto_of_tendsto'
      ((hz hi hj).dist ((hz hi hk).mul (hz hj hk).star))
      he (fun n => (hx n).path hi hj hk)

/-- Iterated correction on the good vertices. -/
theorem correct [StandardBorelSpace K] [Nonempty K] [IsProbabilityMeasure μ]
    (ex : Exchangeable μ) (h : Flags μ U) (s : Statistic μ S)
    (hε : 0 ≤ ε) (sm : ε ≤ 1/500) (hs : ∀ᵐ ω ∂μ, Valid (U ω) ε (S ω)) :
    ∃ Z : Arr K → ℕ → ℕ → A, Statistic μ Z ∧
      (∀ᵐ ω ∂μ, Valid (U ω) 0 (Z ω) ∧
        ∀ ⦃i j⦄, i ∈ U ω → j ∈ U ω → dist (Z ω i j) (S ω i j) ≤ 10 * ε) := by
  obtain ⟨ν, g, markov, good⟩ := h.good_pivot ex
  let x (n : ℕ) := (step ν)^[n] S
  have recX (n) : x (n+1) = step ν (x n) :=
    Function.iterate_succ_apply' ..
  have stat (n) : Statistic μ (x n) := by
    induction n with
    | zero => exact s
    | succ n ih => rw [recX]; exact step_statistic g ih
  let e (n : ℕ) := ε * (1/2)^n
  have ep (n) : 0 ≤ e n := mul_nonneg hε (by positivity)
  have es (n) : e n ≤ 1 / 500 :=
    (mul_le_of_le_one_right hε (pow_le_one₀ (by norm_num) (by norm_num))).trans sm
  have et : Tendsto e atTop (𝓝 0) := by
    rw [← mul_zero ε]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num))
  have valid (n) : ∀ᵐ ω ∂μ, Valid (U ω) (e n) (x n ω) := by
    induction n with
    | zero => rw [show e 0 = ε by simp [e]]; exact hs
    | succ n ih =>
      rw [recX, show e (n+1) = e n / 2 by unfold e; rw [pow_succ]; ring]
      exact (step_spec g good (ep n) (es n) h (stat n) ih).mono fun _ v => v.1
  obtain ⟨f, mf, hf⟩ := geometric_limit (B := A) (5 * ε)
  let Z ω i j := f (fun n => x n ω i j)
  refine ⟨Z, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    exact mf.comp (Measurable.of_eval fun n => (stat n).meas i j)
  · intro σ
    filter_upwards [ae_all_iff.mpr fun n => (stat n).natural σ] with ω hω i j
    exact congrArg f (funext fun n => hω n i j)
  filter_upwards [ae_all_iff.mpr valid, ae_all_iff.mpr fun n =>
    step_spec g good (ep n) (es n) h (stat n) (valid n)] with ω v q
  have d {i j} (hi : i ∈ U ω) (hj : j ∈ U ω) (n) :
      dist (x n ω i j) (x (n+1) ω i j) ≤ 5 * ε * (1/2)^n := by
    rw [dist_comm, recX, mul_assoc]
    exact (q n).2 hi hj
  constructor
  · exact valid_limit v et fun {i j} hi hj =>
      (hf (fun n => x n ω i j) (d hi hj)).1
  · intro i j hi hj
    rw [show 10 * ε = 2 * (5 * ε) by ring]
    exact (hf (fun n => x n ω i j) (d hi hj)).2

end OAI.NumberTheory.BSD.C08.Split.Sync
