module

public import OAI.NumberTheory.BSD.C08.Sync.Statistics
public import OAI.NumberTheory.BSD.C08.Split.IsUnitary
import OAI.NumberTheory.BSD.C08.Sync.Improvement

/-!
# Alignment from small mean defect

Given unitary paths whose cocycle defect is small in mean, we build
an initial kernel and good vertices by a few pivot averages. This gives
the uniform estimates required to start the iterative correction.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split.Sync
open MeasureTheory ProbabilityTheory Filter

variable {K : Type} [MeasurableSpace K]

@[expose] public section
variable [Group K] [MetricSpace K] (μ : Measure (Arr K))

/-- Cocycle defect bounded in mean. -/
def SmallDefect (d : ℝ) : Prop :=
  ∀ ⦃i j k : ℕ⦄, i ≠ j → i ≠ k → j ≠ k →
    ∫ ω, dist (ω (i, j) * ω (j, k)) (ω (i, k)) ∂μ ≤ d

/-- Exact cocycle on good vertices, close in mean to the original array,
even with arbitrary data on non-good pairs. -/
structure Alignment (δ : ℝ) (U : Arr K → Set ℕ) (Z : Arr K → ℕ → ℕ → K) : Prop where
  flags : Flags μ U
  stat : Statistic μ Z
  cocycle : ∀ᵐ ω ∂μ, ∀ ⦃i j k⦄, i ∈ U ω → j ∈ U ω → k ∈ U ω →
    Z ω i j * Z ω j k = Z ω i k
  close : ∀ ⦃i j⦄, i ≠ j → ∀ (f : Arr K → K),
    (∀ᵐ ω ∂μ, i ∈ U ω → j ∈ U ω → f ω = Z ω i j) →
    ∫ ω, dist (f ω) (ω (i, j)) ∂μ ≤ 10000 * δ

end

section

variable {A : Type} [NormedRing A] [StarRing A] [MeasurableSpace A]

structure Seed (μ : Measure (Arr K)) (A : Type)
    [NormedRing A] [StarRing A] [MeasurableSpace A] (δ : ℝ) where
  R : Arr K → ℕ → ℕ → A
  stat : Statistic μ R
  unit (ω i j) : R ω i j ∈ unitary A
  small : ∀ ⦃i j k⦄, i ≠ j → i ≠ k → j ≠ k →
    ∫ ω, dist (R ω i k * star (R ω j k)) (R ω i j) ∂μ ≤ δ ^ 2
  ex : Exchangeable μ

namespace Seed
variable {μ : Measure (Arr K)} {δ : ℝ} (b : Seed μ A δ)

/-- The path through the pivot, and its defect from the direct edge. -/
def path (i j : ℕ) (v : Arr K) : A :=
  b.R v (succ i) 0 * star (b.R v (succ j) 0)
def defect (i j : ℕ) (v : Arr K) :=
  dist (b.path i j v) (b.R v (succ i) (succ j))

lemma star_path (v i j) : star (b.path i j v) = b.path j i v := by
  rw [path, star_mul, star_star]; rfl

lemma diag_path (v i) : b.path i i v = 1 :=
  (b.unit ..).2

lemma through (v i j k) : b.path i k v * star (b.path j k v) = b.path i j v := by
  rw [b.star_path, path, path, path, mul_assoc, ← mul_assoc (star _),
      (b.unit ..).1, one_mul]

variable [CStarRing A]

lemma norm_R (v i j) : ‖b.R v i j‖ ≤ 1 :=
  norm_le_of_unitary (b.unit ..)

lemma norm_path (v i j) : ‖b.path i j v‖ ≤ 1 :=
  (norm_mul_le_of_le (b.norm_R ..)
    ((norm_star _).le.trans (b.norm_R ..))).trans (one_mul _).le

lemma norm_defect (v i j) : ‖b.defect i j v‖ ≤ 1 + 1 := by
  rw [defect, Real.norm_of_nonneg dist_nonneg]
  exact (dist_le_norm_add_norm ..).trans (add_le_add (b.norm_path ..) (b.norm_R ..))

/-- Compare a product with the path by introducing a third endpoint. -/
lemma path_compare (v i j k) {x y : A} {c d : ℝ}
    (hx : dist (b.path i k v) x ≤ c) (hy : dist (b.path j k v) y ≤ d)
    (nx : ‖x‖ ≤ 1) :
    dist (b.path i j v) (x * star y) ≤ c + d := by
  rw [← b.through v i j k]
  exact (dist_path hx hy nx (b.norm_path ..)).trans (one_mul _).le

variable [BorelSpace A] [SecondCountableTopology A]
  {ν : Measure (Arr K)} [IsFiniteMeasure ν]

lemma meas_path (i j) : StronglyMeasurable (b.path i j) :=
  (b.stat.meas _ _).stronglyMeasurable.mul (b.stat.meas _ _).stronglyMeasurable.star

lemma meas_defect (i j) : StronglyMeasurable (b.defect i j) :=
  (b.meas_path _ _).dist (b.stat.meas _ _).stronglyMeasurable

lemma int_path (i j) : Integrable (b.path i j) ν :=
  Integrable.of_bound (b.meas_path ..).aestronglyMeasurable 1
    (ae_of_all _ fun _ => b.norm_path ..)

lemma int_defect (i j) : Integrable (b.defect i j) ν :=
  Integrable.of_bound (b.meas_defect ..).aestronglyMeasurable _
    (ae_of_all _ fun _ => b.norm_defect ..)

variable [StandardBorelSpace K] [Nonempty K] [IsProbabilityMeasure μ]

/-- Average defect, and vertex score (average defect to an extra vertex). -/
def e (ω : Arr K) (i j : ℕ) := ∫ v, b.defect i j v ∂extra μ ω
def a (ω : Arr K) (i : ℕ) := ∫ v, b.e v (succ i) 0 ∂extra μ ω

lemma stat_e : Statistic μ b.e := by
  refine b.ex.pivot.average (fun v i j => b.defect i j v) b.meas_defect ?_
  intro σ
  filter_upwards [b.stat.natural (lift σ)] with v h i j
  rw [defect, path, h, h, h]
  rfl

lemma stat_a : Statistic μ (fun ω i _ => b.a ω i) := by
  refine b.ex.pivot.average (fun v i _ => b.e v (succ i) 0)
    (fun _ _ => (b.stat_e.meas _ _).stronglyMeasurable) ?_
  intro σ
  filter_upwards [b.stat_e.natural (lift σ)] with v h i j
  exact h (succ i) 0

omit [BorelSpace A] [SecondCountableTopology A] in
lemma norm_e (ω i j) : ‖b.e ω i j‖ ≤ 1 + 1 :=
  norm_mean_bound (ae_of_all _ fun _ => b.norm_defect ..)

omit [BorelSpace A] [SecondCountableTopology A] [CStarRing A] in
lemma e_nonneg (ω i j) : 0 ≤ b.e ω i j :=
  integral_nonneg fun _ => dist_nonneg

omit [BorelSpace A] [SecondCountableTopology A] [CStarRing A] in
lemma a_nonneg (ω i) : 0 ≤ b.a ω i :=
  integral_nonneg fun _ => b.e_nonneg ..

lemma int_e (i j) : Integrable (fun v => b.e v i j) ν :=
  Integrable.of_bound (b.stat_e.meas _ _).aestronglyMeasurable _
    (ae_of_all _ fun _ => b.norm_e ..)

lemma int_a (i) : Integrable (fun v => b.a v i) ν :=
  Integrable.of_bound (b.stat_a.meas i i).aestronglyMeasurable _
    (ae_of_all _ fun _ => norm_mean_bound (ae_of_all _ fun _ => b.norm_e ..))

lemma mean_e {i j} (h : i ≠ j) : ∫ ω, b.e ω i j ∂μ ≤ δ ^ 2 :=
  (b.ex.integral_extra (b.int_defect ..)).le.trans
    (b.small (succ.injective.ne h) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))

lemma mean_a (i) : ∫ ω, b.a ω i ∂μ ≤ δ ^ 2 :=
  (b.ex.integral_extra (b.int_e ..)).le.trans
    (b.mean_e (Nat.succ_ne_zero _))

/-- The good vertices. -/
def U (ω : Arr K) := {i | b.a ω i ≤ δ}

lemma flags : Flags μ b.U where
  meas i := measurableSet_le (b.stat_a.meas i i) measurable_const
  natural σ := by
    filter_upwards [b.stat_a.natural σ] with ω h i
    change b.a _ _ ≤ δ ↔ b.a _ _ ≤ δ
    rw [h i i]

variable [NormedAlgebra ℝ A]

/-- Initial kernel: average of paths. -/
def S (ω : Arr K) (i j : ℕ) := ∫ v, b.path i j v ∂extra μ ω

lemma stat_S : Statistic μ b.S := by
  refine b.ex.pivot.average (fun v i j => b.path i j v) b.meas_path ?_
  intro σ
  filter_upwards [b.stat.natural (lift σ)] with v h i j
  rw [path, h, h]
  rfl

omit [BorelSpace A] [SecondCountableTopology A] in
lemma norm_S (ω i j) : ‖b.S ω i j‖ ≤ 1 :=
  norm_mean_bound (ae_of_all _ fun _ => b.norm_path ..)

variable [CompleteSpace A]

omit [BorelSpace A] [SecondCountableTopology A] [CStarRing A] in
lemma diag_S (ω i) : b.S ω i i = 1 := by
  simp only [S, b.diag_path, integral_const, probReal_univ, one_smul]

omit [BorelSpace A] [SecondCountableTopology A] in
lemma star_S (ω i j) : star (b.S ω i j) = b.S ω j i := by
  simp only [S, integral_star, b.star_path]

lemma close (i j) : ∀ᵐ ω ∂μ, dist (b.S ω i j) (b.R ω i j) ≤ b.e ω i j := by
  filter_upwards [b.ex.pivot.statistic b.stat] with ω h
  refine mean_bound (b.int_path i j) (b.int_defect i j) ?_
  filter_upwards [h] with v hv
  rw [hv]; exact le_rfl

/-- S is also close to each path through k in the original array,
controlled by average defects on the two legs. -/
lemma cross : ∀ᵐ ω ∂μ, ∀ i j k,
    dist (b.S ω i j) (b.R ω i k * star (b.R ω j k)) ≤ b.e ω i k + b.e ω j k := by
  filter_upwards [b.ex.pivot.statistic b.stat] with ω h i j k
  rw [e, e, ← integral_add (b.int_defect ..) (b.int_defect ..)]
  refine mean_bound (b.int_path i j) ((b.int_defect i k).add (b.int_defect j k)) ?_
  filter_upwards [h] with v hv
  rw [hv, hv]
  exact b.path_compare v i j k le_rfl le_rfl (b.norm_R ..)

/-- Applying the previous estimate inside an average gives the vertex-score bound. -/
lemma estimate : ∀ᵐ ω ∂μ, ∀ i j k,
    dist (b.S ω i j) (b.S ω i k * star (b.S ω j k))
      ≤ (b.a ω i + b.a ω k) + (b.a ω j + b.a ω k) := by
  filter_upwards [b.ex.pivot.statistic b.stat_S, b.ex.extra_ae b.cross] with ω h cr i j k
  let f (n : ℕ) v := b.e v (succ n) 0 + b.e v (succ k) 0
  have int_f (n) : Integrable (f n) (extra μ ω) := (b.int_e ..).add (b.int_e ..)
  have ef (n) : b.a ω n + b.a ω k = ∫ v, f n v ∂extra μ ω :=
    (integral_add (b.int_e ..) (b.int_e ..)).symm
  rw [ef, ef, ← integral_add (int_f i) (int_f j)]
  refine mean_bound (b.int_path i j) ((int_f i).add (int_f j)) ?_
  filter_upwards [h, cr] with v hv cv
  rw [hv, hv]
  exact b.path_compare v i j k
    ((dist_comm ..).le.trans (cv (succ i) (succ k) 0))
    ((dist_comm ..).le.trans (cv (succ j) (succ k) 0))
    (b.norm_S ..)

lemma valid : ∀ᵐ ω ∂μ, Valid (b.U ω) (4 * δ) (b.S ω) := by
  filter_upwards [b.estimate] with ω h
  refine Valid.mk' 0 (4 * δ) (b.star_S ω) ?_ ?_ (zero_add _).le
  · intro i _
    rw [b.diag_S, dist_self]
  · intro i j k hi hj hk
    rw [show 4 * δ = (δ+δ) + (δ+δ) by ring]
    exact (h i j k).trans (add_le_add (add_le_add hi hk) (add_le_add hj hk))

/-- Mean estimate, also paying for the bad vertices from their scores. -/
lemma budget (hδ : 0 < δ) (sm : δ ≤ 1)
    {i j} (ne : i ≠ j) (f : Arr K → ℝ)
    (lo : ∀ ω, 0 ≤ f ω) (hi : ∀ ω, f ω ≤ 2)
    (good : ∀ᵐ ω ∂μ, i ∈ b.U ω → j ∈ b.U ω →
      f ω ≤ 40 * δ + dist (b.S ω i j) (b.R ω i j)) :
    (∫ ω, f ω ∂μ) ≤ 10000 * δ := by
  let x ω := 40 * δ + b.e ω i j
  let y ω := b.a ω i + b.a ω j
  have ix : Integrable x μ := (integrable_const _).add (b.int_e i j)
  have iy : Integrable y μ := (b.int_a i).add (b.int_a j)
  have mx : (∫ ω, x ω ∂μ) ≤ 40 * δ + δ := by
    unfold x
    rw [integral_add (integrable_const _) (b.int_e ..), integral_const,
      probReal_univ, one_smul]
    exact add_le_add le_rfl ((b.mean_e ne).trans (by
      rw [sq]; exact mul_le_of_le_one_right hδ.le sm))
  have my : (∫ ω, y ω ∂μ) ≤ δ ^ 2 + δ ^ 2 :=
    (integral_add (b.int_a i) (b.int_a j)).le.trans
      (add_le_add (b.mean_a i) (b.mean_a j))
  have pt : ∀ᵐ ω ∂μ, ‖δ * f ω‖ ≤ δ * x ω + 2 * y ω := by
    filter_upwards [good, b.close i j] with ω g c
    have nx : 0 ≤ x ω := add_nonneg (by positivity) (b.e_nonneg ..)
    have ny : 0 ≤ 2 * y ω :=
      mul_nonneg (by norm_num) (add_nonneg (b.a_nonneg ..) (b.a_nonneg ..))
    rw [Real.norm_of_nonneg (mul_nonneg hδ.le (lo ω))]
    rcases le_total (y ω) δ with h | h
    · have gi : i ∈ b.U ω := (le_add_of_nonneg_right (b.a_nonneg ..)).trans h
      have gj : j ∈ b.U ω := (le_add_of_nonneg_left (b.a_nonneg ..)).trans h
      have hf : f ω ≤ x ω := (g gi gj).trans (add_le_add le_rfl c)
      exact (mul_le_mul_of_nonneg_left hf hδ.le).trans (le_add_of_nonneg_right ny)
    · rw [mul_comm δ (f ω)]
      exact (mul_le_mul (hi ω) h hδ.le (by norm_num)).trans
        (le_add_of_nonneg_left (mul_nonneg hδ.le nx))
  apply le_of_mul_le_mul_left _ hδ
  rw [← integral_const_mul]
  have ii : Integrable (fun ω => δ * x ω + 2 * y ω) μ :=
    (ix.const_mul _).add (iy.const_mul _)
  apply (le_abs_self _).trans ((norm_integral_le_of_norm_le ii pt).trans ?_)
  rw [integral_add (ix.const_mul _) (iy.const_mul _), integral_const_mul, integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left mx hδ.le)
    (mul_le_mul_of_nonneg_left my (by norm_num : (0:ℝ) ≤ 2))).trans
  linarith only [sq_nonneg δ]

end Seed

omit [MeasurableSpace A] in
theorem Near.unit {x : A} (h : Near 0 x) : x ∈ unitary A :=
  ⟨(dist_le_zero.mp h.left).symm, (dist_le_zero.mp h.right).symm⟩

omit [MeasurableSpace A] in
theorem Valid.exact_mul {U : Set ℕ} {Z : ℕ → ℕ → A} (h : Valid U 0 Z)
    {i j k} (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) :
    Z i j * Z j k = Z i k := by
  rw [dist_le_zero.mp (h.path hi hj hk), mul_assoc, (h.near hj hk).unit.1, mul_one]

variable [CStarRing A]

omit [MeasurableSpace A] in
theorem path_dist (x y z : A) (hy : y ∈ unitary A) :
    dist (z * star y) x = dist (x * y) z := by
  rw [dist_comm, dist_eq_norm, ← CStarRing.norm_mul_mem_unitary _ hy,
      sub_mul, mul_assoc, hy.1, mul_one, ← dist_eq_norm]

variable [NormedAlgebra ℝ A] [BorelSpace A] [SecondCountableTopology A] [CompleteSpace A]
variable [Group K] [MetricSpace K] [BorelSpace K] [CompactSpace K]

theorem align_via (e : K ≃* unitary A) (he : Isometry e)
    {μ : Measure (Arr K)} [IsProbabilityMeasure μ] (ex : Exchangeable μ)
    {δ : ℝ} (hδ : 0 < δ) (hd : SmallDefect μ (δ ^ 2)) :
    ∃ U Z, Alignment μ δ U Z := by
  let enc (x : K) : A := e x
  have unit (x) : enc x ∈ unitary A := (e x).property
  have mul (x y) : enc (x * y) = enc x * enc y :=
    congrArg Subtype.val (map_mul e x y)
  have iso : Isometry enc := he
  have emb := iso.isClosedEmbedding.measurableEmbedding
  have diam (x y : K) : dist x y ≤ 2 := by
    rw [← iso.dist_eq]
    exact (dist_le_norm_add_norm ..).trans ((add_le_add (norm_le_of_unitary (unit x))
      (norm_le_of_unitary (unit y))).trans (by norm_num))
  rcases le_total (1/2000) δ with big | sm
  · refine ⟨fun _ => Set.univ, fun _ _ _ => 1, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact ⟨fun _ => MeasurableSet.univ, fun _ => ae_of_all _ fun _ _ => Iff.rfl⟩
    · exact ⟨fun _ _ => measurable_const, fun _ => ae_of_all _ fun _ _ _ => rfl⟩
    · exact ae_of_all _ fun _ _ _ _ _ _ _ => one_mul _
    · intro i j _ f _
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      apply norm_mean_bound
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_of_nonneg dist_nonneg]
      exact (diam ..).trans (by linarith only [big])
  let b : Seed μ A δ := {
    R := fun ω i j => enc (ω (i,j))
    stat := ⟨fun i j => emb.measurable.comp (measurable_pi_apply _),
      fun _ => ae_of_all _ fun _ _ _ => rfl⟩
    unit := fun _ _ _ => unit _
    ex := ex
    small := by
      intro i j k ij ik jk
      apply le_trans _ (hd ij ik jk)
      apply le_of_eq
      apply integral_congr_ae
      refine ae_of_all _ fun ω => ?_
      dsimp only
      rw [path_dist _ _ _ (unit _), ← mul, iso.dist_eq] }
  obtain ⟨Z, stat, good⟩ := correct ex b.flags b.stat_S
    (by positivity) (by linarith only [sm]) b.valid
  let z ω i j := emb.invFun (Z ω i j)
  have back {ω i j} (v : Valid (b.U ω) 0 (Z ω)) (hi : i ∈ b.U ω) (hj : j ∈ b.U ω) :
      enc (z ω i j) = Z ω i j := by
    obtain ⟨x, hx⟩ := e.surjective ⟨_, (v.near hi hj).unit⟩
    have eq : enc x = Z ω i j := congrArg Subtype.val hx
    unfold z
    rw [← eq, emb.leftInverse_invFun x]
  refine ⟨b.U, z, b.flags, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun i j => emb.measurable_invFun.comp (stat.meas i j)
  · intro σ
    exact (stat.natural σ).mono fun ω h i j => congrArg emb.invFun (h i j)
  · filter_upwards [good] with ω v i j k hi hj hk
    apply iso.injective
    rw [mul, back v.1 hi hj, back v.1 hj hk, back v.1 hi hk]
    exact v.1.exact_mul hi hj hk
  · intro i j ne f agrees
    refine b.budget hδ (sm.trans (by norm_num)) ne _ (fun _ => dist_nonneg)
      (fun _ => diam ..) ?_
    filter_upwards [good, agrees] with ω v agree hi hj
    rw [← iso.dist_eq, agree hi hj, back v.1 hi hj,
        show 40 * δ = 10 * (4 * δ) by ring]
    exact (dist_triangle _ _ _).trans (add_le_add (v.2 hi hj) le_rfl)

end

/-- Alignment onto the given unitary group. -/
public theorem align [Group K] [MetricSpace K] [BorelSpace K] [CompactSpace K]
    (hK : IsUnitary K)
    {μ : Measure (Arr K)} [IsProbabilityMeasure μ] (ex : Exchangeable μ)
    {δ : ℝ} (hδ : 0 < δ) (hd : SmallDefect μ (δ ^ 2)) :
    ∃ U Z, Alignment μ δ U Z := by
  obtain ⟨A, r, a, s, c, fin, e, he⟩ := hK
  borelize A
  have := FiniteDimensional.complete ℝ A
  exact align_via e he ex hδ hd

end OAI.NumberTheory.BSD.C08.Split.Sync
