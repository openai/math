module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.MulAction
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Ultrametric ball arithmetic

For estimates throughout the scale calculus. Most prices are stated in
terms of norms, not distances; these convenience lemmas make it easy to
combine such estimates directly.

See also `IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg` (sums).
-/

namespace OAI.Analysis

public section
namespace AsymptoticField

section

variable {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E]
  {x y z : E} {r : ℝ}

/-! ## Closed and open balls -/

theorem um_add (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le h k)

theorem um_sub (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact um_add h ((norm_neg _).trans_le k)

theorem um_trans (h : ‖x - y‖ ≤ r) (k : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r :=
  (sub_add_sub_cancel x y z) ▸ um_add h k

theorem um_via (y : E) (h : ‖x - y‖ ≤ r) (k : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r :=
  um_trans h k

omit [IsUltrametricDist E] in
theorem um_symm (h : ‖x - y‖ ≤ r) : ‖y - x‖ ≤ r :=
  (norm_sub_rev ..).trans_le h

theorem um_pass (h : ‖x - y‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x‖ ≤ r :=
  sub_add_cancel x y ▸ um_add h k

theorem um_sub_max (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ :=
  um_sub (le_max_left ..) (le_max_right ..)

theorem um_stay (h : ‖x‖ ≤ r) (k : ‖y - x‖ ≤ r) : ‖y‖ ≤ r :=
  um_pass k h

theorem um_transfer {s : ℝ} (h : ‖x‖ ≤ r) (k : ‖y - x‖ ≤ s) (hs : s ≤ r) : ‖y‖ ≤ r :=
  um_stay h (k.trans hs)

theorem um_trans' (h : ‖x - z‖ ≤ r) (k : ‖y - z‖ ≤ r) : ‖x - y‖ ≤ r :=
  um_trans h (um_symm k)

theorem um_add' {s : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ s) : ‖x + y‖ ≤ max r s :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max h k)

theorem um_sub' {s : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ s) : ‖x - y‖ ≤ max r s :=
  (um_sub_max ..).trans (max_le_max h k)

theorem um_triangle (x y z : E) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ :=
  um_trans (le_max_left ..) (le_max_right ..)

theorem um_add_lt (h : ‖x‖ < r) (k : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h k)

theorem um_sub_lt (h : ‖x‖ < r) (k : ‖y‖ < r) : ‖x - y‖ < r :=
  (um_sub_max ..).trans_lt (max_lt h k)

theorem um_trans_lt (h : ‖x - y‖ < r) (k : ‖y - z‖ < r) : ‖x - z‖ < r :=
  (um_triangle ..).trans_lt (max_lt h k)

omit [IsUltrametricDist E] in
theorem um_symm_lt (h : ‖x - y‖ < r) : ‖y - x‖ < r :=
  (norm_sub_rev ..).trans_lt h

theorem um_pass_lt (h : ‖x - y‖ < r) (k : ‖y‖ < r) : ‖x‖ < r :=
  sub_add_cancel x y ▸ um_add_lt h k

theorem um_trans_lt' (h : ‖x - z‖ < r) (k : ‖y - z‖ < r) : ‖x - y‖ < r :=
  um_trans_lt h (um_symm_lt k)

theorem um_max_eq (h : ‖x - y‖ ≤ r) : max ‖x‖ r = max ‖y‖ r :=
  le_antisymm
    (max_le (um_stay (le_max_left ..) (le_max_of_le_right h)) (le_max_right ..))
    (max_le (um_stay (le_max_left ..) (le_max_of_le_right (um_symm h))) (le_max_right ..))

/-! ## Dominant term -/

theorem um_add_eq_left (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ :=
  (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)

theorem um_add_eq_right (h : ‖x‖ < ‖y‖) : ‖x + y‖ = ‖y‖ :=
  (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)

theorem um_sub_eq_left (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact um_add_eq_left ((norm_neg _).trans_lt h)

theorem um_sub_eq_right (h : ‖x‖ < ‖y‖) : ‖x - y‖ = ‖y‖ :=
  (norm_sub_rev ..).trans (um_sub_eq_left h)

theorem um_eq_of_near (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  rw [← sub_add_cancel y x, um_add_eq_right h]

theorem um_eq (hy : ‖y‖ = r) (h : ‖x - y‖ < r) : ‖x‖ = r :=
  (um_eq_of_near (h.trans_eq hy.symm)).trans hy

theorem um_eq_one [One E] [NormOneClass E] (h : ‖x - 1‖ < 1) : ‖x‖ = 1 :=
  um_eq (norm_one (α := E)) h

theorem um_eq_rel (hr : r < 1) (h : ‖x - y‖ ≤ r * ‖y‖) : ‖x‖ = ‖y‖ := by
  rcases (norm_nonneg y).eq_or_lt with e | e
  · rw [← e, mul_zero] at h
    exact le_antisymm (um_pass (h.trans e.le) le_rfl) (e.symm.trans_le (norm_nonneg _))
  · exact um_eq_of_near (h.trans_lt (mul_lt_of_lt_one_left e hr))

theorem um_add_nonneg {G : Type*} [NormedAddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] [HasSolidNorm G] [IsUltrametricDist G]
    {a b : G} (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖a + b‖ = max ‖a‖ ‖b‖ := by
  refine le_antisymm (IsUltrametricDist.norm_add_le_max ..) (max_le ?_ ?_) <;>
    apply norm_le_norm_of_abs_le_abs
  · rw [abs_of_nonneg ha]
    exact (le_add_of_nonneg_right hb).trans (le_abs_self _)
  · rw [abs_of_nonneg hb]
    exact (le_add_of_nonneg_left ha).trans (le_abs_self _)

end

section

/-! ## Scalar rules (not requiring ultrametric assumptions). See also `norm_mul_le_of_le`. -/

variable {S E : Type*} [SeminormedAddGroup S] [SeminormedAddGroup E]
  [SMulZeroClass S E] [IsBoundedSMul S E] {c : S} {x : E}
  {r s : ℝ}

theorem norm_smul_le_of_le (h : ‖c‖ ≤ r) (k : ‖x‖ ≤ s) : ‖c • x‖ ≤ r * s :=
  (norm_smul_le ..).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem um_smul_left (h : ‖c‖ ≤ 1) (k : ‖x‖ ≤ s) : ‖c • x‖ ≤ s :=
  (norm_smul_le_of_le h k).trans_eq (one_mul _)

theorem um_smul_right (h : ‖c‖ ≤ r) (k : ‖x‖ ≤ 1) : ‖c • x‖ ≤ r :=
  (norm_smul_le_of_le h k).trans_eq (mul_one _)

variable {R : Type*} [NonUnitalSeminormedRing R] {a b : R}

theorem um_mul_left (h : ‖a‖ ≤ 1) (k : ‖b‖ ≤ s) : ‖a * b‖ ≤ s :=
  (norm_mul_le_of_le h k).trans_eq (one_mul _)

theorem um_mul_right (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ 1) : ‖a * b‖ ≤ r :=
  (norm_mul_le_of_le h k).trans_eq (mul_one _)

end

/-! ## Topology and limits -/

instance ultrametric_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [IsUltrametricDist X] [IsUltrametricDist Y] :
    IsUltrametricDist (X × Y) where
  dist_triangle_max x y z := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact max_le
      ((IsUltrametricDist.dist_triangle_max x.1 y.1 z.1).trans
        (max_le_max (le_max_left ..) (le_max_left ..)))
      ((IsUltrametricDist.dist_triangle_max x.2 y.2 z.2).trans
        (max_le_max (le_max_right ..) (le_max_right ..)))

/-- A set stable under uniformly small shifts is clopen. -/
lemma clopen_of_stable {E : Type*} [SeminormedAddCommGroup E]
    {s : Set E} {r : ℝ} (hr : 0 < r)
    (h : ∀ ⦃x y : E⦄, x ∈ s → ‖y - x‖ < r → y ∈ s) : IsClopen s :=
  ⟨isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun _ hx =>
      ⟨_, hr, fun _ hy hys => hx (h hys (mem_ball_iff_norm.mp (Metric.mem_ball'.mp hy)))⟩),
    Metric.isOpen_iff.mpr fun _ hx => ⟨_, hr, fun _ hy => h hx (mem_ball_iff_norm.mp hy)⟩⟩

section

open Filter
open scoped Topology

variable {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E} {r : ℕ → ℝ}
  {ι : Type*} {l : Filter ι} {d : ι → ℝ}

lemma squeeze_norm_sub {v : ι → E} {a : E} (hz : Tendsto d l (𝓝 0))
    (h : ∀ i, ‖a - v i‖ ≤ d i) : Tendsto v l (𝓝 a) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun i => (norm_sub_rev ..).trans_le (h i)) hz)

lemma squeeze_uniformlyOn {X : Type*} {s : Set X} {f : X → E} {g : ι → X → E}
    (hz : Tendsto d l (𝓝 0)) (h : ∀ i, ∀ x ∈ s, ‖f x - g i x‖ ≤ d i) :
    TendstoUniformlyOn g f l s :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ he =>
    (hz.eventually (gt_mem_nhds he)).mono fun i hi x hx =>
      (dist_eq_norm ..).trans_lt ((h i x hx).trans_lt hi)

/-- Pass from pairwise tail estimates to limit and error. -/
lemma limit_of_le [CompleteSpace E] (hz : Tendsto r atTop (𝓝 0))
    (h : ∀ ⦃n m⦄, n ≤ m → ‖u m - u n‖ ≤ r n) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧ ∀ n, ‖limUnder atTop u - u n‖ ≤ r n := by
  have hc : CauchySeq u :=
    cauchySeq_of_le_tendsto_0' _ (fun _ _ e => (dist_comm ..).trans_le
      ((dist_eq_norm ..).trans_le (h e))) hz
  have lim := hc.tendsto_limUnder
  refine ⟨lim, fun n => le_of_tendsto (lim.sub_const (u n)).norm ?_⟩
  exact (eventually_ge_atTop n).mono fun _ e => h e

variable [IsUltrametricDist E]

lemma um_chain (ha : Antitone r) (h : ∀ n, ‖u (n + 1) - u n‖ ≤ r n)
    ⦃n m : ℕ⦄ (e : n ≤ m) : ‖u m - u n‖ ≤ r n := by
  induction m, e using Nat.le_induction with
  | base =>
    rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans (h n)
  | succ m e ih => exact um_trans ((h m).trans (ha e)) ih

/-- With ultrametricity just estimate successive differences. -/
lemma um_limit [CompleteSpace E] (ha : Antitone r) (hz : Tendsto r atTop (𝓝 0))
    (h : ∀ n, ‖u (n + 1) - u n‖ ≤ r n) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧ ∀ n, ‖limUnder atTop u - u n‖ ≤ r n :=
  limit_of_le hz (um_chain ha h)

end

/-! ## Contractions -/

open Filter Topology in
theorem exists_fix_norm {X : Type*} [NormedAddCommGroup X]
    {f : X → X} {k : ℝ} {S : Set X} {x} (hc : IsComplete S) (hx : x ∈ S)
    (m : Set.MapsTo f S S) (hk : k < 1) (h : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ k * ‖x - y‖) :
    ∃ y ∈ S, f y = y ∧ Tendsto (fun n => f^[n] x) atTop (𝓝 y) := by
  have ct : ContractingWith ⟨max k 0, le_max_right ..⟩ (m.restrict f S S) :=
    ⟨show max k 0 < 1 from max_lt hk zero_lt_one, .of_dist_le_mul fun x y => by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact (h x x.2 y y.2).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))⟩
  obtain ⟨y, hy, e, ht, -⟩ := ct.exists_fixedPoint' hc m hx (edist_ne_top _ _)
  exact ⟨y, hy, e, ht⟩

/-- A strict perturbation of identity on a complete ultrametric space. -/
lemma um_perturb {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    [IsUltrametricDist X] {g : X → X} {r : ℝ} (hr' : r < 1)
    (h : ∀ x y, ‖g x - g y‖ ≤ r * ‖x - y‖) :
    (∀ x y, ‖x + g x - (y + g y)‖ = ‖x - y‖) ∧ Function.Bijective (fun x => x + g x) := by
  have he (x y : X) : ‖x + g x - (y + g y)‖ = ‖x - y‖ := by
    apply um_eq_rel hr'
    rw [add_sub_add_comm, add_sub_cancel_left]
    exact h x y
  refine ⟨he, (isometry_iff_dist_eq.mpr fun x y => ?_).injective, fun y => ?_⟩
  · simpa only [dist_eq_norm] using he x y
  obtain ⟨x, _, e, _⟩ := exists_fix_norm (f := fun x => y - g x)
    isClosed_univ.isComplete (Set.mem_univ 0) (Set.mapsTo_univ ..) hr' (fun x _ z _ => by
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
      exact h x z)
  exact ⟨x, eq_sub_iff_add_eq.mp e.symm⟩

end AsymptoticField

end

end OAI.Analysis
