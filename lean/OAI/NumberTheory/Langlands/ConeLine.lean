module

public import OAI.NumberTheory.Langlands.CAT0ParallelSet
import Mathlib.Tactic.LinearCombination

/-!
# Signed line coordinates in a cone

Translation, its group law, and splitting of the parallel set.
Paper 7 Lemma eff:13:Line et al.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] {x y u v : X}

omit [CAT0Cone X] in
lemma coneLine_of_nonneg (u v : X) {a : ℝ} (ha : 0 ≤ a) : coneLine u v a = dilate a u :=
  ite_eq_left ha

@[simp] lemma coneLine_zero (u v : X) : coneLine u v 0 = 0 := by
  rw [coneLine_of_nonneg _ _ le_rfl, zero_dilate]

@[simp] lemma coneLine_one (u v : X) : coneLine u v 1 = u := by
  rw [coneLine_of_nonneg _ _ zero_le_one, one_dilate]

lemma coneLine_of_nonpos (u v : X) {a : ℝ} (ha : a ≤ 0) : coneLine u v a = dilate (-a) v := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · exact ite_eq_right ha'.not_ge

lemma coneLine_neg (u v : X) (a : ℝ) : coneLine u v (-a) = coneLine v u a := by
  rcases le_total 0 a with ha | ha
  · rw [coneLine_of_nonpos _ _ (neg_nonpos.mpr ha), coneLine_of_nonneg _ _ ha, neg_neg]
  · rw [coneLine_of_nonneg _ _ (neg_nonneg.mpr ha), coneLine_of_nonpos _ _ ha]

lemma dilate_coneLine (u v : X) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    dilate r (coneLine u v a) = coneLine u v (r * a) := by
  rcases le_total 0 a with ha | ha
  · rw [coneLine_of_nonneg _ _ ha, dilate_dilate _ hr ha,
      coneLine_of_nonneg _ _ (mul_nonneg hr ha)]
  · rw [coneLine_of_nonpos _ _ ha, dilate_dilate _ hr (neg_nonneg.mpr ha),
      coneLine_of_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos hr ha), mul_neg]

lemma ConeOpposite.parallel_line (h : ConeOpposite u v) (a : ℝ) :
    ConeParallel u v (coneLine u v a) := by
  rw [coneLine]
  split
  · exact h.parallel_left.smul a
  · exact h.parallel_right.smul (-a)

namespace ConeParallel

lemma add_line (hx : ConeParallel u v x) (a : ℝ) : ConeParallel u v (coneAdd x (coneLine u v a)) :=
  hx.add (hx.opp.parallel_line a)

lemma pairing_line (hx : ConeParallel u v x) (a : ℝ) :
    pairing x (coneLine u v a) = a * pairing x u := by
  rcases le_total 0 a with ha | ha
  · rw [coneLine_of_nonneg _ _ ha, pairing_dilate_right _ _ ha]
  · rw [coneLine_of_nonpos _ _ ha, pairing_dilate_right _ _ (neg_nonneg.mpr ha),
      hx.pairing_right, neg_mul_neg]

lemma flat_line (hx : ConeParallel u v x) (hy : ConeParallel u v y) (a : ℝ) :
    FlatTriangle x y (coneLine u v a) := by
  rw [coneLine]
  split
  · exact (hx.flat hy).dilate_right _
  · exact (hx.symm.flat hy.symm).dilate_right _

end ConeParallel

namespace ConeOpposite

lemma pairing_line_line (h : ConeOpposite u v) (a b : ℝ) :
    pairing (coneLine u v a) (coneLine u v b) = a * b * pairing u u := by
  rw [(h.parallel_line a).pairing_line b, pairing_comm, h.parallel_left.pairing_line,
    ← mul_assoc, mul_comm b]

lemma dist_line_line (h : ConeOpposite u v) (a b : ℝ) :
    dist (coneLine u v a) (coneLine u v b) = |a - b| * dist u 0 := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg), dist_sq_eq,
    ← pairing_self, ← pairing_self, h.pairing_line_line, h.pairing_line_line,
    h.pairing_line_line, pairing_self, mul_pow, sq_abs]
  ring

lemma line_add (h : ConeOpposite u v) (a b : ℝ) :
    coneLine u v (a + b) = coneAdd (coneLine u v a) (coneLine u v b) := by
  apply eq_coneAdd <;> simp only [h.pairing_line_line] <;> exact le_of_eq (by ring)

end ConeOpposite

namespace ConeParallel

lemma add_line_add (hx : ConeParallel u v x) (a b : ℝ) :
    coneAdd (coneAdd x (coneLine u v a)) (coneLine u v b) = coneAdd x (coneLine u v (a + b)) := by
  rw [hx.opp.line_add]
  exact (hx.flat_line (hx.opp.parallel_line a) b).assoc

lemma pairing_add_line (hx : ConeParallel u v x) (hy : ConeParallel u v y) (a : ℝ) :
    pairing (coneAdd x (coneLine u v a)) y = pairing x y + a * pairing y u := by
  rw [(hx.flat_line hy a).swap_right.pairing_coneAdd, pairing_comm (coneLine ..), hy.pairing_line]

lemma pairing_add_line_add (hx : ConeParallel u v x) (hy : ConeParallel u v y) (a b : ℝ) :
    pairing (coneAdd x (coneLine u v a)) (coneAdd y (coneLine u v b)) =
      pairing x y + a * pairing y u + b * pairing x u + a * b * pairing u u := by
  rw [hx.pairing_add_line (hy.add_line b), pairing_comm x (coneAdd ..), hy.pairing_add_line hx,
    hy.pairing_add_line hx.opp.parallel_left, pairing_comm y x]
  ring

lemma dist_add_line_sq (hx : ConeParallel u v x) (hy : ConeParallel u v y) (a b : ℝ) :
    dist (coneAdd x (coneLine u v a)) (coneAdd y (coneLine u v b)) ^ 2 =
      dist x y ^ 2 + 2 * (a - b) * (pairing x u - pairing y u) + (a - b) ^ 2 * dist u 0 ^ 2 := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self,
    hx.pairing_add_line_add hx, hy.pairing_add_line_add hy, hx.pairing_add_line_add hy,
    pairing_self x, pairing_self y, pairing_self u, dist_sq_eq x y]
  ring

lemma redistribute (hx : ConeParallel u v x) (hy : ConeParallel u v y) (a b : ℝ) :
    coneAdd (coneAdd x (coneLine u v a)) (coneAdd y (coneLine u v b)) =
      coneAdd (coneAdd x y) (coneLine u v (a + b)) := by
  rw [← ((hx.add_line a).flat_line hy b).assoc, (hx.flat_line hy a).swap_right.assoc,
    coneAdd_comm _ y, ← (hx.flat_line hy a).assoc, (hx.add hy).add_line_add]

/-- Splitting surjectivity (isometry by `ConeTransverse.dist_add_line_sq` below;
allow degenerate u = v = 0). -/
lemma split_line (hx : ConeParallel u v x) :
    ∃ y a, ConeTransverse u v y ∧ x = coneAdd y (coneLine u v a) := by
  obtain ⟨a, ha⟩ : ∃ a, a * pairing u u = pairing x u := by
    by_cases hu : u = 0
    · exact ⟨0, by simp [hu]⟩
    · have hn : pairing u u ≠ 0 := by simpa using hu
      exact ⟨_, div_mul_cancel₀ _ hn⟩
  exact ⟨_, a, (hx.add_line (-a)).transverse
    (by rw [hx.pairing_add_line hx.opp.parallel_left, neg_mul, ha, add_neg_cancel]),
    by rw [hx.add_line_add, neg_add_cancel, coneLine_zero, coneAdd_zero]⟩

end ConeParallel

lemma ConeTransverse.dist_add_line_sq (hx : ConeTransverse u v x)
    (hy : ConeTransverse u v y) (a b : ℝ) :
    dist (coneAdd x (coneLine u v a)) (coneAdd y (coneLine u v b)) ^ 2 =
      dist x y ^ 2 + (a - b) ^ 2 * dist u 0 ^ 2 := by
  rw [hx.parallel.dist_add_line_sq hy.parallel, hx.left, hy.left, sub_self, mul_zero, add_zero]

lemma ConeParallel.eq_add_line (hx : ConeParallel u v x) (hy : ConeParallel u v y) (a : ℝ)
    (hp : pairing x u = pairing y u + a * pairing u u)
    (hd : dist x y ≤ |a| * dist u 0) :
    x = coneAdd y (coneLine u v a) := by
  have hd' := pow_le_pow_left₀ dist_nonneg hd 2
  rw [mul_pow, sq_abs] at hd'
  have h := hx.dist_add_line_sq hy 0 a
  rw [coneLine_zero, coneAdd_zero, hp, pairing_self] at h
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  apply le_antisymm _ (sq_nonneg _)
  linear_combination h + hd'

/-- Product formula between transverse coordinates and two vectors from a flat
(Paper 7 Lemma FS:words:translation). -/
lemma dist_coneAdd_transverse_sq {p q : X}
    (hx : ConeTransverse u v x) (hy : ConeTransverse u v y)
    (hx' : ConeTransverse p q x) (hy' : ConeTransverse p q y)
    (hp : ConeParallel u v p) :
    dist (coneAdd x u) (coneAdd y p) ^ 2 = dist x y ^ 2 + dist u p ^ 2 := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self, pairing_coneAdd_self,
    (hx.parallel.flat (hy.parallel.add hp)).swap_right.pairing_coneAdd,
    pairing_comm x (coneAdd ..), pairing_comm u (coneAdd ..), hy.parallel.pairing_add hp,
    (hy'.parallel.flat hx'.parallel).swap_right.pairing_coneAdd, pairing_comm y x, pairing_comm p x,
    pairing_comm p u, hx.left, hy.left, hx'.left, hy'.left, dist_sq_eq x y, dist_sq_eq u p]
  simp only [pairing_self]
  ring

end OAI.NumberTheory.Langlands
