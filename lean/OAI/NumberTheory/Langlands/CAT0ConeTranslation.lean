module

public import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Tactic.LinearCombination

/-!
# Translation in a cone

In a CAT(0) cone `FlatTriangle x y z` is equivalent to
`⟨x+y,z⟩ = ⟨x,z⟩ + ⟨y,z⟩`. This equality persists under nonnegative
scalings, permutation, and adding one coordinate to another.
Addition of such triples is associative; we obtain the translation and
redistribution identities of Paper 7 Lemma FS:words:translation.

We implement the flat-triangle argument using only quadratic inequalities
rather than angles.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] {x y z : X}

lemma eq_coneAdd {p : X}
    (hx : pairing x x + pairing x y ≤ pairing p x)
    (hy : pairing x y + pairing y y ≤ pairing p y)
    (hp : pairing p p ≤ pairing x x + pairing y y + 2 * pairing x y) :
    p = coneAdd x y := by
  have H : p = sector x y 1 1 := eq_sector zero_le_one zero_le_one
    (by simpa using hx) (by simpa using hy) (by simpa using hp)
  simpa [sector] using H

lemma pairing_coneAdd_left (x y : X) :
    pairing (coneAdd x y) x = pairing x x + pairing x y := by
  simpa [sector] using pairing_sector x y zero_le_one zero_le_one zero_le_one (le_refl 0)

lemma pairing_coneAdd_right (x y : X) :
    pairing (coneAdd x y) y = pairing x y + pairing y y := by
  rw [coneAdd_comm, pairing_coneAdd_left, pairing_comm x, add_comm]

lemma pairing_coneAdd_dilate (x y : X) {a : ℝ} (ha : 0 ≤ a) :
    pairing (coneAdd x (dilate a y)) y = pairing x y + a * pairing y y := by
  simpa [sector, add_comm] using pairing_sector x y zero_le_one ha (le_refl 0) zero_le_one

namespace FlatTriangle

lemma pairing_coneAdd (h : FlatTriangle x y z) :
    pairing (coneAdd x y) z = pairing x z + pairing y z := by
  rw [coneAdd, pairing_dilate _ _ (by norm_num),
    pairing_interp_eq _ _ _ (by norm_num) (by norm_num) h]
  ring

lemma of_pairing_coneAdd (h : pairing (coneAdd x y) z = pairing x z + pairing y z) :
    FlatTriangle x y z := by
  intro t ht ht'
  have h₁ : coneAdd (interp x y t) (interp y x t) = coneAdd x y := by
    have hs := sub_nonneg.mpr ht'
    rw [interp_eq_sector _ _ ht ht', ← interp_one_sub,
      interp_eq_sector _ _ hs (sub_le_self _ ht), sub_sub_cancel,
      coneAdd_sector _ _ hs ht ht hs, add_comm t, sub_add_cancel]
    simp [sector]
  have h₂ : pairing (interp x y t) z = (1 - t) * pairing x z + t * pairing y z := by
    refine le_antisymm ?_ (pairing_interp_ge x y z ht ht')
    have h₃ := pairing_coneAdd_ge (interp x y t) (interp y x t) z
    rw [h₁, h] at h₃
    linear_combination h₃ + pairing_interp_ge y x z ht ht'
  unfold pairing at h₂
  rw [flatTriangle_zero x y t ht ht'] at h₂
  linear_combination -2 * h₂

lemma dilate_right (h : FlatTriangle x y z) (a : ℝ) : FlatTriangle x y (dilate a z) := by
  apply of_pairing_coneAdd
  rw [← dilate_clamp, pairing_dilate_right _ _ (le_max_right ..),
    pairing_dilate_right _ _ (le_max_right ..), pairing_dilate_right _ _ (le_max_right ..),
    h.pairing_coneAdd, mul_add]

lemma dilate_middle (h : FlatTriangle x y z) (a : ℝ) : FlatTriangle x (dilate a y) z :=
  (h.swap_right.dilate_right a).swap_right

lemma dilate_left (h : FlatTriangle x y z) (a : ℝ) : FlatTriangle (dilate a x) y z :=
  (h.swap_left.dilate_middle a).swap_left

lemma assoc (h : FlatTriangle x y z) :
    coneAdd (coneAdd x y) z = coneAdd x (coneAdd y z) := by
  have hf : FlatTriangle y z x := h.swap_left.swap_right
  have he : pairing x (coneAdd y z) = pairing x y + pairing x z := by
    rw [pairing_comm, hf.pairing_coneAdd, pairing_comm y x, pairing_comm z x]
  apply eq_coneAdd
  · rw [he, ← add_assoc, ← pairing_coneAdd_left, pairing_comm x z]
    exact pairing_coneAdd_ge ..
  · refine le_trans ?_ (pairing_coneAdd_ge ..)
    rw [pairing_comm z, pairing_coneAdd_right, pairing_coneAdd_self]
    have hi := pairing_coneAdd_ge x y (coneAdd y z)
    rw [pairing_comm y, pairing_coneAdd_left] at hi
    linear_combination hi
  · rw [pairing_coneAdd_self, pairing_coneAdd_self, pairing_coneAdd_self, h.pairing_coneAdd, he]
    exact le_of_eq (by ring)

lemma add_left (h : FlatTriangle x y z) : FlatTriangle (coneAdd x z) y z := by
  apply of_pairing_coneAdd
  rw [h.swap_right.assoc, coneAdd_comm z y, ← h.assoc, pairing_coneAdd_right,
    h.pairing_coneAdd, pairing_coneAdd_right]
  ring

lemma add_dilate_left (h : FlatTriangle x y z) (a : ℝ) :
    FlatTriangle (coneAdd x (dilate a z)) y z := by
  apply of_pairing_coneAdd
  rw [(h.dilate_right a).swap_right.assoc, coneAdd_comm _ y, ← (h.dilate_right a).assoc,
    ← dilate_clamp, pairing_coneAdd_dilate _ _ (le_max_right ..),
    pairing_coneAdd_dilate _ _ (le_max_right ..), h.pairing_coneAdd]
  ring

/-- Translation by z is isometric across a pair summing flatly against z. -/
lemma dist_coneAdd (h : FlatTriangle x y z) : dist (coneAdd x z) (coneAdd y z) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self, pairing_coneAdd_self,
    pairing_comm (coneAdd ..),
    h.add_left.swap_left.swap_right.pairing_coneAdd, pairing_comm y (coneAdd ..),
    pairing_comm z (coneAdd ..), pairing_coneAdd_right, h.swap_right.pairing_coneAdd,
    pairing_comm z y, dist_sq_eq x y, pairing_self x, pairing_self y]
  ring

lemma redistribute (h : FlatTriangle x y z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coneAdd (coneAdd x (dilate a z)) (coneAdd y (dilate b z)) =
      coneAdd (coneAdd x y) (dilate (a + b) z) := by
  rw [← ((h.add_dilate_left a).dilate_right b).assoc, (h.dilate_right a).swap_right.assoc,
    coneAdd_comm _ y, ← (h.dilate_right a).assoc, coneAdd_flow _ _ ha hb]

lemma interp_redistribute (h : FlatTriangle x y z) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (coneAdd x (dilate a z)) (coneAdd y (dilate b z)) t =
      coneAdd (interp x y t) (dilate ((1 - t) * a + t * b) z) := by
  have hs := sub_nonneg.mpr ht'
  rw [interp_eq_sector _ _ ht ht', sector, dilate_coneAdd _ _ hs, dilate_dilate _ hs ha,
    dilate_coneAdd _ _ ht, dilate_dilate _ ht hb, interp_eq_sector _ _ ht ht']
  exact ((h.dilate_left _).dilate_middle _).redistribute (mul_nonneg hs ha) (mul_nonneg ht hb)

end FlatTriangle

end OAI.NumberTheory.Langlands
