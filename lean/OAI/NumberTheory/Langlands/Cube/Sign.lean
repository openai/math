module

public import OAI.NumberTheory.Langlands.Cube.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Slicing the incidence numbers at an arbitrary axis

Also: the boundary squares to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

variable {n : ℕ} (i : Fin (n+1)) (s t : Vtx n)

/-- Twist for the front face. -/
def orient : ℤ := parity (face i false s) i

theorem orient_sq : orient i s * orient i s = 1 := parity_sq ..

theorem sign_cross :
    sign (face i false s) (face i true t) = if s = t then orient i s else 0 := by
  split
  · next h => subst h; exact (face_step ..).sign
  · exact sign_zero (by rwa [edge_cross])

theorem sign_back : sign (face i true s) (face i false t) = 0 :=
  sign_zero (not_edge_back _)

theorem parity_face (b j) :
    parity (face i b s) (i.succAbove j) =
      (-1) ^ (if i < i.succAbove j ∧ b = false then 1 else 0 : ℕ) * parity s j := by
  unfold parity
  rw [Fin.sum_univ_succAbove _ i, pow_add]
  simp only [face_i, Fin.succAbove_lt_succAbove_iff, face_succ]

theorem sign_true :
    sign (face i true s) (face i true t) = sign s t := by
  by_cases e : Edge s t
  · obtain ⟨j, h⟩ := e.step
    rw [h.sign, (h.face_step i true).sign, parity_face]
    simp
  rw [sign_zero (by rwa [edge_same]), sign_zero e]

theorem Step.parity {s t : Vtx n} {j} (h : Step s t j) (k) :
    parity s k = (-1) ^ (if j < k then 1 else 0 : ℕ) * parity t k := by
  unfold Cube.parity
  rw [← pow_add]
  exact congrArg _ (h.sum (fun l b => if l < k ∧ b = false then 1 else 0) _ (by simp))

theorem sign_false :
    orient i s * sign (face i false s) (face i false t) = -(sign s t) * orient i t := by
  by_cases e : Edge s t
  · obtain ⟨j, h⟩ := e.step
    rw [orient, orient, h.sign, (h.face_step i false).sign, parity_face,
      (h.face_step i false).parity]
    rcases lt_or_gt_of_ne (i.succAbove_ne j) with w|w <;>
      simp [w, not_lt_of_ge w.le, mul_comm]
  rw [sign_zero (by rwa [edge_same]), sign_zero e]
  simp

lemma orient_zero (s : Vtx n) : orient 0 s = 1 := by
  simp [orient, parity]

lemma sign_zero_axis : sign (face 0 false s) (face 0 false t) = -(sign s t) := by
  simpa [orient_zero] using sign_false 0 s t

lemma sum_faces {A : Type*} [AddCommMonoid A] (f : Vtx (n+1) → A) :
    ∑ u, f u = (∑ s, f (face i true s)) + (∑ s, f (face i false s)) := by
  rw [← (faceEquiv i).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem sign_sign : ∑ u, sign s u * sign u t = 0 := by
  induction n with
  | zero =>
    refine Finset.sum_eq_zero fun u _ => ?_
    have h : ¬ Edge s u := fun e => by obtain ⟨i,_⟩ := e.step; exact Fin.elim0 i
    rw [sign_zero h, zero_mul]
  | succ n ih =>
    obtain ⟨⟨b,s⟩, rfl⟩ := (faceEquiv 0).surjective s
    obtain ⟨⟨c,t⟩, rfl⟩ := (faceEquiv 0).surjective t
    change ∑ u, sign (face 0 b s) u * sign u (face 0 c t) = 0
    rw [sum_faces 0]
    cases b <;> cases c <;>
      simp [sign_true, sign_zero_axis, sign_back, sign_cross, orient_zero, ih]

end OAI.NumberTheory.Langlands.Cube
