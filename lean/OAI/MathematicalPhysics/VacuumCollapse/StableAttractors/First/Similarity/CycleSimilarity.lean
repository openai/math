module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereRotation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Spatial similarities

Used in C6–7 for rotations; also to supply a radial tangent by
differentiating spatial dilations (for a contact margin at the cap).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

/-- Spatial linear similarity. -/
structure Similarity (c : ℝ) (A : Mat 3) : Prop where
  pos : 0 < c
  len_mv : ∀ v, len (A.mv v) = c * len v

namespace Similarity

/-- Extend spatial matrix. -/
def P (A : Mat 3) : Mat 4 :=
  Fin.cons (X.cons 1 0) (fun i => X.cons 0 (A i))

/-- Weight. -/
def ratio (A : Mat 3) (x : X 4) := len x / len ((P A).mv x)

/-- Metric pullback by the spacetime map P. -/
def pullG (A : Mat 3) (g : Met) : Met :=
  fun x => (g ((P A).mv x)).pull (P A)

/-- Pullback of stress: a contravariant density multiplied by squared radius. -/
def pullS (A : Mat 3) (f : Met) : Met :=
  fun x => ((ratio A x)^2 * |(P A).det|) • (f ((P A).mv x)).pull (P A).inv.tp

/-- Pullback of brightness (also normalized with squared radius),
via forward cotangent lift. -/
def pullB (A : Mat 3) (b : Br) : Br :=
  fun x p => (ratio A x)^2 * b ((P A).mv x) (A.inv.tp.mv p)

/-- Pullback of the launch field, whose square gives initial brightness. -/
def pullBeta (A : Mat 3) (β : GasDir) : GasDir :=
  fun x p => ratio A (X.cons 0 x) * β (A.mv x) (A.inv.tp.mv p)

open Mat

theorem P_mv (A : Mat 3) (x : X 4) :
    (P A).mv x = X.cons (x 0) (A.mv (X.tail x)) := by
  funext i
  induction i using Fin.cases <;> simp [P, mv, X.tail, Fin.sum_univ_succ]

theorem P_mm (A B : Mat 3) : P (A.mm B) = (P A).mm (P B) := by
  apply ext_mv; intro x
  simp [mm_mv, P_mv]

theorem P_one : P (one 3) = one 4 := by
  apply ext_mv; intro x; simp [P_mv]

theorem P_tp (A : Mat 3) : P A.tp = (P A).tp := by
  funext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> rfl

theorem det_P (A : Mat 3) : (P A).det = A.det := by
  unfold det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [P]
  rfl

theorem one : Similarity 1 (one 3) :=
  ⟨zero_lt_one, by simp⟩

variable {A : Mat 3}

theorem P_inv (h : A.det ≠ 0) : P A.inv = (P A).inv := by
  symm; exact inv_eq_left_inv (by rw [← P_mm, inv_mm_self h, P_one])

section
variable {c : ℝ} (h : Similarity c A)
include h

theorem dot (x y : X 3) : A.mv x ⬝ᵥ A.mv y = c^2 * (x ⬝ᵥ y) := by
  have e z := congrArg (fun r => r^2) (h.len_mv z)
  simp only [mul_pow, len_sq_dot] at e
  have t := e (x+y)
  rw [mv_add, add_dotProduct, dotProduct_add, dotProduct_add, e, e, dotProduct_comm (A.mv y),
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x] at t
  linarith only [t]

theorem tp_mm : A.tp.mm A = c^2 • Mat.one 3 := by
  apply ext_bil; intro x y
  rw [smul_bil, one_bil, bil_eq_dot, mm_mv, dot_tp_mv, dotProduct_comm, h.dot, smul_eq_mul]

theorem inv_tp : A.inv.tp = (c^2)⁻¹ • A := by
  have g := h.pos
  rw [inv_eq_left_inv (B := (c^2)⁻¹ • A.tp), tp_smul, tp_tp]
  rw [smul_mm, h.tp_mm, inv_smul_smul₀ (by positivity)]

theorem abs_det : |A.det| = c^3 := by
  have g := h.pos
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  have e := congrArg det h.tp_mm
  rw [det_mm, det_tp, det_smul, det_one, mul_one] at e
  rw [sq_abs, pow_two, e]; ring

theorem det_ne : A.det ≠ 0 :=
  abs_pos.mp (h.abs_det.symm ▸ pow_pos h.pos _)

theorem det_p : (P A).det ≠ 0 := by rw [det_P]; exact h.det_ne

end

section
variable (h : Similarity 1 A)
include h

theorem inv_tp_one : A.inv.tp = A := by simp only [h.inv_tp, one_pow, _root_.inv_one, one_smul]

theorem P_inv_tp : (P A).inv.tp = P A := by rw [← P_inv h.det_ne, ← P_tp, h.inv_tp_one]

theorem len_P (x : X 4) : len ((P A).mv x) = len x := by
  apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [X.len_sq_tail, X.len_sq_tail x, P_mv, X.cons_zero, X.tail_cons, h.len_mv, one_mul]

theorem ratio_one {x : X 4} (hx : x ≠ 0) : ratio A x = 1 := by
  rw [ratio, h.len_P, div_self (len_pos.mpr hx).ne']
end

/-- Rotation matrix associated to a quaternion (unit in applications). -/
def R (q : X 4) : Mat 3 := jac (Spin.act q) 0

theorem R_mv (q : X 4) (x : X 3) : (R q).mv x = Spin.act q x := by
  change (jac ⇑(Spin.actL q) 0).mv x = _
  rw [jac_mv, ContinuousLinearMap.fderiv]; rfl

theorem P_R_mv (q x : X 4) : (P (R q)).mv x = Spin.actT q x := by
  rw [P_mv, R_mv]; rfl

theorem spin {q : X 4} (hq : q ∈ shell 4) : Similarity 1 (R q) :=
  ⟨zero_lt_one, fun x => by rw [R_mv, Spin.len_act_of_mem hq, one_mul]⟩

theorem R_mul (p q : X 4) : R (Spin.mul p q) = (R p).mm (R q) :=
  ext_mv (fun x => by rw [mm_mv, R_mv, R_mv, R_mv, Spin.act_mul])

theorem R_one : R Spin.one = Mat.one 3 :=
  ext_mv (fun x => by rw [R_mv, Spin.act_one, one_mv])

@[fun_prop]
theorem smooth_R {n : WithTop ℕ∞} : ContDiff ℝ n R := by
  rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
  simp_rw [← mv_axis_apply _ j i, R_mv]
  fun_prop

end Similarity

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
