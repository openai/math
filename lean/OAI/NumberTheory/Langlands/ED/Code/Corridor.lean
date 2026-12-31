module

public import OAI.NumberTheory.Langlands.ED.Code.Positive

/-!
# Frames for indefinite widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

structure Arm where
  B : Mat
  p : Dir

namespace Arm

def r (A : Arm) : Dir := perp A.B A.p
def d (A : Arm) := deg A.B A.p
def e (A : Arm) := -deg A.B A.r

def X (A : Arm) := frame A.B A.p

def point (A : Arm) (t u : P) := along A.p (u • vp A.r) t

lemma X_det (A : Arm) : A.X.det = A.d := frame_det ..

lemma X_mulVec (A : Arm) (x) : mp A.X *ᵥ x = A.point (x 0) (x 1) := by
  rw [X, frame, cols_act, add_comm]
  rfl

lemma point_add (A : Arm) (t u t' u') :
    A.point (t+t') (u+u') = A.point t u + A.point t' u' := by
  unfold point along
  rw [add_smul, add_smul, add_add_add_comm]

end Arm

structure Good (A : Arm) : Prop where
  sy : A.B.IsSymm
  neg : A.B.det < 0
  pos : 0 < A.d

structure Pair (A D : Arm) : Prop where
  left : Good A
  right : Good D
  opp : D.B = -A.B
  ample : AmplePair A.B A.p D.p

variable {A D : Arm}

lemma det_neg_mat (B : Mat) : (-B).det = B.det := by
  simp [det_neg]

lemma det₂_switch (p q : Dir) : det₂ q p = -det₂ p q := by
  simp [det₂, turn, dotProduct, Fin.sum_univ_two]
  ring

lemma makePair {B : Mat} (hs : B.IsSymm) (hd : B.det < 0)
    {p q} (h : AmplePair B p q) :
    Pair ⟨B,p⟩ ⟨-B,q⟩ where
  left := ⟨hs, hd, lt_of_le_of_lt (sq_nonneg _) h.ample_pos⟩
  right := ⟨hs.neg, (det_neg_mat B).symm ▸ hd, lt_of_le_of_lt (sq_nonneg _) h.ample_neg⟩
  opp := rfl
  ample := h

lemma Pair.switch (h : Pair A D) : Pair D A where
  left := h.right
  right := h.left
  opp := by rw [h.opp, neg_neg]
  ample := {
    prim_pos := h.ample.prim_neg
    prim_neg := h.ample.prim_pos
    independent := by rw [det₂_switch]; exact neg_ne_zero.mpr h.ample.independent
    ample_pos := by rw [det₂_switch, neg_sq, h.opp]; exact h.ample.ample_neg
    ample_neg := by rw [det₂_switch, neg_sq, h.opp, neg_neg]; exact h.ample.ample_pos }

lemma Pair.det (h : Pair A D) : D.B.det = A.B.det := by
  rw [h.opp, det_neg_mat]

namespace Good

lemma X_det_ne (h : Good A) : A.X.det ≠ 0 := by
  rw [A.X_det]; exact h.pos.ne'

lemma e_val (h : Good A) : A.e = -A.B.det * A.d := by
  rw [Arm.e, Arm.r, deg_perp h.sy, neg_mul]
  rfl

lemma e_pos (h : Good A) : 0 < A.e := by
  rw [h.e_val]
  exact mul_pos (neg_pos.mpr h.neg) h.pos

lemma d_ne (h : Good A) : (A.d : P) ≠ 0 := Int.cast_ne_zero.mpr h.pos.ne'
lemma e_ne (h : Good A) : (A.e : P) ≠ 0 := Int.cast_ne_zero.mpr h.e_pos.ne'

lemma diagonal (h : Good A) :
    A.Xᵀ * -A.B * A.X = diagonal₂ (-A.d) A.e := by
  rw [mul_neg, neg_mul, Arm.X, frame_pull h.sy]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [diagonal₂, Arm.d, Arm.e, Arm.r]

lemma point_p (h : Good A) (t u) :
    vp A.p ⬝ᵥ mp A.B *ᵥ A.point t u = A.d * t := by
  rw [Arm.point, along, mulVec_add, dotProduct_add, mulVec_smul, mulVec_smul,
    dotProduct_smul, dotProduct_smul, ← deg_cast, ← vp_mulVec, ← cast_dot, Arm.r, dot_perp h.sy,
    Int.cast_zero, smul_zero, zero_add, smul_eq_mul, mul_comm, Arm.d]

lemma point_r (_h : Good A) (t u) :
    vp A.r ⬝ᵥ mp A.B *ᵥ A.point t u = -(A.e * u) := by
  rw [Arm.point, along, mulVec_add, dotProduct_add, mulVec_smul, mulVec_smul,
    dotProduct_smul, dotProduct_smul, ← deg_cast, ← vp_mulVec, ← cast_dot, Arm.e, Arm.r,
    perp_dot, Int.cast_zero, smul_zero, add_zero, smul_eq_mul, mul_comm, Int.cast_neg, neg_mul, neg_neg]

lemma twist_zero (h : Good A) (u : P) : twist A.B 0 A.p (u • vp A.r) = 0 := by
  simpa [twist, Arm.point, along] using h.point_p 0 u

lemma point_unpull (h : Good A) (u : Plane) :
    A.point ((vp A.p ⬝ᵥ u)/A.d) (-(vp A.r ⬝ᵥ u)/A.e) = unpull A.B u := by
  obtain ⟨x,hx⟩ : ∃ x, unpull A.B u = A.point (x 0) (x 1) :=
    ⟨unpull A.X _, by rw [← A.X_mulVec, mp_unpull h.X_det_ne]⟩
  rw [hx]
  have hu : u = mp A.B *ᵥ A.point (x 0) (x 1) := by rw [← hx, mp_unpull h.neg.ne]
  rw [hu, h.point_p, h.point_r, neg_neg,
    mul_div_cancel_left₀ _ h.d_ne, mul_div_cancel_left₀ _ h.e_ne]

end Good

variable [Phases] [Division] [TorsionData]

abbrev Arm.V (A : Arm) := code A.d 0
abbrev Arm.W (A : Arm) := code A.e 0
abbrev Arm.Hom (A : Arm) := A.V →ₗ[K0] A.W
abbrev Arm.Sample (A : Arm) := A.V × P

end Corridor
end OAI.NumberTheory.Langlands.ED.Code
