module

public import OAI.NumberTheory.Langlands.ED.Code.Corridor.Covariance

/-!
# Varying the crossing in a transverse parameter

As the positive curve moves transversely, the points of intersection
move linearly after clearing the determinant. Each summand is then
a section. Together with the multiplier this makes each column of the
kernel a transverse unary codeword.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

namespace Corridor

variable {A D : Arm}

/-- Steps along frame directions producing a common translation. -/
def Step (A D : Arm) (a b m : ℤ) : Prop :=
  m • A.r + a • A.p = b • D.p

lemma determinant_relation (p q r : Dir) :
    det₂ p q • r + det₂ q r • p = det₂ p r • q := by
  funext i
  fin_cases i <;> simp [det₂, turn, dotProduct, Fin.sum_univ_two] <;> ring

lemma Pair.step (h : Pair A D) : ∃ a b m, Step A D a b m ∧ m ≠ 0 :=
  ⟨_, _, _, determinant_relation A.p D.p A.r, h.ample.independent⟩

variable {a b m : ℤ}

lemma deg_step (h : Good A) (m a : ℤ) :
    deg A.B (m • A.r + a • A.p) = a^2 * A.d - m^2 * A.e := by
  simp only [Arm.e, Arm.d, deg, Arm.r, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
    add_dotProduct, smul_dotProduct, perp_dot, dot_perp h.sy, smul_eq_mul]
  ring

lemma Pair.degree (h : Pair A D) (hs : Step A D a b m) :
    a^2 * A.d + b^2 * D.d = m^2 * A.e := by
  have hd := deg_step h.right 0 b
  rw [h.opp, zero_smul, zero_add, deg_neg, ← hs, deg_step h.left] at hd
  linarith

lemma vp_smul' (n : ℤ) (p : Dir) : vp (n • p) = (n : P) • vp p := by
  rw [vp_smul, Int.cast_smul_eq_zsmul]

lemma Step.left (hs : Step A D a b m) (t x : P) :
    A.point (t + a*x) (m*x) = A.point t 0 + x • vp (b • D.p) := by
  unfold Step at hs
  simp only [← hs, vp_add, vp_smul', smul_add, smul_smul, Arm.point, along, add_smul,
    zero_smul, zero_add, mul_comm x]
  abel

lemma point_right (D : Arm) (s v : P) (b : ℤ) (x : P) :
    D.point (s + b*x) v = D.point s v + x • vp (b • D.p) := by
  rw [Arm.point, along_add, along, vp_smul', smul_smul, mul_comm x]
  rfl

lemma Pair.step_twist (h : Pair A D) (hs : Step A D a b m) (t s v : P) :
    vp (A.B *ᵥ (b • D.p)) ⬝ᵥ (D.point s v - A.point t 0) =
      -(a * (A.d*t) + b * (D.d*s)) := by
  have hp : vp (b • D.p) ⬝ᵥ mp A.B *ᵥ D.point s v = -(b * (D.d*s)) := by
    rw [h.switch.opp, mp_neg, neg_mulVec, dotProduct_neg, vp_smul', smul_dotProduct,
      h.right.point_p, smul_eq_mul]
  rw [vp_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, (mp_symm h.left.sy).eq,
    mulVec_sub, dotProduct_sub, hp, ← hs, vp_add, vp_smul', vp_smul', add_dotProduct,
    smul_dotProduct, smul_dotProduct, h.left.point_r, h.left.point_p]
  simp only [smul_eq_mul]; ring

variable [Phases] [Division] [TorsionData] [UnaryLaws]

lemma shift_scale (A : Arm) (f : A.V) (a : ℤ) (t : P) :
    (fun x => f.val (t+a*x)) ∈ code (a^2*A.d) (a*(A.d*t)) := by
  simpa [add_comm] using code_scale (code_shift f.property t) a

variable [PhaseLaws]

namespace Pair

lemma tie_code (h : Pair A D) (hs : Step A D a b m) (f : A.V) (z : D.Sample) {t s}
    (hp : Periods (D.point s z.2 - A.point t 0)) :
    (fun x => tie ((f,m*x) : A.Sample) z (t+a*x) (s+b*x)) ∈ code (m^2*A.e) 0 := by
  have hm := code_phase (code_add_mul (shift_scale A f a t) (shift_scale D z.1 b s))
    ((Periods.of_vp (A.B *ᵥ (b • D.p))).dot hp)
  rw [h.degree hs, h.step_twist hs, add_neg_cancel, ← h.step_twist hs] at hm
  convert Submodule.smul_mem _ (tr A (A.point t 0) (D.point s z.2)) hm using 1
  funext x
  simp only [tie, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [hs.left, point_right, tr_add, mulVec_smul, ← vp_mulVec, pairing_smul_vp_right]
  ring

lemma kernel_code (h : Pair A D) (f : A.V) (z) :
    (fun u => h.kernel (f,u) z) ∈ A.W := by
  obtain ⟨a,b,m,hs,hm⟩ := h.step
  apply code_descend (h.kernel_multiplier f z) hm
  rw [mul_zero]
  obtain ⟨t,s,hc⟩ := h.exists_cross 0 z.2
  convert Submodule.sum_mem _ (t := Finset.univ) (fun i _ => h.tie_code hs f z (hc.period i)) using 1
  funext x
  rw [Finset.sum_apply]
  exact h.formula _ _ (hc.translate Periods.zero (by
    intro t s
    rw [hs.left, point_right]; abel))

end Pair
end Corridor
end OAI.NumberTheory.Langlands.ED.Code
