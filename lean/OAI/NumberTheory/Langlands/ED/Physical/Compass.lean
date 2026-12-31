module

public import OAI.NumberTheory.Langlands.ED.Physical.Torches
public import OAI.NumberTheory.Langlands.QuaternionicBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (Q : QuatStr E)

def turn (q : Label) (x : E) := q.z • x - q.w • Q.J x

def face (x y : E) : Label := ⟨⟪y,x⟫_ℂ,Q.omega x y⟩

lemma face_turn (q : Label) (x y : E) :
    face Q (turn Q q x) y = q * face Q x y := by
  have k : Q.omega (Q.J x) y = -⟪x,y⟫_ℂ := by
    rw [Q.omega_apply, Q.sq, inner_neg_left]
  change face Q (turn Q q x) y =
    ⟨q.z * ⟪y, x⟫_ℂ - q.w * conj (Q.omega x y),
     q.z * Q.omega x y + q.w * conj ⟪y, x⟫_ℂ⟩
  unfold face turn
  congr 1
  · rw [inner_sub_right,inner_smul_right,inner_smul_right,Q.omega_apply,inner_conj_symm]
  · simp [k]

lemma face_halo (q : Label) (x y : E) :
    (q * face Q x y).halo = -2 * (⟪y,turn Q q x⟫_ℂ).re := by
  rw [← face_turn]; rfl

lemma face_gap {x : E} (hx : ‖x‖ = 1) (q : Label) :
    face Q (turn Q q x) x = q := by
  rw [face_turn,face,Q.omega_self,inner_self_eq_norm_sq_to_K,hx]
  norm_num
  change Label.mk (q.z * 1 - _) (q.z * 0 + _) = q
  simp

lemma turn_unit {q : Label} (hq : q.Unit) {x : E} (hx : ‖x‖ = 1) :
    ‖turn Q q x‖ = 1 := by
  have g : ⟪q.z • x, q.w • Q.J x⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_smul_right,← inner_conj_symm, ← Q.omega_apply, Q.omega_self]
    simp
  have r := norm_sub_sq (𝕜 := ℂ) (q.z • x) (q.w • Q.J x)
  rw [g,norm_smul,norm_smul,Q.J.norm_map,hx] at r
  have t : ‖turn Q q x‖^2 = 1 := by
    unfold turn
    rw [r]
    simpa [Label.Unit] using hq
  nlinarith [norm_nonneg (turn Q q x)]

end OAI.NumberTheory.Langlands.ED.Physical
