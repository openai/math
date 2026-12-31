module

public import OAI.NumberTheory.Langlands.ED.Physical.Glow

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (Q : QuatStr E)
open scoped InnerProductSpace

lemma turn_complex (z : ℂ) (x : E) : turn Q ⟨z,0⟩ x = z • x := by
  simp [turn]

lemma turn_sum (q r : Label) (x : E) :
    turn Q ⟨q.z+r.z,q.w+r.w⟩ x = turn Q q x + turn Q r x := by
  simp only [turn,add_smul]
  abel

lemma turn_add (q : Label) (x y : E) :
    turn Q q (x+y) = turn Q q x + turn Q q y := by
  simp only [turn,map_add,smul_add]
  abel

lemma turn_smul (q : Label) (c : ℝ) (x : E) :
    turn Q q (c • x) = c • turn Q q x := by
  rw [← Complex.coe_smul, ← Complex.coe_smul,turn,turn,Q.J.map_smulₛₗ,
    Complex.conj_ofReal,smul_comm q.z,smul_comm q.w,smul_sub]

lemma turn_mul (q r : Label) (x : E) :
    turn Q (q*r) x = turn Q q (turn Q r x) := by
  change (_ - _) • x - (_ + _) • Q.J x = _
  simp [turn,Q.J.map_smulₛₗ,smul_sub,add_smul,sub_smul,smul_smul]
  abel

lemma turn_sq (q : Label) (x : E) :
    ‖turn Q q x‖^2 = (‖q.z‖^2 + ‖q.w‖^2) * ‖x‖^2 := by
  have g : ⟪q.z • x, q.w • Q.J x⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_smul_right,← inner_conj_symm, ← Q.omega_apply, Q.omega_self]
    simp
  rw [turn,norm_sub_sq (𝕜 := ℂ),g,norm_smul,norm_smul,Q.J.norm_map]
  simp
  ring

def quarter : Q4 → Label
| .one => ⟨1,0⟩
| .i => ⟨Complex.I,0⟩
| .j => ⟨0,-1⟩
| .k => ⟨0,-Complex.I⟩

lemma turn_quarter (n : Q4) (x : E) : turn Q (quarter n) x = Q.act n x := by
  cases n <;> simp [quarter,turn,Q.act_one,Q.act_i,Q.act_j,Q.act_k]

lemma pass_glow (t : Tint) (R : QuatStr F) (f : E →ₗ[ℂ] F) (h : ∀ x, R.J (f x) = f (Q.J x)) :
    ∀ q x, turn (glow R t) q (f x) = f (turn (glow Q t) q x) := by
  intro q x
  simp only [turn,glow_J,h,map_sub,map_smul]

lemma face_self (x : E) : face Q x x = ⟨↑(‖x‖^2),0⟩ := by
  simp [face,inner_self_eq_norm_sq_to_K]

lemma face_star (x y : E) : star (face Q x y) = face Q y x := by
  change Label.mk (conj ⟪y,x⟫_ℂ) (-Q.omega x y) = _
  rw [inner_conj_symm,Q.omega_swap,neg_neg]
  rfl

lemma face_bound (x y : E) :
    ‖(face Q x y).z‖^2 + ‖(face Q x y).w‖^2 ≤ (‖x‖ * ‖y‖)^2 := by
  let a := face Q x y
  let t := turn Q (star a) x
  have k := congrArg Label.z (face_turn Q (star a) x y)
  change ⟪y,t⟫_ℂ = (conj a.z)*a.z - -a.w*conj a.w at k
  let d := ‖a.z‖^2 + ‖a.w‖^2
  have kd : ⟪y,t⟫_ℂ = ↑d := by
    rw [k,mul_comm,neg_mul,Complex.mul_conj,Complex.mul_conj]
    simp [d,Complex.sq_norm]
  have n : ‖t‖^2 = d * ‖x‖^2 := by
    rw [turn_sq]
    change (‖conj a.z‖^2 + ‖-a.w‖^2)*_ = _
    simp [d]
  have h : ‖⟪y,t⟫_ℂ‖^2 ≤ (‖y‖ * ‖t‖)^2 := by gcongr; exact norm_inner_le_norm ..
  rw [kd,Complex.norm_real, Real.norm_eq_abs,sq_abs,mul_pow,n] at h
  change d ≤ _
  by_contra! g
  nlinarith only [h,g]

attribute [local instance] InnerProductSpace.complexToReal

lemma glow_commutes (t : Tint) : (glow Q t).Commutes = Q.Commutes := by
  ext f
  constructor
  · intro h
    rw [← (glow Q t).proj_eq h,glow_proj]
    exact Q.commutes_proj f
  · intro h
    rw [← Q.proj_eq h,← glow_proj Q t]
    exact (glow Q t).commutes_proj f

end OAI.NumberTheory.Langlands.ED.Physical
