module

public import OAI.NumberTheory.Langlands.ED.Physical.Tint
public import OAI.NumberTheory.Langlands.ED.Physical.Compass

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (Q : QuatStr E) (t : Tint)

lemma jsq (x : E) : t.val • Q.J (t.val • Q.J x) = -x := by
  rw [Q.J.map_smulₛₗ,Q.sq,smul_smul]
  change (t.val * conj t.val) • _ = _
  rw [Complex.mul_conj, ← Complex.sq_norm,t.property]
  simp

/-- Tint the quaternionic structure. -/
def glow : QuatStr E where
  J := {
    toFun := fun x => t.val • Q.J x
    map_add' x y := by simp
    map_smul' c x := by rw [Q.J.map_smulₛₗ]; exact smul_comm ..
    invFun := fun x => -(t.val • Q.J x)
    left_inv x := by dsimp only; rw [jsq,neg_neg]
    right_inv x := by dsimp only; rw [map_neg,smul_neg,jsq,neg_neg]
    norm_map' x := by change ‖t.val • Q.J x‖ = _; simp [norm_smul,t.property]
  }
  sq := jsq Q t

lemma glow_J (x : E) : (glow Q t).J x = t.val • Q.J x := rfl

lemma glow_turn (x : E) (p : Label) :
    turn (glow Q t) p x = turn Q (rawLabel t p) x := by
  rw [turn,glow_J,smul_smul,mul_comm]
  rfl

lemma glow_face (x y : E) :
    face (glow Q t) x y = tint t (face Q x y) := by
  unfold face
  rw [QuatStr.omega_apply,Q.omega_apply,glow_J,inner_smul_left]
  rfl

local notation "ι" => Complex.I

attribute [local instance] InnerProductSpace.complexToReal

private def evenPart (T : E →L[ℝ] E) (x : E) := T x - ι • T (ι • x)

variable (T : E →L[ℝ] E)

private lemma even_add (x y : E) : evenPart T (x+y) = evenPart T x + evenPart T y := by
  simp only [evenPart,smul_add,map_add]
  abel

private lemma even_real (r : ℝ) (x : E) : evenPart T (r • x) = r • evenPart T x := by
  unfold evenPart
  rw [smul_comm ι r, map_smul, map_smul, smul_sub, smul_comm ι r]

private lemma even_i (x : E) : evenPart T (ι • x) = ι • evenPart T x := by
  unfold evenPart
  rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,map_neg,smul_neg,
    smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

private lemma even_smul (c : ℂ) (x : E) : evenPart T (c • x) = c • evenPart T x := by
  rw [← Complex.re_add_im c]
  simp only [add_smul,mul_smul,Complex.coe_smul,even_add,even_real,even_i]

private lemma proj_eval (x : E) :
    Q.proj T x = (4:ℝ)⁻¹ • (evenPart T x - Q.J (evenPart T (Q.J x))) := by
  have a : (Q.act .one).symm x = x := by
    apply (Q.act .one).injective
    rw [LinearIsometryEquiv.apply_symm_apply,Q.act_one]
  have b : (Q.act .i).symm x = -(ι • x) := by
    apply (Q.act .i).injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_neg,Q.act_i,smul_smul]
    simp
  have c : (Q.act .j).symm x = -Q.J x := by
    apply (Q.act .j).injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_neg,Q.act_j,Q.sq,neg_neg]
  have d : (Q.act .k).symm x = -(ι • Q.J x) := by
    apply (Q.act .k).injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_neg,Q.act_k,Q.J_I,Q.sq]
    simp [smul_smul]
  rw [Q.proj_apply,Q4.sum]
  simp only [smul_apply,add_apply,
    Q.conjAct_apply,a,b,c,d,Q.act_one,Q.act_i,Q.act_j,Q.act_k,evenPart,map_sub,map_neg,smul_neg,
    Q.J_I]
  congr 1
  abel

lemma glow_proj : (glow Q t).proj = Q.proj := by
  ext T x
  rw [proj_eval,proj_eval,glow_J,glow_J,even_smul,Q.J.map_smulₛₗ,smul_smul]
  rw [Complex.mul_conj,← Complex.sq_norm,t.property]
  simp

end OAI.NumberTheory.Langlands.ED.Physical
