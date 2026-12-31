module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Realizer
public import OAI.NumberTheory.Langlands.BdRPlus.Ainf
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Fontaine

/-! Realizing the Fontaine prism. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open ArithmeticGeometry.Langlands NumberTheory.Langlands

open _root_.WittVector BdRPlus

variable (p : ℕ) [Fact p.Prime]

private lemma powers (n : ℕ) : ∃ x : AinfC p,
    Ainf.theta p _ x = inc p (root p n) ∧ x ^ p ^ n = teichmuller p (Tilt.eps p) := by
  obtain ⟨y,hy⟩ : ∃ y, y ^ p ^ n = Tilt.eps p := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨y,h : y ^ p = z⟩ := (AG.pfrobEquiv _ p).surjective z
      exact ⟨y,by rw [pow_succ',pow_mul,h,hz]⟩
  refine ⟨teichmuller p y,?_,by rw [← map_pow,hy]⟩
  rw [Ainf.theta_teichmuller]
  apply Subtype.ext
  change y.val.val 0 = algebraMap (QpBar p) _ (Sen.zeta p n)
  rw [← y.val.val_pow_p_pow n,zero_add,← Tilt.val_pow,
    show y.val ^ p ^ n = _ from congrArg Subtype.val hy,Tilt.val_eps]

private lemma complete : (fontaine p).Complete where
  reg := by
    change IsRegular (p : AinfC p)
    apply IsRegular.of_ne_zero
    intro h
    apply (NeZero.ne (p : Cp p))
    have e := congrArg (Ainf.theta p _) h
    rw [map_zero,map_natCast] at e
    exact congrArg Subtype.val e
  adic := by
    change IsAdicComplete (Ideal.span {(p : AinfC p)}) (AinfC p)
    infer_instance

open FF

lemma realizer [PeriodRings] [PeriodRingModel] [Theory] [Theta] [PeriodRealization]
    [WittData] [Divisors] : Nonempty (Realizer p) := by
  classical
  have h (g : Gp p) (x : Cp p) : ‖g • x‖ ≤ ‖x‖ :=
    le_of_eq (by simpa only [smul_zero, dist_zero_right] using dist_smul g x 0)
  let act (g : Gp p) : AinfC p →+* AinfC p := if g = 1 then .id _ else
    Ainf.map p (MulSemiringAction.toRingHom _ _ g) (h g)
  have eq (g) (x) : ofAinf p (act g x) = g • ofAinf p x := by
    by_cases e : g = 1
    · simp [act,e]
    · unfold act
      rw [ite_eq_right e]
      exact (smul_ofAinf g (h g) x).symm
  exact ⟨{
    toPrism := fontaine p
    complete := complete p
    ι := ofAinf p
    ι_σ := ofAinf_algebraMap
    θ_ι := theta_ofAinf
    act := act
    act_one := ite_eq_left rfl
    ι_act := eq
    μ := (teichmuller p (Tilt.eps p) - 1 : AinfC p)
    associate := associated_ofAinf_mu p
    rootLift n := (powers p n).imp fun _ h => ⟨h.1,congrArg (· - 1) h.2⟩
  }⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
