module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire

/-!
# The local factors at two and three
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Counts

open Common WeierstrassCurve

private lemma small (p : Nat.Primes) (h : (model 1 (ZMod p.val)).Δ ≠ 0) (hp : p.val ≠ 389) :
    E.ap p = p.val - (Fintype.card {t : ZMod p.val × ZMod p.val //
      t.2^2+t.2 = t.1^3+t.1^2-2*t.1} : ℤ) := by
  let w := model 1 (ZMod p.val)
  have : w.IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
  let e : w.toAffine.Point ≃ Option {t : ZMod p.val × ZMod p.val //
      t.2^2+t.2 = t.1^3+t.1^2-2*t.1} :=
    (Affine.pointEquiv _).trans (Equiv.optionCongr ((Equiv.refl _).subtypeEquiv fun _ => by
      simp [Affine.equation_iff,w,model,toAffine, sub_eq_add_neg]))
  rw [ap p hp,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option]
  omega

theorem ap_small (p : Nat.Primes) (hp : p.val = 2 ∨ p.val = 3) : E.ap p = -2 := by
  rcases (show p = ⟨2,by decide⟩ ∨ p = ⟨3,by decide⟩ from hp.imp Subtype.ext Subtype.ext)
    with rfl|rfl <;>
    rw [small _ (by rw [Δ_model]; decide) (by decide)] <;> decide +kernel

private abbrev t : Nat.Primes := ⟨2, by decide⟩
private abbrev u : Nat.Primes := ⟨3, by decide⟩

theorem ap2 : E.ap ⟨2, by decide⟩ = -2 := ap_small _ (.inl rfl)
theorem ap3 : E.ap ⟨3, by decide⟩ = -2 := ap_small _ (.inr rfl)

private lemma ct :
    ZMod.χ₄ t.val = 0 ∧ ZMod.χ₈' t.val = 0 ∧
    ZMod.χ₄ u.val = -1 ∧ ZMod.χ₈' u.val = 1 := by decide

theorem gap : F0.degree ⟨2,by decide⟩ = 0 ∧ F1.degree ⟨2,by decide⟩ = 0 := by
  rw [twist0.2,twist1.2,_root_.ite_eq_left ct.2.1,_root_.ite_eq_left ct.1]
  trivial

theorem ap3_F0 : F0.ap ⟨3,by decide⟩ = -2 := by
  rw [twist0.1,ct.2.2.2,one_mul,ap3]

/-- Local quotient factor to restore (centered coordinate). -/
def localFactor (p : Nat.Primes) (z : ℂ) : ℂ :=
  F1.euler.D (ratPlace p) z ^ 2 / (E.euler.D (ratPlace p) z * F0.euler.D (ratPlace p) z)

private lemma at_three' (s : ℂ) :
    localFactor u (s-1) =
      let x := (3 : ℂ)^(-s)
      ((1-2*x+3*x^2)/(1+2*x+3*x^2))^2 := by
  have d : E.degree u = 2 := by rw [E.degree_two,conductorE]; decide
  norm_num [localFactor, EC.D_eq,EC.eulerPoly,EC.detCoeff,twist0.2,twist1.2,d,
    twist0.1,twist1.1,ap_small u (.inr rfl),ct.2.2.1,ct.2.2.2,
    show (u.val:ℂ) = 3 by norm_num [u],div_pow,map_ofNat]
  ring

theorem at_three (z : ℂ) :
    localFactor ⟨3,by decide⟩ z =
      let x := (3 : ℂ)^(-1-z)
      ((1-2*x+3*x^2)/(1+2*x+3*x^2))^2 := by
  simpa [show -(z+1) = -1-z by ring] using at_three' (z+1)

theorem restore :
    localFactor ⟨3,by decide⟩ 0 = 1/9 ∧ localFactor ⟨2,by decide⟩ 0 = 2/5 := by
  constructor
  · norm_num [at_three,Complex.cpow_neg]
  · have d : E.degree t = 2 := by rw [E.degree_two,conductorE]; decide
    rw [localFactor,show (0:ℂ) = 1-1 by ring,EC.D_eq,EC.D_eq,EC.D_eq]
    norm_num [EC.eulerPoly,EC.detCoeff,ap2,F0.ap_of_zero gap.1,F1.ap_of_zero gap.2,gap,
      Complex.cpow_neg,map_ofNat,
      show E.degree ⟨2,by decide⟩ = 2 from d]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Counts
