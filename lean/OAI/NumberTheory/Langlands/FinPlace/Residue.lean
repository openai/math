module

public import OAI.NumberTheory.Langlands.FinPlace.IdealMap
public import OAI.NumberTheory.Langlands.ResRing
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox

/-! Residue equivalences, including mod prime powers. -/

public noncomputable section

open NumberField IsLocalRing

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

private lemma quot_bij {I : Ideal (𝓞 K)} {J : Ideal (integers v.Comp)}
    (h : J.comap (algebraMap (𝓞 K) _) = I)
    (n : ℕ) (hn : J = maximalIdeal _ ^ n) :
    Function.Bijective (Ideal.quotientMap J (algebraMap (𝓞 K) _) h.ge) := by
  subst I J
  refine ⟨Ideal.quotientMap_injective, fun x => ?_⟩
  obtain ⟨y, hy⟩ := integers.reduce_surjective v.Comp n x
  obtain ⟨_, he, z, rfl⟩ := v.denseRange_int.inter_open_nonempty _
    (integers.isLocallyConstant_reduce v.Comp n {x}) ⟨y, hy⟩
  exact ⟨Ideal.Quotient.mk _ z, he⟩

/-- Residue rings modulo the n-th powers. -/
def resRingEquiv (n : ℕ) :
    (𝓞 K ⧸ v.asIdeal ^ n) ≃+* ResRing v.Comp n :=
  RingEquiv.ofBijective _ (quot_bij v (v.comap_maximalIdeal_pow n) n rfl)

/-- Residue fields. -/
def residueEquiv :
    (𝓞 K ⧸ v.asIdeal) ≃+* resField v.Comp :=
  RingEquiv.ofBijective _ (quot_bij v v.comap_maximalIdeal 1 (pow_one _).symm)

lemma resRingEquiv_mk (n : ℕ) (x) :
    v.resRingEquiv n (Ideal.Quotient.mk _ x) =
      integers.reduce v.Comp n (algebraMap (𝓞 K) _ x) := by rfl

lemma residueEquiv_mk (x) :
    v.residueEquiv (Ideal.Quotient.mk _ x) =
      residue (integers v.Comp) (algebraMap (𝓞 K) _ x) := by rfl

lemma resCard_comp : resCard v.Comp = v.q :=
  (Nat.card_congr v.residueEquiv.toEquiv).symm

end OAI.NumberTheory.Langlands.FinPlace
