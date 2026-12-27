module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models.Limit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models.Idempotent
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models.Representation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Models.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
# Algebraic models: assembling local and multiplicity results
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.P8.Models

open CategoryTheory BSD BSD.Common BSDSpec.Abelian
open scoped TensorProduct

open scoped RepNotation

section

variable {K : Type} [Field K] [NumberField K] [Places K]

open Polynomial in
lemma alg (E : Euler (FPlace K)) (h : ∀ v n, IsAlgebraic ℚ ((E v).coeff n)) (v n) :
    IsAlgebraic ℚ ((ofCovariant E v).coeff n) := by
  rw [ofCovariant, comp_C_mul_X_coeff, coeff_reverse]
  have hh : IsAlgebraic ℚ (q v : ℂ) := by
    rw [← map_natCast (algebraMap ℚ ℂ)]
    exact (isIntegral_algebraMap).isAlgebraic
  exact (h _ _).mul (hh.pow _)

open Polynomial in
lemma cov_map (E D : Euler (FPlace K)) (p : ℂ →+* ℂ)
    (h : ∀ v, (E v).map p = D v) (v) :
    (ofCovariant E v).map p = ofCovariant D v := by
  ext n
  rw [coeff_map, ofCovariant, ofCovariant, ← h]
  rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff]
  simp only [coeff_reverse, coeff_map,
    natDegree_map_eq_of_injective p.injective, map_mul, map_pow, map_natCast]

section
variable {G X R : Type*} [Monoid G] [AddCommGroup X] [Module ℂ X]
variable [Ring R] [Algebra ℂ R]

lemma rep_conj (ρ : Representation ℂ G X)
    (a : R →ₐ[ℂ] Module.End ℂ X)
    (ha : ∀ r g v, a r (ρ g v) = ρ g (a r v))
    {x y : R} (h : IsConj x y) :
    Nonempty (rangeRep ρ _ (ha x) ≃ᵣ rangeRep ρ _ (ha y)) := by
  obtain ⟨u,h⟩ := h
  have hu := (Module.End.isUnit_iff _).mp (u.isUnit.map a)
  let e : ρ ≃ᵣ ρ := .ofLinearEquiv (.ofBijective _ hu) (ha u)
  refine ⟨rangeRep.congr e fun t => ?_⟩
  have h' : a u * a x = a y * a u := by rw [← map_mul, ← map_mul, h.eq]
  exact DFunLike.congr_fun h' t

lemma hom_rank {Y Z W : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
    {α : Representation ℂ G X} {β : Representation ℂ G Y}
    {γ : Representation ℂ G Z} {δ : Representation ℂ G W}
    (i : α ≃ᵣ γ) (j : β ≃ᵣ δ) :
    Module.finrank ℂ (α →ᵣ β) = Module.finrank ℂ (γ →ᵣ δ) := by
  refine LinearEquiv.finrank_eq {
    toFun u := j.toIntertwiningMap.comp (u.comp i.symm.toIntertwiningMap)
    invFun u := j.symm.toIntertwiningMap.comp (u.comp i.toIntertwiningMap)
    left_inv := fun u => ?_
    right_inv := fun u => ?_
    map_add' := fun x y => ?_
    map_smul' := fun a x => ?_ }
  all_goals ext z; simp
end

variable (A : AV K) (e : A.spec.Coeff)
variable {F : Type} [Field F] [Algebra K F]
variable {x y : ℂ ⊗[ℤ] End A.toGS}

omit [NumberField K] [Places K] in
lemma pts_conj (h : IsConj x y) :
    Nonempty (A.projPtsRep F x ≃ᵣ A.projPtsRep F y) :=
  rep_conj (A.ptsRep ℂ F) _ (A.ptAction_comm F) h

lemma projEuler_conj (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (h : IsConj x y) :
    A.projEuler x = A.projEuler y := by
  funext v
  let := padicComplex (auxPrime v)
  obtain ⟨j⟩ : Nonempty (A.projρVC (auxPrime v) x ≃ᵣ A.projρVC (auxPrime v) y) :=
    rep_conj _ _ (GS.actVpC_comm _) h
  rw [A.eulerCompatible.proj_eq_frobPoly hx v _ (auxPrime_ne v),
    A.eulerCompatible.proj_eq_frobPoly hy v _ (auxPrime_ne v)]
  exact frobPoly_equiv true j v

omit [NumberField K] [Places K] in
lemma projRank_conj (h : IsConj x y) :
    A.projRank x = A.projRank y :=
  (pts_conj (F := K) A h).some.toLinearEquiv.finrank_eq

lemma projector (he : IsIdempotentElem e) : Projector A.spec e := by
  obtain ⟨he₀,hu⟩ := coefficients A.spec A.spec_isAV e he
  refine ⟨he₀,hu,?_,?_⟩
  · intro D h
    obtain rfl := (isProj_iff A e he D).mp h
    exact alg _ (A.eulerCompatible.proj_algebraic (he.map _))
  · intro a ha
    have h' := ha.1.map (includeCoeff _)
    have hc : IsConj (coeffEquiv _ e) (coeffEquiv _ (includeCoeff _ a)) :=
      (coeffEquiv _).toAlgHom.toMonoidHom.map_isConj ha.2
    constructor
    · rw [projRank_eq, projRank_eq]
      exact projRank_conj A hc.symm
    · intro D
      rw [isProj_iff A _ he, isProj_iff A _ h', projEuler_conj A (he.map _) (h'.map _) hc]
      exact id

omit [NumberField K] [Places K] in
lemma commute (σ : ℂ ≃+* ℂ) :
    coeffEquiv _ (conjugate _ σ e) = moveCoeff σ.toRingHom (coeffEquiv _ e) := by
  induction e using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul _ _ => rfl

variable [NumberField F] [IsGalois K F] (r : F →ₐ[K] AlgebraicClosure K)
variable {T S : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
  (τ : Representation ℂ Gal(F/K) T)

include r in
lemma twist_conj (he : IsIdempotentElem e) (b : A.spec.Coeff) (hb : IsIdempotentElem b)
    (hc : IsConj e b) (ρ : Representation ℂ Gal(F/K) S) (i : τ ≃ᵣ ρ) :
    multiplicity A.spec b ρ = multiplicity A.spec e τ ∧
    ∀ D, IsArtin A.spec e τ D → IsArtin A.spec b ρ D := by
  have h : IsConj (coeffEquiv _ e) (coeffEquiv _ b) :=
    (coeffEquiv _).toAlgHom.toMonoidHom.map_isConj hc
  constructor
  · rw [multiplicity_eq, multiplicity_eq]
    exact (hom_rank i (pts_conj A h).some).symm
  · intro D
    rw [isArtin_iff A _ _ r he, isArtin_iff A _ _ r hb]
    obtain ⟨u,h⟩ := h
    rw [A.twistEuler_conj _ u h.eq, A.twistEuler_equiv _ (i.pullEquiv _)]
    exact id

include r in
lemma twist (he : IsIdempotentElem e) : Twist A.spec e τ where
  rep := model_exists τ
  rep_unique a b := model_unique τ a b
  conjugates := conjugates τ
  algebraic D hd := by
    obtain rfl := (isArtin_iff A _ _ r he D).mp hd
    exact alg _ (A.twistEuler_algebraic (he.map _) (openKer_pull_quotient τ r))
  models e₀ τ₀ he₀ hτ₀ := by
    have := hτ₀.1
    exact twist_conj A e r τ he _ (he₀.1.map _) he₀.2 _ hτ₀.2.some
  symmetry σ {_} _ _ _ ρ h := by
    constructor
    · rw [multiplicity_eq, multiplicity_eq, commute]
      exact move_multiplicity A _ τ ρ σ.toRingHom h
    · intro D hd
      obtain rfl := (isArtin_iff A _ _ r he D).mp hd
      rw [isArtin_iff A _ _ r (he.map _), commute]
      exact funext (cov_map _ _ _ fun v =>
        move_euler A _ τ ρ σ.toRingHom v r (he.map _) h)
end
end BSDSpec.P8.Models

namespace BSDSpec.P8
open Models

public theorem models : Models where
  projectors {K} _ _ A e hA := by
    let := BSD.Places.canonical K
    exact projector hA.av e
  twists {K _} _ _ _ _ _ _ A e _ _ _ _ τ hA := by
    let := BSD.Places.canonical K
    exact twist hA.av e IsAlgClosed.lift τ
  realizations := realize
  sel := sel_limit

end BSDSpec.P8

end OAI.NumberTheory.BirchSwinnertonDyer
