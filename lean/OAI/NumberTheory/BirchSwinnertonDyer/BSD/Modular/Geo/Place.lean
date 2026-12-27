module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Aut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import Mathlib.Analysis.Complex.Cardinality

/-!
# A place above `q`
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Common

variable (q : Nat.Primes)

/-- Embed algebraic numbers using the project's prolongation at q. -/
def atRat : AlgebraicClosure ℚ →+* Cp q :=
  (algebraMap (PadicAlgCl q) (Cp q)).comp (ratPlace q).prolong.toRingHom

lemma atRat_loc (σ : Gq q) (x : AlgebraicClosure ℚ) :
    atRat q (loc q σ x) = σ • atRat q x := by
  refine Eq.trans ?_ (Hodge.Cp.smul_algebraMap σ ((ratPlace q).prolong x)).symm
  exact congrArg (algebraMap (PadicAlgCl q) (Cp q))
    ((Place.finite (ratPlace q)).loc_apply σ x)

open Cardinal Filter in
lemma atPlace_exists :
    ∃ p : ℂ ≃+* Cp q, ∀ x, p (qbarComplex x) = atRat q x := by
  have := qbar_countable
  refine exists_equiv_ext (mk_complex.symm ▸ aleph0_lt_continuum) ?_
    qbarComplex.toRingHom (atRat q) (RingHom.injective _) (RingHom.injective _)
  have hc : #(PadicAlgCl q) = #ℂ :=
    Cardinal.mk_congr (exists_equivComplex ℚ_[q]).some.toEquiv
  let i := algebraMap (PadicAlgCl q) (Cp q)
  refine le_antisymm (hc ▸ mk_le_of_injective i.injective) ?_
  have hx (x : Cp q) : ∃ u : ℕ → PadicAlgCl q, Tendsto (i ∘ u) atTop (nhds x) := by
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff_seq_limit.mp (Hodge.Cp.denseRange q x)
    choose u hu using hv
    exact ⟨u, (show i ∘ u = v from funext hu).symm ▸ hv'⟩
  choose u hu using hx
  have hi : Function.Injective u :=
    fun x y h => tendsto_nhds_unique (h ▸ hu x) (hu y)
  simpa [mk_arrow, hc] using mk_le_of_injective hi

/-- A ring isomorphism extending our fixed prolongation.
**Not continuous** for the ordinary topology on ℂ. -/
def atPlace : ℂ ≃+* Cp q := (atPlace_exists q).choose

lemma atPlace_qbarComplex (x : AlgebraicClosure ℚ) :
    atPlace q (qbarComplex x) = atRat q x :=
  (atPlace_exists q).choose_spec x

scoped instance : Algebra ℂ (Cp q) := (atPlace q).toRingHom.toAlgebra

lemma complex_send (x : ℂ) : algebraMap ℂ (Cp q) x = atPlace q x := rfl

/-- Action of the q-adic decomposition group on ℂ (modelled by
the local absolute Galois group). -/
def atGal : Gq q →* (ℂ ≃+* ℂ) where
  toFun σ := (atPlace q).trans <|
    (MulSemiringAction.toRingEquiv (Gq q) (Cp q) σ).trans (atPlace q).symm
  map_one' := DFunLike.ext _ _ fun x => by
    change (atPlace q).symm ((1 : Gq q) • atPlace q x) = x
    rw [one_smul, RingEquiv.symm_apply_apply]
  map_mul' σ τ := DFunLike.ext _ _ fun x => by
    change (atPlace q).symm ((σ * τ) • atPlace q x) =
      (atPlace q).symm (σ • atPlace q ((atPlace q).symm (τ • atPlace q x)))
    rw [mul_smul, RingEquiv.apply_symm_apply]

lemma atPlace_atGal (σ : Gq q) (x : ℂ) :
    atPlace q (atGal q σ x) = σ • atPlace q x := (atPlace q).apply_symm_apply _

lemma autRat_atGal (σ : Gq q) : autRat (atGal q σ) = loc q σ := by
  refine DFunLike.ext _ _ fun x => qbarComplex.injective ((atPlace q).injective ?_)
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [qbarComplex_autRat, atPlace_atGal, atPlace_qbarComplex, atPlace_qbarComplex, atRat_loc]

section Tower
variable (A : Type*) [CommSemiring A]

/-- Restrict a Cp-algebra along atPlace. -/
abbrev archAlgebra [Algebra (Cp q) A] : Algebra ℂ A :=
  ((algebraMap (Cp q) A).comp (algebraMap ℂ (Cp q))).toAlgebra

lemma archTower [Algebra (Cp q) A] :
    letI := archAlgebra q A
    IsScalarTower ℂ (Cp q) A := by
  let := archAlgebra q A
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- Get a Cp-algebra from an ℂ-algebra. -/
abbrev atAlgebra [Algebra ℂ A] : Algebra (Cp q) A :=
  ((algebraMap ℂ A).comp (atPlace q).symm.toRingHom).toAlgebra

lemma atTower [Algebra ℂ A] :
    letI := atAlgebra q A
    IsScalarTower ℂ (Cp q) A := by
  let := atAlgebra q A
  exact IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap ℂ A) ((atPlace q).symm_apply_apply x).symm

variable [Algebra ℂ A] [Algebra (Cp q) A] [IsScalarTower ℂ (Cp q) A]

lemma from_arch (x : ℂ) :
    algebraMap (Cp q) A (atPlace q x) = algebraMap ℂ A x :=
  (IsScalarTower.algebraMap_apply ℂ (Cp q) A x).symm

lemma to_arch (x : Cp q) :
    algebraMap ℂ A ((atPlace q).symm x) = algebraMap (Cp q) A x := by
  rw [← from_arch q A, RingEquiv.apply_symm_apply]

variable {A} {B : Type*} [CommSemiring B] [Algebra ℂ B] [Algebra (Cp q) B] [IsScalarTower ℂ (Cp q) B]

lemma over_atGal_iff (f : A → B) (σ : Gq q) :
    (∀ x : ℂ, f (algebraMap ℂ A x) = algebraMap ℂ B (atGal q σ x)) ↔
    (∀ x : Cp q, f (algebraMap (Cp q) A x) = algebraMap (Cp q) B (σ • x)) := by
  rw [(atPlace q).surjective.forall]
  simp_rw [← atPlace_atGal, from_arch]

lemma algHom_place (f : A →ₐ[ℂ] B) (x : Cp q) :
    f (algebraMap (Cp q) A x) = algebraMap (Cp q) B x := by
  rw [← to_arch q A, f.commutes, to_arch]

end Tower

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
