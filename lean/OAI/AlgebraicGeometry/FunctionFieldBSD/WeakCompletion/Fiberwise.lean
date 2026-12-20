module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Fiberwise injectivity

For maps between flat modules over a Noetherian ring, fiberwise injectivity
implies universal injectivity, by prime filtration.
-/

public section

open Function TensorProduct

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fiberwise

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Flat R M] [Module.Flat R N]
    (f : M →ₗ[R] N)
    (field : ∀ (K : Type u) [Field K] [Algebra R K], Injective (f.baseChange K))

omit [IsNoetherianRing R] [Module.Flat R M] [Module.Flat R N] in
private lemma nat {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (i : A →ₗ[R] B) (x : A ⊗[R] M) :
    f.lTensor _ (i.rTensor _ x) = i.rTensor _ (f.lTensor _ x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (i.rTensor _),
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

include field

private lemma finite (L : Type*) [AddCommGroup L] [Module R L] [hL : Module.Finite R L] :
    Injective (f.lTensor L) := by
  induction hL using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton => exact injective_of_subsingleton _
  | quotient L p e =>
    let k := FractionRing (R ⧸ p.asIdeal)
    let i : L →ₗ[R] k := (IsScalarTower.toAlgHom R (R ⧸ p.asIdeal) k).toLinearMap ∘ₗ e
    have hi : Injective i := (IsFractionRing.injective ..).comp e.injective
    intro x y h
    apply Module.Flat.rTensor_preserves_injective_linearMap i hi
    have ik : Injective (f.lTensor k) := field k
    exact ik (by rw [nat,nat,h])
  | exact A B C i q hi _ h ai ci =>
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : q.rTensor M x = 0 := ci (by rw [nat,hx,map_zero,map_zero])
    obtain ⟨y,rfl⟩ := (Module.Flat.rTensor_exact M h x).mp hx'
    have hy : y = 0 := by
      apply ai
      apply Module.Flat.rTensor_preserves_injective_linearMap i hi
      rw [← nat,hx,map_zero,map_zero]
    rw [hy,map_zero]

lemma injective_lTensor (L : Type*) [AddCommGroup L] [Module R L] : Injective (f.lTensor L) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨S,fin,mem⟩ := exists_finite_submodule_left_of_setFinite _ (Set.finite_singleton x)
  obtain ⟨y,rfl⟩ := mem (Set.mem_singleton x)
  have hy : y = 0 := by
    apply finite f field
    apply Module.Flat.rTensor_preserves_injective_linearMap S.subtype S.subtype_injective
    rw [← nat,hx,map_zero,map_zero]
  rw [hy,map_zero]

lemma injective : Injective f := by
  intro x y h
  apply (TensorProduct.lid R M).symm.injective
  apply injective_lTensor f field R
  simp [h]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fiberwise
