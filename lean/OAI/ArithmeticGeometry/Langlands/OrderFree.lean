module

public import OAI.ArithmeticGeometry.Langlands.AinfOrder.Order
public import OAI.NumberTheory.Langlands.BallField
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Freeness in towers

A standard semilocal flatness argument gives the expected rank for the
global order after extending number fields.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands


theorem box_isUnit_iff {p : ℕ} [Fact p.Prime] (x : AinfC p) :
    IsUnit x ↔ IsUnit (WittVector.constantCoeff x) :=
  ⟨fun h ↦ h.map _, fun ⟨_,h⟩ ↦ (WittVector.mkUnit (A := x) h.symm).isUnit⟩

instance (p : ℕ) [Fact p.Prime] : IsLocalRing (AinfC p) where
  isUnit_or_isUnit_of_add_one {a b} h := by
    rw [box_isUnit_iff, box_isUnit_iff]
    apply IsLocalRing.isUnit_or_isUnit_of_add_one
    rw [← map_add, h, map_one]

namespace AinfOrder
open NumberField
open scoped TensorProduct
open Module (rankAtStalk finrank)

section semilocal

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

include R in
private theorem finiteMaximalSpectrum [IsLocalRing R] [Module.Finite R S] :
    Finite (MaximalSpectrum S) := by
  let V := (IsLocalRing.maximalIdeal R).primesOver S
  have hV : V.Finite := Algebra.QuasiFinite.finite_primesOver _
  have hmem (x : MaximalSpectrum S) : x.asIdeal ∈ V :=
    ⟨inferInstance, ⟨(IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under R x.asIdeal)).symm⟩⟩
  have := hV.fintype
  exact Finite.of_injective (fun x ↦ (⟨x.asIdeal, hmem x⟩ : V))
    (fun x y h ↦ MaximalSpectrum.ext (congrArg Subtype.val h))

private theorem rank_of_dom [IsDomain R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (x : PrimeSpectrum R) :
    rankAtStalk M x = finrank R M := by
  rw [Module.rankAtStalk_eq]
  exact Ideal.finrank_fiber_eq_finrank _

private theorem free_semilocal_baseChange [IsDomain R] [Finite (MaximalSpectrum S)]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] :
    Module.Free S (S ⊗[R] M) := by
  apply Module.free_of_flat_of_finrank_eq _ _ (finrank R M)
  intro x
  let y : PrimeSpectrum (S ⧸ x.asIdeal) := ⟨⊥, Ideal.isPrime_bot⟩
  rw [← rank_of_dom _ _ y, Module.rankAtStalk_baseChange,
    Module.rankAtStalk_baseChange, rank_of_dom]

end semilocal

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]

private def equivAbsoluteAux :
    (AinfC p ⊗[ℤ] 𝓞 K) ≃ₗ[AinfC p] AinfOrder p K :=
  (Algebra.IsPushout.equiv ..).toLinearEquiv

instance : Module.Free (AinfC p) (AinfOrder p K) :=
  Module.Free.of_equiv (equivAbsoluteAux p K)

instance : Module.Finite (AinfC p) (AinfOrder p K) :=
  Module.Finite.equiv (equivAbsoluteAux p K)

theorem finrank_absolute : finrank (AinfC p) (AinfOrder p K) = finrank ℚ K := by
  rw [← (equivAbsoluteAux p K).finrank_eq, Module.finrank_baseChange,
    RingOfIntegers.rank]

instance : Nontrivial (AinfOrder p K) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_absolute]; exact Module.finrank_pos)

instance : Finite (MaximalSpectrum (AinfOrder p K)) :=
  finiteMaximalSpectrum (AinfC p) _

opaque absoluteEquiv : AinfOrder p K ≃ₗ[AinfC p] (Fin (finrank ℚ K) → AinfC p) :=
  (Module.finBasisOfFinrankEq _ _ (finrank_absolute p K)).equivFun

variable (L : Type) [Field L] [NumberField L] [Algebra K L]

theorem relativeBasis [Algebra (AinfOrder p K) (AinfOrder p L)]
    (h : ∀ x, algebraMap (AinfOrder p K) (AinfOrder p L) x = map p (algebraMap K L) x) :
    Nonempty (Module.Basis (Fin (finrank K L)) (AinfOrder p K) (AinfOrder p L)) := by
  let : Algebra (𝓞 K) (AinfOrder p L) :=
    ((algebraMap (𝓞 L) _).comp (algebraMap (𝓞 K) (𝓞 L))).toAlgebra
  have : IsScalarTower (𝓞 K) (𝓞 L) (AinfOrder p L) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (AinfC p) (AinfOrder p K) (AinfOrder p L) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [h, AlgHom.commutes]
  have : IsScalarTower (𝓞 K) (AinfOrder p K) (AinfOrder p L) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [h, map_right]
    rfl
  have : Algebra.IsPushout ℤ (𝓞 K) (AinfC p) (AinfOrder p K) :=
    .symm inferInstance
  have : Algebra.IsPushout (𝓞 K) (AinfOrder p K) (𝓞 L) (AinfOrder p L) :=
    .symm <| (Algebra.IsPushout.comp_iff ℤ _ (AinfC p) _).mp (.symm inferInstance)
  have := free_semilocal_baseChange (𝓞 K) (AinfOrder p K) (𝓞 L)
  have : Module.Free (AinfOrder p K) (AinfOrder p L) :=
    Module.Free.of_equiv (Algebra.IsPushout.equiv (𝓞 K) _ (𝓞 L) _).toLinearEquiv
  have : Module.Finite (AinfOrder p K) (AinfOrder p L) :=
    Module.Finite.of_restrictScalars_finite (AinfC p) _ _
  refine ⟨Module.finBasisOfFinrankEq _ _ ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := K))
  rw [Module.finrank_mul_finrank ℚ K L, ← finrank_absolute p K,
    Module.finrank_mul_finrank, finrank_absolute]

opaque relativeAux :
    {f : AinfOrder p L ≃ₗ[AinfC p] (Fin (finrank K L) → AinfOrder p K) //
      ∀ x y, f (map p (algebraMap K L) x * y) = x • f y} := by
  letI := (map p (algebraMap K L)).toAlgebra
  have : IsScalarTower (AinfC p) (AinfOrder p K) (AinfOrder p L) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ (AlgHom.commutes _ _).symm)
  let f := (relativeBasis p K L (fun _ ↦ rfl)).some.equivFun
  exact ⟨f.restrictScalars _, fun x y ↦ f.map_smul x y⟩

/-- Module coordinates for a number field extension. No algebra instance needed. -/
def relativeEquiv : AinfOrder p L ≃ₗ[AinfC p] (Fin (finrank K L) → AinfOrder p K) :=
  (relativeAux p K L).1

theorem relativeEquiv_mul (x y) :
    relativeEquiv p K L (map p (algebraMap K L) x * y) = x • relativeEquiv p K L y :=
  (relativeAux p K L).2 x y

end AinfOrder
end OAI.ArithmeticGeometry.Langlands
