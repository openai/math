module

public import OAI.NumberTheory.Langlands.PlaceFamily
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.NumberTheory.Langlands.PlacesRational

/-! Absolute tensor decompositions (over ℚ). -/

public noncomputable section

open NumberField
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands

open Langlands

variable (K : Type) [Field K] [NumberField K] (p : Nat.Primes)

private lemma aux (v : Place ℚ) (u : Place K) {k : Type}
    [NontriviallyNormedField k] [CharZero k] [NormedAlgebra k v.Comp]
    (h : ∀ x, u.abv (algebraMap ℚ K x) = ‖algebraMap ℚ k x‖) :
    u.restrict (algebraMap ℚ K) = v :=
  Place.ext fun x => by
    rw [Place.abv_restrict, h, ← v.norm_algebraMap,
      IsScalarTower.algebraMap_apply ℚ k v.Comp, norm_algebraMap']

lemma realPlaceFamily :
    PlaceFamily ℚ ℝ (fun v : InfinitePlace K => v.toPlace) where
  inj := fun _ _ => Place.infinite.inj
  mem_range {u} hu := by
    cases u with
    | infinite v => exact ⟨v, rfl⟩
    | finite v => cases aux K (default : InfinitePlace ℚ).toPlace v.toPlace hu
  dense := Rat.denseRange_cast

lemma padicPlaceFamily :
    PlaceFamily ℚ ℚ_[p.val] (fun v : AbovePrime K p => v.1.toPlace) where
  inj := fun _ _ h => Subtype.ext (Place.finite.inj h)
  mem_range {u} hu := by
    let : Fact ((FinPlace.ratEquiv.symm p).p.val = p.val) := ⟨by simp⟩
    have h := aux K (FinPlace.ratEquiv.symm p).toPlace u hu
    cases u with
    | infinite _ => cases h
    | finite v =>
      exact ⟨⟨v, by
        rw [← v.p_restrict (algebraMap ℚ K), Place.finite.inj h, FinPlace.p_ratEquiv_symm]⟩, rfl⟩
  dense := Padic.denseRange_ratCast _


@[expose] section

/-- Tensor decomposition over ℝ. -/
abbrev realTensorEquiv : ℝ ⊗[ℚ] K ≃ₐ[ℝ] (Π v : InfinitePlace K, v.Comp) :=
  (realPlaceFamily K).tensorEquiv

lemma realTensorEquiv_tmul (x : ℝ) (y : K) :
    realTensorEquiv K (x ⊗ₜ[ℚ] y) = algebraMap ℝ _ x * algebraMap K _ y :=
  (realPlaceFamily K).tensorEquiv_tmul x y

/-- Tensor decomposition over ℚp. -/
abbrev padicTensorEquiv : ℚ_[p.val] ⊗[ℚ] K ≃ₐ[ℚ_[p.val]] (Π v : AbovePrime K p, v.1.Comp) :=
  (padicPlaceFamily K p).tensorEquiv

lemma padicTensorEquiv_tmul (x : ℚ_[p.val]) (y : K) :
    padicTensorEquiv K p (x ⊗ₜ[ℚ] y) = algebraMap ℚ_[p.val] _ x * algebraMap K _ y :=
  (padicPlaceFamily K p).tensorEquiv_tmul x y

end

end OAI.NumberTheory.Langlands
