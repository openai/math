module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FlowBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fares

/-!
# Central duality: circle
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
open Common _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix

variable {p : Nat.Primes} {S : Finset Nat.Primes}

lemma central_three (hp : p ∈ S) (hx : Y.obj.Small S p) :
    Finite ((Y.obj.repS hx).Hc (Ref.canon ℚ) 3) ∧
    alog p ((Y.obj.repS hx).Hc (Ref.canon ℚ) 3) = padicValNat p 2 := by
  let M := Y.obj.repS hx
  have ne := pow_ne_zero (padicValNat p 2) p.prop.ne_zero
  have h : Nat.card (M.Hc (Ref.canon ℚ) 3) = p.val ^ padicValNat p 2 := by
    apply CRep.fareInv_finite hp M _ (Iso.refl _) _ ne
    let e : (Unit → ℤ_[p]) ≃ₗ[ℤ_[p]] ℤ_[p] := LinearEquiv.funUnique _ _ _
    refine CRep.fareInv_sign _ e χ ?_ χ_cases ⟨qbarConj,χ_conj⟩
    intro σ x
    show Y.obj.act p σ *ᵥ x = _
    rw [Y_act,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact ⟨Nat.finite_of_card_ne_zero (h ▸ ne), by rw [alog,h,padicValNat.prime_pow]⟩
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
