module

public import OAI.NumberTheory.Langlands.DSt

/-! Frobenius on D-crystalline. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]
  {E : Type} [Field E] [Algebra ℚ_[p] E]
  {G : Type} [Group G] (X : FRep E G) (i : G →* Gp p)

/-- Reinterpreting the fixed periods within all crystalline periods. -/
def DCrisFixedEquiv : X.DCrisFixed i ≃ₗ[E] LinearMap.ker (X.DCrisPhi i - LinearMap.id) where
  toFun x := ⟨⟨x, x.property.1⟩, by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact Subtype.ext ((X.mem_DCrisFixed i).mp x.property).2⟩
  invFun x := ⟨x.val.val, by
    refine (X.mem_DCrisFixed i).mpr ⟨x.val.property, ?_⟩
    have h := x.property
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
    exact congrArg Subtype.val h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.NumberTheory.Langlands.FRep
