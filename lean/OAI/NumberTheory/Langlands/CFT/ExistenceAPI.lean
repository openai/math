module

public import OAI.NumberTheory.Langlands.TraceNorm
public import OAI.NumberTheory.Langlands.RingHom.Explicit

/-! Openness and cofinality of norm groups. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

/-- Norm subgroup. -/
abbrev normGroup {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    (f : K →+* L) : Subgroup (IdeleClass K) :=
  (IdeleClass.norm f).toMonoidHom.range

/-- Norm subgroups are open. -/
class GlobalNormOpen : Prop where
  isOpen {K L : Type}
      [Field K] [NumberField K]
      [Field L] [NumberField L]
      (f : K →+* L) : IsOpen (normGroup f : Set (IdeleClass K))

/-- Abstract finite reciprocity, used to derive the existence theorem. -/
def NormRec : Prop :=
  ∀ {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    (f : K →+* L), f.IsGalois → (∀ σ τ : f.Gal, σ * τ = τ * σ) →
    Nonempty ((IdeleClass K ⧸ normGroup f) ≃* f.Gal)

/-- Global existence theorem. -/
class GlobalExistence : Prop where
  cofinal {K : Type} [Field K] [NumberField K]
      (U : Subgroup (IdeleClass K)) (h : IsOpen (U : Set (IdeleClass K))) :
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : K →+* L),
        f.IsGalois ∧ normGroup f ≤ U

end OAI.NumberTheory.Langlands.CFT
