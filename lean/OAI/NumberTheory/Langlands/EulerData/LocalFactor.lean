module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs

/-!
# The L-factor at a place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

/-- At a finite place, `localFinite`. At an infinite place, `localInfinite`. -/
def localFactor (D : EulerData F) : Place F → MerUnits
  | .finite v => D.localFinite v
  | .infinite v => D.localInfinite v

@[simp] lemma localFactor_finite (D : EulerData F) (v : FinPlace F) :
    D.localFactor (.finite v) = D.localFinite v := rfl

@[simp] lemma localFactor_infinite (D : EulerData F) (v : InfinitePlace F) :
    D.localFactor (.infinite v) = D.localInfinite v := rfl

end OAI.NumberTheory.Langlands.EulerData
