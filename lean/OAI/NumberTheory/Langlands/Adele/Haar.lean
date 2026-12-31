module

public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
public import OAI.NumberTheory.Langlands.RPMeasure
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier

/-!
# Additive adelic Haar (definition)

Restricted product of self-dual measures for the standard character.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Adele

open Langlands

variable (K : Type) [Field K] [NumberField K]

/-- Self-dual Haar measure on the adeles. -/
def haar : Measure (Adele K) :=
  (RestrictedProduct.measure _ (fun v : Place K => (stdCharacter v.Comp).haar)).ensureAddHaar

instance : (haar K).IsAddHaarMeasure := by unfold haar; infer_instance

end OAI.NumberTheory.Langlands.Adele
