module

public import OAI.NumberTheory.Langlands.Digit.Geometry
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Digit models: the laws at a single label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN

/-- The digit-model laws at a label. -/
structure OnDigit {K : LabelKit} {G : Geo K} {A : Lab K} {X : Type}
    (w : ℝ) (g : Geometry X) (f : X → State G A) : Prop where
  std : f g.std = 0
  delta (t : ℝ) {U} : g.valid U → f (g.delta t U) = warm (f U) t
  dSq {U V} : g.valid U → g.valid V →
    dist (f U) (f V) ^ 2 = w * g.dSq U V
  lon {U} : g.valid U → EN.lon (f U) = w * g.cost U
  rate : G.rate A = w * g.mass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
