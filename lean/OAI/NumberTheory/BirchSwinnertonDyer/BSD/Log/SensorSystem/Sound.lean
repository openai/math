module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Support

/-!
# Complete-test hypotheses for rectangle extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log.SensorSystem
open SharedCat

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)]
  [∀ d, Abelian (C d)] [∀ d, Length (C d)]
variable {R A : Type*} [Ring R]

structure Sound (F : SensorSystem R C) (L : Plot R) (M : Support A R) (r : Rank R) : Prop where
  len_eq (d) (X) : F.len d X = ENNReal.ofReal (len X)
  unit (d) : len ((F.eval d).obj (standard R 1)) = 1
  measures : F.Measures r
  complete : Complete L r
  closed {s : Set A} : s.Finite → r.Closed (M s)

end BSD.Log.SensorSystem

end OAI.NumberTheory.BirchSwinnertonDyer
