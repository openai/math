module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat

/-!
# Basepoint-free families at Seats
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

/-- Finite family generating the unit ideal. -/
def Unimod {I R : Type} [Fintype I] [CommRing R] (f : I → R) : Prop :=
  ∃ a : I → R, ∑ i, a i * f i = 1

open NumberTheory.Langlands.ED Torsion

variable [Division] [TorsionData] {d : Type} [Fintype d]

/-- A homogeneous family whose evaluation at every framed point
generates the unit ideal. -/
structure Seed (W : Width d) where
  J : Type
  [fin : Fintype J]
  f : J → Param d → K0
  mem : ∀ j, f j ∈ gamma W
  unimod : ∀ {R : Type} [CommRing R] [Algebra K0 R] (x : Seat d R),
    Unimod (fun j => x.read W (f j))

attribute [instance] Seed.fin

end OAI.ArithmeticGeometry.Langlands.Script.Generic
