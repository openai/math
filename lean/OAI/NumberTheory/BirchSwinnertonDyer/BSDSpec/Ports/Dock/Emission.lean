module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Dock

/-!
# Square-root growth coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSDSpec.Ports

namespace Dock

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} (D : Dock B)

/-- Lane: bounded product. -/
abbrev lane (X : D.Obj) : B.C :=
  B.basket (D.slot X)

/-- Log radius at depth `d`, speed `s`: `s √d` at nonnegative depth. -/
def stretch (s d : ℝ) : ℝ :=
  s * Real.sqrt d - s⁻¹ * Real.sqrt (-d)

/-- Coordinate, scaled for given speed. -/
def ontoSlot (X : D.Obj) (s : ℝ) (x : D.ι X) : D.lane X ⟶ D.slot X x :=
  (Real.exp (stretch s (D.depth X x)) : ℂ) • B.proj (D.slot X) x

variable {X Y : D.Obj}

/-- Operator on lanes realizes the matrix's degree-`n` coefficient
from speed `s` to speed `t`. By summing in the codomain of
postcomposition with each coordinate projection. In particular
no extension choice from a direct sum of coordinates. -/
def Emits (f : X ⟶ Y) (s t : ℝ) (n : ℕ) (g : D.lane X ⟶ D.lane Y) : Prop :=
  ∀ y, HasSum (fun x => D.ontoSlot X s x ≫ D.entry f y x n) (g ≫ D.ontoSlot Y t y)

/-- Realizing operator, if it exists (arbitrary value otherwise). -/
def emit (f : X ⟶ Y) (s t : ℝ) (n : ℕ) : D.lane X ⟶ D.lane Y :=
  Classical.epsilon (D.Emits f s t n)

end Dock

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
