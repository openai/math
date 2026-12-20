module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic

public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Perfect

/-!
# Interface to supported resolution

To isolate build dependencies (the supported log resolution theorem), we use a class
for the existence of resolution over perfect fields in positive
characteristic. The unconditional instance is given separately.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution

open _root_.AlgebraicGeometry CategoryTheory

/-- Resolution preserving a smooth open of a projective variety. -/
public class Available : Prop where
  resolve {k : Type} [Field k] [PerfectField k] (pos : 0 < ringChar k)
      {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ Sp k) [IsProjective s]
      (U : X.Opens) (hne : (U : Set X).Nonempty) (sm : Smooth (U.ι ≫ s)) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsIntegral Y ∧ IsProjective f ∧
      Smooth (f ≫ s) ∧ IsIso (f ∣_ U) ∧ IsDominant f

end OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution
