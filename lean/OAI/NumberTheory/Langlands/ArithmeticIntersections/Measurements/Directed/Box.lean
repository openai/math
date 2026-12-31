module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# Boxes

Finite registers on which the horizontal flags reside. Here unnormalized.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

/-- A recipe for a finite register. -/
inductive Box
  | zero | one
  | sum (a b : Box)
  | prod (a b : Box)

namespace Box

/-- Basis indexing set. -/
@[reducible] def Ix : Box → Type :=
  Box.rec Empty Unit (fun _ _ => Sum) (fun _ _ => Prod)

instance : (x : Box) → Fintype x.Ix :=
  Box.rec (inferInstanceAs (Fintype Empty)) (inferInstanceAs (Fintype Unit))
    (fun a b _ _ => inferInstanceAs (Fintype (a.Ix ⊕ b.Ix)))
    (fun a b _ _ => inferInstanceAs (Fintype (a.Ix × b.Ix)))

@[reducible] def fold {V : Type} (z u : V) (s p : V → V → V) : Box → V :=
  Box.rec z u (fun _ _ => s) (fun _ _ => p)


variable (C : Ac.{0}) [Tensor C]

/-- The ordinary-agent bath object (before normalizing). -/
@[reducible] def obj : Box → C := fold 0 (tUnit C) bip tObj

end Box

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
