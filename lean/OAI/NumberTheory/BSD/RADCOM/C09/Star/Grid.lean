module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle]

/-- Grid: a finite intersection of crosses. Each cross is the join of two cylinders,
one on each factor. (Whole object is already a cross.) -/
inductive Grid (X Y : C.Ob) : C.Cut → Prop
| cross {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    Grid X Y (U * Y.full ⊔ X.full * V)
| inf {A B : C.Cut} (ha : Grid X Y A) (hb : Grid X Y B) : Grid X Y (A ⊓ B)

/-- Approximable from above arbitrarily well by grids. -/
structure Grille [C.Length] (X Y : C.Ob) (U : C.Cut) : Prop where
  le : U ≤ X.full * Y.full
  approx (ε : ℝ) (h : 0 < ε) : ∃ V, Grid X Y V ∧ U ≤ V ∧ len V < len U + ε

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
