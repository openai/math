module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.WhiteImpl

/-!
# White coordinates

For unary splicing the modification in its window is free (over the original
window), in explicit coordinates given by the lattice matrix.
See `Strip` API in `SpliceZero`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Splice

open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P]
variable [Finite I] {N : Net I T}
variable {F G : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}

/-- White coordinates certificate. -/
noncomputable opaque strip (η : Splice u v B) (i : I) (h : B.Unary i) :
    η.Strip i := by
  exact (η.whites h).some.toStrip

/-- White coordinates on any live slot. -/
abbrev white (η : Splice u v B) (i : I) (h : B.Unary i)
    (ps : List (Cut T)) (p : QSlot.Live F [N.c i] ps) (q : QSlot.Live G [N.c i] ps) :
    Parts (fun _ : s => QSlot F ps) (QSlot G ps) :=
  (η.strip i h).parts ps p q

end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
