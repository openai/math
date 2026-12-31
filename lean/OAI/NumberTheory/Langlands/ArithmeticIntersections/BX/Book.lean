module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Collection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marks

/-! # Both systems jointly with the literal marking

For simultaneous realization we use `Book` (including a proto payload,
for retention across the preparatory work in paper one), and
`Edition` (post-selection), both systems equipped with
all ordinary growth measurements on the same study domains. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Reel Arith

/-- Spelling out the literal marking (`Archive.marking`, which
can be used instead, when in scope). -/
abbrev literal [LMS.RevalueAPI.{0}] {B : Base} (a : Archive B) : Marking B :=
  fun p e S U => (a p).gens S U e.system (fun _ => e.pt)

structure Book (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) (C : GField → ℝ) (u : Basis)
    extends Collection B T C u where
  archive : Archive B

structure Edition (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) (C : GField → ℝ) (u : Basis) where
  ordinary (o : Frame u) : Ordinary B T C o.val
  physical : Physical B T
  archive : Archive B

variable {B : Base} {T : PlaceTower} {C : GField → ℝ} {u : Basis}
    [HaveSun] [Full B.R]

structure Book.Valid (P : Book B T C u) : Prop
    extends P.toCollection.Valid (literal P.archive) where
  archive : P.archive.Valid

structure Edition.Valid (D : Edition B T C u) : Prop where
  ordinary (o) : (D.ordinary o).Correct
  physical : D.physical.Valid
  archive : D.archive.Valid
  joint : Marking.Joint
    (literal D.archive ⊔ D.physical.marking ⊔ (⨆ o, (D.ordinary o).marking))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
