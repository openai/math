module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net

/-!
# Twist wefts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open P2 SharedCat Log

variable {α I : Type} {b : Budget α} {N : Net b}

abbrev Link.turn (e : N.Link) (x : OTb e.src.full I) : OTb e.tgt.full I :=
  x.reindex e.ss e.lift.lin

abbrev Pt.pin (i : N.Pt) (x : OTb b.bump I) : OTb i.full I :=
  x.reindex i.rr i.lift.lin

/-- A monotone twist. -/
@[ext]
structure Weft (N : Net b) (I : Type) where
  val (i : N.Pt) : OTb i.full I
  le (e : N.Link) : e.turn (val e.src) ≤ val e.tgt

namespace Weft

instance : CoeFun (N.Weft I) (fun _ => ∀ i : N.Pt, OTb i.full I) := ⟨val⟩

def fixed (x : OTb b.bump I) : N.Weft I :=
  ⟨fun i => i.pin x, fun _ => le_rfl⟩

def add (x y : N.Weft I) : N.Weft I :=
  ⟨fun i => x i + y i, fun e =>
    (map_add (Twist.reindexHom e.ss e.lift.lin) _ _).le.trans
      (add_le_add (x.le e) (y.le e))⟩


def up (x : N.Weft I) (y : OTb b.bump I) : N.Weft I :=
  x.add (fixed y)

def down (x : N.Weft I) (y : OTb b.bump I) : N.Weft I :=
  ⟨fun i => x i - i.pin y, fun e =>
    (map_sub (Twist.reindexHom e.ss e.lift.lin) _ _).le.trans
      (sub_le_sub (x.le e) le_rfl)⟩

@[simp]
theorem up_val (x : N.Weft I) (y) (i) : x.up y i = x i + i.pin y := rfl

@[simp]
theorem down_val (x : N.Weft I) (y) (i) : x.down y i = x i - i.pin y := rfl

end Weft

/-- Static cuts. -/
abbrev Ps (_N : Net b) (I : Type) := List (Cut (OTb b.bump I))

def Pt.see (i : N.Pt) (ps : N.Ps I) : Panel i.full I :=
  (Panel.ofList ps).pull i.rr i.lift

def Pt.pinCut (i : N.Pt) : Cut (OTb b.bump I) →+o Cut (OTb i.full I) :=
  (Twist.reindexMap i.rr i.lift.lin).cut

theorem Pt.see_nil (i : N.Pt) : i.see (I:=I) [] = Panel.nil := rfl

theorem Pt.see_cons (i : N.Pt) (p) (ps : N.Ps I) :
    i.see (p::ps) = (i.see ps).cons (i.pinCut p) := rfl

theorem Pt.cuts_see (i : N.Pt) (ps : N.Ps I) :
    (i.see ps).cuts = ps.map i.pinCut := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
