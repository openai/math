module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutStep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
public import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Transport, support and flatness of cylinders, steps, and wrapped arrows
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

section
variable {S T : PP Mat} (F : S.Hom T)

protected theorem Cut.map_cyl (I J : Ivl S) (X : Cut S) :
    (I.cyl J X).map F = (I.map F).cyl (J.map F) (X.map F) := Cut.map_rect ..

@[simp] protected theorem Cut.map_step (I J : Ivl S) :
    (I.step J).map F = (I.map F).step (J.map F) := by simp [Ivl.step]

@[simp] protected theorem Cut.map_wrap (R : Cut S) (I J : Ivl S) :
    (R.wrap I J).map F = (R.map F).wrap (I.map F) (J.map F) := by simp [Cut.wrap]

end

variable {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A}

section
variable (g : Sym)

protected theorem Cut.smul_cyl (I J : Ivl S) (X : Cut S) :
    g • (I.cyl J X) = (g • I).cyl (g • J) (g • X) := Cut.smul_rect ..

@[simp] protected theorem Cut.smul_step (I J : Ivl S) :
    g • (I.step J) = (g • I).step (g • J) := by simp [Ivl.step]

@[simp] protected theorem Cut.smul_wrap (R : Cut S) (I J : Ivl S) :
    g • (R.wrap I J) = (g • R).wrap (g • I) (g • J) := by simp [Cut.wrap]

end

variable {I J : Ivl S} {X R : Cut S}

namespace Supports
variable {s : Set Wire}

theorem cylK (i : Supports s I) (j : Supports s J) (x : Supports s X) :
    Supports s (I.cyl J X) :=
  i.rectK j x j.hiK

theorem stepK (i : Supports s I) (j : Supports s J) :
    Supports s (I.step J) :=
  i.identK.seqK j.identK

theorem wrapK (r : Supports s R) (i : Supports s I) (j : Supports s J) :
    Supports s (R.wrap I J) :=
  (i.prodI j).clampK r

end Supports

namespace Apart
variable {Z : Type*} [MulAction Sym Z] {s : Z}

theorem cylK (i : Apart s I) (j : Apart s J) (x : Apart s X) :
    Apart s (I.cyl J X) :=
  i.rectK j x j.hiK

theorem stepK (i : Apart s I) (j : Apart s J) :
    Apart s (I.step J) :=
  i.identK.seqK j.identK

theorem wrapK (r : Apart s R) (i : Apart s I) (j : Apart s J) :
    Apart s (R.wrap I J) :=
  (i.prodI j).clampK r

end Apart

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace OAI.NumberTheory.Langlands.RawPP.Height
open ArithmeticIntersections.Packet
variable {S : PP Mat} {h : S.Height} {I J : Ivl S} {X R : Cut S}

theorem FlatI.cyl (i : h.FlatI I) (j : h.FlatI J) (x : h.Flat X) :
    h.Flat (I.cyl J X) :=
  i.rect j x j.2

theorem FlatI.step (i : h.FlatI I) (j : h.FlatI J) : h.Flat (I.step J) :=
  i.ident.seq j.ident

theorem Flat.wrap (r : h.Flat R) (i : h.FlatI I) (j : h.FlatI J) : h.Flat (R.wrap I J) :=
  (i.prod j).clamp r

end OAI.NumberTheory.Langlands.RawPP.Height
