module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SheetFlag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

/-!
# Tensoring and transporting flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Complete]

section
variable [C.Tensor] [C.Rectangle] (X Y : C.Ob)

/-- Cylinder of a flag on the left. -/
def Ob.lFlag (x : X.Flag) : (X * Y).Flag :=
  (X * Y).ofCuts fun t => x.atCut t * Y.full

/-- Cylinder of a flag on the right. -/
def Ob.rFlag (y : Y.Flag) : (X * Y).Flag :=
  (X * Y).ofCuts fun t => X.full * y.atCut t

/-- External product of flags: sum their cylinders. -/
def Ob.tensorFlag (x : X.Flag) (y : Y.Flag) : (X * Y).Flag :=
  cadd (X.lFlag Y x) (X.rFlag Y y)

end

variable {D : Sheet} [D.Length] [D.Complete]

/-- Transport along a PP map (compatible with rank). -/
def Map.flag (F : C.Map D) [F.PP] (X : C.Ob) (x : X.Flag) : (F.ob X).Flag :=
  (F.ob X).ofCuts fun t => F.cut (x.atCut t)

/-- Transport through a link. -/
def Map.Link.flag {F : C.Map D} [F.PP] (l : F.Link) (x : l.src.Flag) : l.tgt.Flag :=
  l.tgt.ofCuts fun t => l.cut (x.atCut t)

end OAI.NumberTheory.BSD.RADCOM.Sheet
