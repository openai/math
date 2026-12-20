module

public import OAI.NumberTheory.BSD.C15.Mixed.Core
public import OAI.NumberTheory.BSD.C14.Box.PointDefs

/-!
# External rectangles in a mixed family

Total definitions; use with compatible joins. Generic version and version in any
point-specialization. These are **dual** boxes: intersections of opposite cylinders.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Mixed.Bank

variable {X : Case} {S : ArithSys} (F : Bank X S) (P : S.A.Point)

variable (s t r : Shape)

/-- External rectangle (in dual orientation); use for `s.Join t r`, e.g. valid,
apart and `r = s+t`. -/
def rect (U : (F.obj s).DCut) (V : (F.obj t).DCut) : (F.obj r).DCut :=
  (F.split s t r).fiber.dmap (U ⊗ᵈ V)

/-- External rectangle at a Point. -/
def prect (U : (P.obj (F.obj s)).DCut) (V : (P.obj (F.obj t)).DCut) :
    (P.obj (F.obj r)).DCut :=
  (P.map (F.split s t r)).dmap (P.dbox _ _ U V)

theorem prect_gen (U : (F.obj s).DCut) (V : (F.obj t).DCut) :
    F.prect S.A.genPoint s t r U V = F.rect s t r U V := rfl

end OAI.NumberTheory.BSD.Mixed.Bank
