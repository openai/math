module
public import OAI.Geometry.PlaneColoring.Book.Core
public import OAI.Geometry.PlaneColoring.Fan.Bits

/-! Small Fan meshes for a pair of angles. -/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Pipes.ArrayPlan
open Fan FiniteModel Book

def lot (wave : Bool) (d : GapI) : Lot :=
  if wave then
    if d.getLsbD 0 then 2147485036 else 2147484010
  else
    if d.getLsbD 0 then 106 else 105

def axis (wave : Bool) (d : GapI) : D :=
  d.extractLsb' 1 3 ++
    if wave then 0#1 ++ d.extractLsb' 0 1 ++ 0#1
    else (d.extractLsb' 0 1).setWidth 3

end OAI.Geometry.PlaneColoring.Pipes.ArrayPlan
