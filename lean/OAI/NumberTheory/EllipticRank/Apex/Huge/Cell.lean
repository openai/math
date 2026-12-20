module
public import OAI.NumberTheory.EllipticRank.Apex.Huge.Jump
public import OAI.NumberTheory.EllipticRank.Housing.Cell

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

def targetCell {x : Cell e.d} (hx : GoodCell e.toEnv x) :
    Target e (cellSector e.toEnv x) where
  c := x.center
  w := x.width e.toEnv 0
  eq := hx.sector e.valid
  far := hx.center_far e.valid
  bounded := hx.center_bdd e.valid
  range := hx.width_range e.valid

end Huge
end OAI.NumberTheory.EllipticRank.Apex
