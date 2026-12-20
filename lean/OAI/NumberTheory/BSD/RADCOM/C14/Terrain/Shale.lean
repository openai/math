module
public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Climb
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Grid

/-! # Cliff from vertical packets -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain
open OAI.NumberTheory.ShaFiniteness

class Shale : Prop where
  cliff {W : Coh} [W.Zonal] {p : Param} {E : Curve} {w : ℝ}
    (P : Packets W p.d E) (h : P.Good w) :
    Cliff P.vert (orbitRel p (E.grid p.D)) (E.stageSites p) P.D.p w

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
