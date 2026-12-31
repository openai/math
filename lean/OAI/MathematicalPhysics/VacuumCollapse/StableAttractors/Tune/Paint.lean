module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneMiter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorBisector
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels

/-!
# Repainting the gates on the trial host metrics

Centers change only for printing gates, where we adjust them
to give a central ray passing exactly through the moving-axis vertex.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Paint

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ep Kit

/-- Rotation to direct L in a desired direction. Here A is the initial
coframe and r is a future null covector in manifold coordinates;
we use its direction u in coframe coordinates. -/
def aim (A : Mat 4) (L : Label) (r : X 4) : Mat 4 :=
  let q := A.inv.tp.mv r
  let u := Label.bearing q
  (Mat.prepend 1 0 (Mat.bisector L.dir u)).tp.mm A

/-- Trial geometry: a host metric and alignment chart. -/
structure Film where
  g : X 4 → Mat 4
  phi : X 4 → X 4

variable [Epoch] [Cur]

def Sending (a : Addr) (d : Port × Bool) : Prop :=
  d.1.gate = a ∧ board.Prints d.1 d.2

/-- Terminal spatial covector of a nominal printing shot. -/
def request (p : Port) (b : Bool) : X 3 :=
  (Ray.flow stationI 0 gateTime (printTime b)
    ((seat p.gate).center (optic.label p))).2

abbrev host (k : Knob) := ER.tensor (gHostNiceOn k)

def trial (k : Knob) : Film := ⟨host k, chartOn k⟩

namespace Film

variable (f : Film)

def vertex (b : Bool) : X 4 := f.phi (X.cons (printTime b) Cyl.focus)

/-- Backward shot from vertex. For a print port, determines both displaced
center and aiming direction in `printing`. -/
def shoot (p : Port) (b : Bool) : Ray.Phase 3 :=
  Ray.flow f.g 0 (printTime b) gateTime (X.tail (vertex f b), request p b)

/-- Keep the nominal coframe relative to the canonical one. -/
def frame (a : Addr) (x : X 4) : Mat 4 :=
  let s := seat a
  (s.A.mm (stationI s.x).coframe.inv).mm (f.g x).coframe

def printing (p : Port) (b : Bool) : Seat :=
  let z := shoot f p b
  let x := Ray.event gateTime z
  ⟨x, aim (frame f p.gate x) (optic.label p) (Ray.cov (f.g x) 0 z.2)⟩

open Classical in
/-- Repaint according to whether this is a printing gate or not. -/
def repaint (a : Addr) : Seat :=
  if h : ∃ d, Sending a d then printing f h.choose.1 h.choose.2
  else ⟨(seat a).x, frame f a (seat a).x⟩

end Film

/-- Chart built on repainted data, for each trial geometry. -/
def gateOn (f : Film) (a : Addr) : Sill :=
  Sill.make f.g (f.repaint a).x (f.repaint a).A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Paint
