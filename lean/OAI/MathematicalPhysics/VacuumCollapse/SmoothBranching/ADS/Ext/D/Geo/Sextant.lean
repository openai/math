module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoWarrant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Verdict

/-!
# Ordinary annular pens: angular illumination

Contract to check the optical tests for activation passes, for the ordinary
pens from the annulus rows (ADS dann and breact):

* Hard-band focus for a pose.
* Clear hard-band cutoff at shell points with good axial momentum.

For focus we need the actual velocity, not just transversality to a spatial
cone: the send direction itself must be clear. The geometry here is that
on the light aperture the velocities are, to leading order, proportional
to a common null vector. Then at a lit pose the conjugate covector pairs
nontrivially with this vector; likewise at a shell probe with good axial
momentum. In both cases we get exclusion by speed with room for a germ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc DSL Silo Wing

section
variable [Request] [Design] [Forecast] [Widget] [Zoom]

/-- Criterion for the angular illumination checks. -/
structure Sighted (v : Vintage) (crop : Bool) (a : Year.Cell) (w : Act.Actor)
    (nom : K → K4 → M4) : Prop where
  stave (i) : w.stave i = v.stave crop a
  glass (i) : w.glass i =
    Pen.Glass.make (v.slip.leaflet.tau a) (nom i) (w.stave i) (fun _ => bandK v.slip)
  tiled : w.gear.tiled = false
  fee : 1000 * v.slip.annulusFee ≤ w.gear.b
  healthy (i x) : Healthy (nom i x)
  agrees (i e x) : Stave.Bright (w.pad i e x) → nom i x = v.ann.gCart x

end

class AngleTheory : Prop where
  focused : ∀ [Request] [Design] [Forecast] [Widget] [Zoom] {v crop a w nom},
    Sighted v crop a w nom → Wiring v → a ∈ v.cells → w.Focused nom
  clear : ∀ [Request] [Design] [Forecast] [Widget] [Zoom] {v crop a w nom},
    Sighted v crop a w nom → Wiring v → a ∈ v.cells → ∀ i {z : Plate.Pt K},
    z.2 ⬝ᵥ z.2 = 1 → (z.1 ∈ v.ann.tube → Low 0 (Hall.pPhi z.1 z.2)) →
    w.ClearAt i (Plate.shell (fun y => OpticK.root (nom i y.1) y.2) z)

namespace Sighted
export AngleTheory (focused clear)
end Sighted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
