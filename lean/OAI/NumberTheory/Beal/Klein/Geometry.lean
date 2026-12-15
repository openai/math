module
public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.GeometryLift
import OAI.NumberTheory.Beal.Klein.GeometrySaturation
import OAI.NumberTheory.Beal.Klein.RealGeometry

/-!
## Lattice and geometry for the Klein argument

Part of the finite exclusion of (3,4,7).

* `RealGeometry` finds short vectors using only oriented basis changes.
* `Geometry/Chart`, `Geometry/Lift` implement the IVT construction.
* `Geometry/{Fibre,Val,LocalBound}` control physical coordinates at valuations of ℝ.
  We use an explicit Bézout identity in the chart, uniformly at all primes including 7
  by rescaling by a cube root of 7.
* `Geometry/ValInteger`, `Geometry/Canonical` give the canonical lattice lemma.
  Gamma is the 1/108-scaled lattice intersected with local physical lattices at 2 and 3
  (`Geo.gamma_iff`).
* `Geometry/Saturation` gives consequences of the mod-p saturation test.
-/

namespace OAI.NumberTheory.Beal.Klein

public theorem geometryTheory [PhysicalTheory] : GeometryTheory where
  lift := Geo.lift
  short L h := by
    obtain ⟨U, hU, h1, h2⟩ := hermite L (by rw [Mat.det_of_vol h, delta_sq])
    exact ⟨U, hU, h1, fun hx => h2 (hx.trans (PhysicalTheory.upper _).1)⟩
  good := Geo.good
  obstruction := Geo.obstruction
  coords := Geo.coords

end OAI.NumberTheory.Beal.Klein
