module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasConstruct
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Timelike launches

Observers are specified by their launch point and unit future tangent.
The measure class in the theorems is ordinary six-volume in local coordinates
on launches. Equivalently test for measure zero *in tangent-bundle coordinates*
using 6-dimensional Hausdorff measure. Indeed over a spacelike hypersurface this is
a six-dimensional regular submanifold (one point constraint and one regular norm
constraint); in a straightening chart the test is ordinary six-volume. It makes no
difference which norm one uses in these finite-dimensional charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set MeasureTheory

def ST.launch (S : ST) (base : Set S) : Set S.TanPt :=
  {p | p.base ∈ S.pts ∧ p.base ∈ base ∧ S.Timelike p.base p.vec ∧
    (S.g p.base).bil p.vec p.vec = -1}

def Atlas.Null {n : ℕ} (M : Atlas n) (d : ℝ) (U : Set M) : Prop :=
  ∀ c ∈ M.charts, Measure.hausdorffMeasure d (c.coord '' (c.dom ∩ U)) = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
