module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Baire.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Geometric data topology — statement

ADf3; with fixed initial parametrization, as for `IData.Open`.
We package the geometric topology on admissible data, namely uniform convergence
of *all* derivatives of z² times both physical fundamental forms, in the fixed
ball coordinates. They always extend smoothly, so equivalently take the suprema
over the open ball. We use the prescribed marking
of the rim but do not prescribe the boundary tilt.

`GeoTopologyAPI`: this topology agrees with `IData.Open`
(not just near empty AdS), and is Baire.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Geo
open scoped Extensions.Matrix

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped UniformConvergence
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- The space of compatible data, as in `IData.Admissible`. -/
@[ext] structure Datum where
  data : IData
  admissible : data.Admissible

def datum {a : Rep} (ha : a.Compatible) : Datum := ⟨a.data, a, ha, rfl⟩

/-- The compactified fundamental forms, only used on the open ball. -/
def forms (d : Datum) (x : V 3) : Mat 3 3 × Mat 3 3 :=
  (defZ (tx 0 x)) ^ 2 • (d.data.h x, d.data.k x)

def spatialJets (d : Datum) (j : ℕ) :
    interior disk →ᵤ (V 3 [×j]→L[ℝ] (Mat 3 3 × Mat 3 3)) :=
  UniformFun.ofFun fun x => iteratedFDeriv ℝ j (forms d) x.val

/-- Geometric data topology: uniform convergence in each derivative. -/
instance : UniformSpace Datum := .comap spatialJets inferInstance

/-- Actual solution germ as for `Rep.Germ`, but not requiring timelike threading. -/
structure MarkedGerm (a : Rep) : Prop where
  spacelike : ∀ x ∈ disk, (a.wall.h.first (flat 3) (tx 0) x).PosDef
  solution : ∃ U, sheet ⊆ U ∧ a.wall.Good ∞ U

/-- Jet criterion as for `IData.Open`, but through every such germ. -/
structure MarkedOpen (O : Set IData) : Prop where
  admissible : ∀ d ∈ O, d.Admissible
  jet : ∀ a : Rep, MarkedGerm a → a.data ∈ O → ∃ j : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ b : Rep, MarkedGerm b → Rep.size (b - a) j < ε → b.data ∈ O

class TopologyTheory : Prop where
  /-- Smooth through the edge. -/
  smooth (d : Datum) :
    ∃ U, IsOpen U ∧ disk ⊆ U ∧ ∃ f, ContDiffOn ℝ ∞ f U ∧ EqOn (forms d) f (interior disk)
  /-- The two descriptions give exactly the same open sets. -/
  open_iff (U : Set IData) :
    IData.Open U ↔ (∀ d ∈ U, d.Admissible) ∧ IsOpen (Datum.data ⁻¹' U)
  /-- Projection continuity even along compatible formal representatives. -/
  tendsto {a : ℕ → Rep} {b : Rep} (ha : ∀ n, (a n).Compatible) (hb : b.Compatible)
    (h : ∀ k, Tendsto (fun n => Rep.size (a n - b) k) atTop (𝓝 0)) :
    Tendsto (fun n => datum (ha n)) atTop (𝓝 (datum hb))
  /-- Even without threading there is a projection onto the same space, and ... -/
  of_marked {a : Rep} : MarkedGerm a → a.data.Admissible
  /-- ... the threading restriction doesn't affect openness. -/
  marked (O : Set IData) : IData.Open O ↔ MarkedOpen O

end Geo

class GeoTopologyAPI : Prop where
  topology : Geo.TopologyTheory
  baire : BaireSpace Geo.Datum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
