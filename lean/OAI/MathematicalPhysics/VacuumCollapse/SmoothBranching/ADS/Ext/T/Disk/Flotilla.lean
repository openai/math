module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Kino
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.BowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.PassCover

/-!
# Disk flotillas

One pencil per cell (with two wings; only one used in splitting).
We give a geometric entrance criterion for the disk divergence solver.
The solver works in *unbreezed* coordinates for all uses.

See also ADS `tprivate`, pen launches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Rotate Bow Glide

abbrev BreezeArg [Zoom] := Fin 3 → K

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Net]
section
variable [Zoom]

/-- Portfolio geometry parameters (no claim concerning the apertures). -/
structure Flotilla where
  belt : Belt
  odd : Bool
  w : ℝ
  ε : K
  g : BreezeArg → Metric K
  cfg : Year.Cell → Bool → Setup K
  load : Year.Cell → Bool → BreezeArg → Load K

namespace Flotilla
variable (f : Flotilla)

def seat (a : Year.Cell) : Seat := ⟨f.belt, a⟩

abbrev path (a e v) := (f.cfg a e).path (f.load a e v)
abbrev shot (a e v) := (f.cfg a e).shot (f.load a e v)

structure Rigged (a : Year.Cell) (e : Bool) : Prop where
  len : (f.cfg a e).len = f.belt.len
  mount : (f.cfg a e).mount = (f.seat a).mount f.odd
  map {U} : Bow.mer U ≤ 5 → (f.cfg a e).port U = (f.seat a).map U
  field (v) : (f.load a e v).g = f.g v
  warm : WarmInput f.w f.ε (f.cfg a e) (f.load a e)
  port : ∃ D, Bow.Port f.w D (f.cfg a e)

structure Sails : Prop where
  nonneg : 0 ≤ f.w
  small : f.ε ≤ K.real Bow.cutoffValue
  tiny : f.ε ≤ 1e-10

  belt : ∃ w' ≤ f.w, f.belt.Regular w'
  ships : ∀ a ∈ Net.cells, ∀ e, f.Rigged a e

def Pool (x : K4) : Prop :=
  ∃ t z p, length2 p ≤ 1.04 ∧ f.belt.send t z p = x

/-- Pencil core in normalized labels. -/
def Mark (a : Year.Cell) (e : Bool) (q : Space K) : Prop :=
  (f.cfg a e).mount.Band 0.4 2.1 0.64 (q 2) ∧ |q 3| ≤ 1.18

/-- Incidence. -/
def Hits (a : Year.Cell) (e : Bool) (v : BreezeArg) (x : K4) : Prop :=
  ∃ q, f.Mark a e q ∧ (f.shot a e v).chart.pos ((f.cfg a e).out q) = x

open Pass.Cover

/-- Criterion for coverage. Require a scalar truncation profile
supported in the disk pool, raised at demand points, flat off waste.
Every supporting point struck in core must be through. -/
structure License {I : Type} (p : Problem I)
    (χ : K4 → K) (bid : Net.Pen → I) : Prop extends f.Sails where
  fee : 1e200 * f.w ≤ p.b
  nom (v x) : f.g v x = p.nom (v 2, x)
  periodic : p.PerM p.nom
  range (x) : χ x ∈ Set.Icc 0 1
  uniform : UniformZ p.b χ
  invariant : p.Per (fun z => χ z.2)
  pool {x} : χ x ≠ 0 → f.Pool x
  plateau : ∀ z ∈ p.demand, χ z.2 = 1
  level {z} : z ∉ p.waste → χ z.2 = 0 ∨ χ z.2 = 1
  thru {i v x} : χ x ≠ 0 → f.Hits (Net.cell i) false v x → (v 2,x) ∈ p.thru (bid i)

end Flotilla
end

class Commission : Prop where
  coverage [Zoom] {f : Flotilla} {I : Type} [Fintype I] {p : Pass.Cover.Problem I} {χ bid} :
    f.License p χ bid → p.Coverage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
