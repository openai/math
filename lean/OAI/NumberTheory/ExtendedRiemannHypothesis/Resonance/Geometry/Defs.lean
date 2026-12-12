module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Bins
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell

/-!
# Holding geometry of a pulse

Common geometry for the pulse circuit syntax, construction, propagation,
and tangent calculation. See "The circuit" in t:unary.

Some cells are also needed as explicit configurations of sites:
`K0sites` for comparison in the mirror bound, `Kin` for input labels, and
`S` for the controller.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Params

open scoped Classical

variable {q : ℕ} (p : Params q)

/-- Sites of K₀. -/
def K0sites : Finset Plane := {0, !₂[-p.W, 0], !₂[p.W, p.W]}

/-- Extra input site (also in Kcom). -/
def lowerSite : Plane := !₂[-p.W * p.T, -p.W]

/-- Input sites. -/
def Kinsites : Finset Plane := insert p.lowerSite p.K0sites

/-- Input holding cell. -/
def Kin : Cell := Cell.hull p.Kinsites

/-- Common sites. -/
def common : Finset Plane := {0, !₂[-p.W, 0], p.lowerSite}

/-- Common holding cell, available for every pulse node. -/
def Kcom : Cell := Cell.hull p.common

/-- Tip for the up packet in a gap split. -/
def upTip : Plane := !₂[3 * p.B ^ 10, -(p.B ^ 210)]

/-- Tip for the down packet in a gap split. -/
def downTip : Plane := !₂[3 * p.B ^ 10, p.B ^ 210]

/-- Holding cell for the up packet. -/
def Kup : Cell := p.Kcom ⊔ Cell.seg p.upTip

/-- Holding cell for the down packet. -/
def Kdown : Cell := p.Kcom ⊔ Cell.seg p.downTip

/-- Half-length of the controller baseline. -/
def extent : ℝ := p.B ^ 6000

/-- The controller sites include four corners. For convenience, retain
some additional sites as well (all in the closed lower half-plane). -/
def Ssites : Finset Plane :=
  p.common ∪ {p.upTip, (1000 : ℝ) • axis, (-1000 : ℝ) • axis,
              !₂[-p.extent, 0], !₂[p.extent, 0],
              !₂[-p.extent, -p.extent], !₂[p.extent, -p.extent]}

/-- Controller holding cell. -/
def S : Cell := Cell.hull p.Ssites

/-! ### Elementary inclusions -/

theorem zero_mem_Kinsites : 0 ∈ p.Kinsites := by simp [Kinsites, K0sites]

theorem zero_mem_Ssites : 0 ∈ p.Ssites := by simp [Ssites, common]

theorem Kcom_le_Kin : p.Kcom ≤ p.Kin := by
  suffices h : p.common ⊆ p.Kinsites from
    Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)
  simp [Finset.subset_iff, common, Kinsites, K0sites]

theorem Kcom_le_Kup : p.Kcom ≤ p.Kup := le_sup_left

theorem Kcom_le_Kdown : p.Kcom ≤ p.Kdown := le_sup_left

theorem Kcom_le_S : p.Kcom ≤ p.S :=
  Cell.hull_le.mpr fun _ hx => Cell.mem_hull (Finset.mem_union_left _ hx)

theorem Kup_le_S : p.Kup ≤ p.S := by
  refine sup_le p.Kcom_le_S (Cell.seg_le.mpr ?_)
  exact Cell.mem_hull (by simp [Ssites])

theorem smul_axis_mem_S : (1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])

theorem neg_smul_axis_mem_S : (-1000 : ℝ) • axis ∈ p.S :=
  Cell.mem_hull (by simp [Ssites])

variable {p}

/-- A wall for a bin gives large support everywhere outside the open sector. -/
def Bin.Wall (i : p.Bin) (U : Cell) : Prop :=
  ∀ P ∉ i.sector, p.W * ‖P‖ ≤ U.support P

end Params

/-- Choice of walls for the pulse fan. -/
structure Walls {q : ℕ} (p : Params q) where
  poly : p.Bin → Cell
  wall (i : p.Bin) : i.Wall (poly i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
