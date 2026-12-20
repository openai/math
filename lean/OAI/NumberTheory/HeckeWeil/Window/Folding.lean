module

public import OAI.NumberTheory.HeckeWeil.Window.Direction
public import OAI.NumberTheory.HeckeWeil.Window.Profile

/-!
# Folded apertures

A family of polygon directions tending to the vertical segment. They have
many very slight bends; observers use a folded angular coordinate which is
affine on the resulting cells. In the limit the folded coordinate is uniform.
This gives the packet and rear geometry on a single compact cell, without
taking a small loss from outside the cell.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor Set Filter

/-- Angular density at vertical-segment weight. -/
def density (x : ℝ) : ℝ := 2 / (Real.pi * (1 + x ^ 2) ^ 2)

/-- Ray in physical angular coordinate x; vertical frequency r. -/
def ray (r x : ℝ) : Plane := !₂[r * x, r]

/-- A single cell with affine coordinates. `coord` maps folded angle to physical angle. -/
structure Cell where
  /-- Starting physical angle. -/
  a : ℝ
  /-- Slope (signed width). -/
  b : ℝ
  slope : b ≠ 0

namespace Cell

variable (c : Cell)

/-- Convert folded to physical angle. -/
def coord (y : ℝ) := c.a + c.b * y

/-- Physical angular interval, interior -/
def interval : Set ℝ := c.coord '' Ioo 0 1

/-- Lift a folded momentum at this angle to the physical plane. -/
def lift (r y : ℝ) := ray r (c.coord y)

/-- Vertical-segment angular density seen through the cell. -/
def jac (y : ℝ) := |c.b| * density (c.coord y)

/-- Folded transverse coordinate linear form on this cell -/
def tangent : Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z 0 - c.a * z 1) / c.b
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring
  }

end Cell

/-- A folded aperture and selected cells. Y is the transverse
coordinate in folded momentum space. Affine cell supports include
a witness linear form d supporting D on their cone. -/
structure Fold where
  /-- Aperture direction. -/
  D : Orb
  direction : Direction D
  /-- Folded transverse coordinate. -/
  Y : Orb
  regular : HP Y
  nonneg : 0 ≤ Y
  upper : Y ≤ seg
  /-- Distortion constant in the defect estimate. -/
  K : ℝ
  K_nonneg : 0 ≤ K
  /-- D pays for nonadditivity in folded momentum. -/
  defect (x y : Plane) : |Y (x + y) - Y x - Y y| ≤ K * (D x + D y - D (x + y))
  /-- Count of selected cells. -/
  n : ℕ
  /-- Selected cells. -/
  chart : Fin n → Cell
  disjoint : Pairwise fun i j => Disjoint (chart i).interval (chart j).interval
  /-- Supporting site of `D` on each cell. -/
  d : Fin n → (Plane →L[ℝ] ℝ)
  different : Function.Injective d
  le (i z) : d i z ≤ D z
  hits (i) {r y : ℝ} (hr : 0 ≤ r) (hy : y ∈ cell) :
    D ((chart i).lift r y) = d i ((chart i).lift r y)
  lifts (i) {r y : ℝ} (hr : 0 ≤ r) (hy : y ∈ cell) :
    Y ((chart i).lift r y) = r * y
  /-- Lower bounds on individual cell densities in folded coordinates. -/
  mass : Fin n → ℝ
  mass_nonneg (i) : 0 ≤ mass i
  mass_le (i) (y) (hy : y ∈ cell) : mass i ≤ (chart i).jac y

namespace Fold

variable (F : Fold)

/-- The folded momentum. -/
def map (z : Plane) : ℝ × ℝ := (seg z, F.Y z)

/-- The folded angle of a positive ray. -/
def angle (x : ℝ) := F.Y (ray 1 x)

/-- Total booked mass on the selected cells. -/
def total := ∑ i, F.mass i

/-- Unfold a temperature to a physical energy, homogeneous when
the temperature is angular only. -/
def unfoldFee (f : Heat) : Orb := energy f ∘ F.map

/-- Unfold an angular-only temperature. -/
def unfoldTap (g : ℝ → ℝ) : Orb := F.unfoldFee fun x => g x.2

end Fold

/-- PL extension of a function on the folded momentum cone. -/
def ConePL (e : ℝ × ℝ → ℝ) : Prop :=
  ∃ f : Orb, Prism.IsPL f ∧ ∀ z ∈ cone cell, e z = f !₂[z.2, z.1]

/-- Along this sequence the lower densities in selected cells add to 1 and D tends
to the vertical segment. -/
structure Filling (F : ℕ → Fold) : Prop where
  total : Tendsto (fun n => (F n).total) atTop (nhds 1)
  gap : Tendsto (fun n => weight ((F n).D - seg)) atTop (nhds 0)
  weight : Tendsto (fun n => Phys.weight (F n).D) atTop (nhds (1 / 2))

/-- Existence of filling apertures. -/
class FoldAPI : Prop where
  exists_filling : ∃ F, Filling F

end OAI.NumberTheory.HeckeWeil.Win.Phys
