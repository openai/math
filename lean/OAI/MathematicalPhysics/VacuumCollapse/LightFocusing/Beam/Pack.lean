module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# The packed atlas

Our presentation of a closed oriented smooth three-manifold.
Use finitely many volume coordinates. Their images are cubes in disjoint
"mailboxes" in the fundamental cube of a single common Fourier torus.

`Disk Y` indexes these charts. `Pack.patch i` is itself one of the SB
preferred charts; `Pack.win i` is a member of a smooth quadratic
partition of unity on the manifold. `Pack.cut Y` stores the windows
in packed coordinates (not periodized).

Part of the theorem: an ordinary oriented atlas can be changed to
such an atlas, preserving the oriented smooth structure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open Set
open scoped ContDiff Matrix

namespace Atlas

/-- All preferred charts give the same orientation (positive determinant
for the coordinate differential from preferred basis at x to chart). -/
def Oriented (M : Mfd 3) : Prop :=
  ∀ p x, x ∈ (M.chart p).source → 0 < (jac M (flat 3) (M.chart p) x).det

/-- All preferred charts use volume coordinates for the same volume form. -/
def Volume (M : Mfd 3) : Prop :=
  ∀ p x, x ∈ (M.chart p).source → (jac M (flat 3) (M.chart p) x).det = 1

/-- Replace the atlas (same underlying topological space). -/
structure Change (M : Mfd 3) where
  chart : M → OpenPartialHomeomorph M (V 3)
  mem : ∀ p, p ∈ (chart p).source
  compat : ∀ p q,
    ContDiffOn ℝ 1 (chart q ∘ (chart p).symm)
      ((chart p).target ∩ (chart p).symm ⁻¹' (chart q).source)

def Change.on {M : Mfd 3} (c : Change M) : Mfd 3 :=
  { M with chart := c.chart, mem := c.mem, compat := c.compat }

/-- Same oriented smooth structure: the identity is a positive diffeomorphism. -/
def Change.SameStructure {M : Mfd 3} (c : Change M) : Prop :=
  Cd M c.on ∞ id ∧ Cd c.on M ∞ id ∧ ∀ p, 0 < (jac M c.on id p).det

end Atlas

/-- A packed atlas. The presentation uses fields through `change_le`;
the remaining data is auxiliary for the construction. -/
class Pack (Y : Mfd 3) where
  reg : Reg Y ∞
  compact : CompactSpace Y
  det : Atlas.Volume Y
  count : ℕ
  radius : ℝ
  radius_pos : 0 < radius
  center : Fin count → V 3
  anchor : Fin count → Y
  patch : Fin count → OpenPartialHomeomorph Y (V 3)
  patch_eq (i) : patch i = Y.chart (anchor i)
  target (i) : (patch i).target = Metric.ball (center i) radius
  small (i) : Metric.closedBall (center i) radius ⊆ Metric.ball 0 (1 / 10)
  sep {i j} : i ≠ j → 2 * radius < dist (center i) (center j)
  pref : Y → Fin count
  pref_eq (p) : patch (pref p) = Y.chart p
  pref_small (p) : Y.chart p p ∈ Metric.ball (center (pref p)) (radius / 4)
  /-- Overlap maps nearly preserve Euclidean frequency length. -/
  change_le {i j x} : x ∈ (patch i).target → (patch i).symm x ∈ (patch j).source →
    ∀ v, √(∑ k, ((jacmat (patch j ∘ (patch i).symm) x)ᵀ *ᵥ v) k ^ 2) ≤
      1.01 * √(∑ k, (v k)^2)
  -- Quadratic partition of unity
  cut : V 3 → ℝ
  cut_cd : ContDiff ℝ ∞ cut
  cut_supp : tsupport cut ⊆ ⋃ i, Metric.ball (center i) (radius / 2)
  cut_pos {i x} : x ∈ Metric.closedBall (center i) (radius / 3) → 0 < cut x
  win : Fin count → Y → ℝ
  win_supp (i) : tsupport (win i) ⊆ (patch i).source
  win_eq {i x} : x ∈ (patch i).source → win i x = cut (patch i x)
  square (x) : ∑ i, win i x ^ 2 = 1
  /-- Extended overlap (and isotopy). At time 1 takes i-coordinates to
  j-coordinates, above the overlap. -/
  iso : Fin count → Fin count → ℝ → V 3 → V 3
  iso_cd (i j) : ContDiff ℝ ∞ (fun z : ℝ × V 3 => iso i j z.1 z.2)
  iso_grid (i j t x) (k : Fin 3 → ℤ) :
    iso i j t (x + fun a => (k a : ℝ)) = iso i j t x + fun a => (k a : ℝ)
  iso_zero (i j x) : iso i j 0 x = x
  iso_self (i t x) : iso i i t x = x
  iso_inv (i j t x) : iso j i t (iso i j t x) = x
  iso_cube (i j t) : MapsTo (iso i j t) (Metric.ball 0 (2 / 5)) (Metric.ball 0 (2 / 5))
  iso_mem {i j x} : x ∈ (patch i).target →
    (iso i j 1 x ∈ (patch j).target ↔ (patch i).symm x ∈ (patch j).source)
  iso_eq {i j x} : x ∈ (patch i).target → (patch i).symm x ∈ (patch j).source →
    iso i j 1 x = patch j ((patch i).symm x)

attribute [scoped instance] Pack.compact

abbrev Disk (Y : Mfd 3) [Pack Y] := Fin (Pack.count Y)

variable {Y : Mfd 3} [Pack Y]

/-- Closed coordinate disk, r in units of the pack radius. -/
def closedDisk (i : Disk Y) (r : ℝ) : Set (V 3) :=
  Metric.closedBall (Pack.center i) (r * Pack.radius Y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
