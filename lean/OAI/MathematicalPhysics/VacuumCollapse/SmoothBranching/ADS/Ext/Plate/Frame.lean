module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Mask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# Vocabulary for persistent patches of the reference Hamiltonian

The low optical construction (ADS roptic, stations) makes a
reference graph, conservable through the optical changes, together
with a first integral on a cone. In large regions we keep axial
symmetry so the integral is angular momentum. There are also
patches of a much more precise nature. They go with the stationary
and glider geometry; a given patch is first made at a particular
stage, and we want to conserve it, even after we move on to finer and
finer scales and keep on making new corrections. We want exact
conservation in the symbolic field at the new scale; it's not
enough to store the functions to high accuracy at the original scale.

A patch is in its slot (in terms of the level coordinate), and
affects only the cumulative reference graph and integral there.
It has a frame (slot, budgets, periodicity). A `Stamp` is an
immutable prescription for such a patch; we can run the prescription
again at later scales.

This vocabulary is common to the different patch constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Ultra

/-! ## Frames -/

structure Frame (R : Type) where
  lo : R
  hi : R
  /-- size budget -/
  q : R
  /-- time frequency -/
  freq : R
  /-- angular frequency -/
  m : R
deriving Inhabited

namespace Frame
variable {R : Type} [Field R] [LinearOrder R]

def Inside (p : Frame R) (x : R) : Prop :=
  p.lo + p.q⁻¹ ≤ x ∧ x ≤ p.hi - p.q⁻¹

structure Sane (p : Frame R) : Prop where
  q : 1 ≤ p.q
  lo : |p.lo| ≤ p.q
  hi : |p.hi| ≤ p.q
  ordered : p.lo ≤ p.hi
  freq : |p.freq| ≤ p.q
  m : |p.m| ≤ p.q

structure Link [Zoom] (p : Frame K) (r : Hy (Frame ℝ)) : Prop where
  lo : Reads p.lo r.lo
  hi : Reads p.hi r.hi
  q : Reads p.q r.q
  freq : Reads p.freq r.freq
  m : Reads p.m r.m

end Frame

/-! ## Patches -/

/-- The fields of the patch. Contributions:

* paste `H`, plus the background multiplied by `1 - cover`;
* first integral is angular momentum plus `Y`. -/
structure Graft (R : Type) where
  cover : Fn R
  H : Fn R
  Y : Fn R
deriving Inhabited

/-- Localization in rescaled photon radius. -/
def Reef [Zoom] (a : Hall K) (x : Fin 4 → K) : Prop :=
  4 / 1000 ≤ a.R x ∧ a.R x ≤ 6 / 1000

def pPhi [Zoom] : Fn K := fun z => Hall.pPhi z.1 z.2

namespace Graft
variable [Zoom]

/-- Common conditions, in either coordinate system below. -/
structure Good (g : Graft K) (w : ℝ) (p : Frame K) : Prop where
  regular_cover : Regular0 w g.cover
  regular_H : Regular w g.H
  regular_Y : Regular w g.Y
  time_cover : Time p.freq g.cover
  time_H : Time p.freq g.H
  time_Y : Time p.freq g.Y
  full : ∀ z ∈ slit, g.cover z ≠ 1 → g.Y z = 0

def ZeroAt (g : Graft K) (z : Pt K) : Prop :=
  g.cover z = 0 ∧ g.H z = 0 ∧ g.Y z = 0

/-- Patch in the Cartesian coordinates. -/
structure OK (g : Graft K) (w : ℝ) (p : Frame K) (a : Hall K) (μ b : K) : Prop
    extends Good g w p where
  axial : ∀ z ∈ slit, AxialAt g.cover z
  spin_H : Spin p.m g.H
  spin_Y : Spin p.m g.Y
  support : ∀ z ∈ slit, ¬ g.ZeroAt z → p.Inside (a.level z.1) ∧ Reef a z.1
  integral : ∀ z : Pt K, a.Cone μ z.1 z.2 → drift g.H (pPhi + g.Y) z = 0
  low : ∀ z : Pt K, a.Cone μ z.1 z.2 → b * |pPhi z| ≤ |pPhi z + g.Y z|

/-! An even stronger kind of patch, in annular chart coordinates.
Here we have an integral everywhere, not just on a cone.
The index-1 coordinate is chart longitude. -/
def pen : Fn K := fun z => z.2 0

def slide (i : Fin 4) (t : K) (z : Pt K) : Pt K :=
  (z.1 + Pi.single i t, z.2)

def Deck (F : Fn K) (i : Fin 4) (ν : K) : Prop :=
  ∀ t, Turn ν t → ∀ z ∈ slit, F (slide i t z) = F z

structure AnnFit (g : Graft K) (w : ℝ) (p : Frame K) (a : T.Glide.Ann K) : Prop
    extends Good g w p where
  axial : ∀ z ∈ slit, ∀ t, g.cover (slide 1 t z) = g.cover z
  spin_H : Deck g.H 1 p.m
  spin_Y : Deck g.Y 1 p.m
  longitude_H : Deck g.H 1 1
  longitude_Y : Deck g.Y 1 1
  loop_cover : Deck g.cover 3 1
  loop_H : Deck g.H 3 1
  loop_Y : Deck g.Y 3 1
  support : ∀ z ∈ slit, ¬ g.ZeroAt z → p.Inside (a.x (z.1 2))
  integral : ∀ z ∈ slit, drift g.H (pen + g.Y) z = 0
  small : ∀ z ∈ slit, |g.Y z| ≤ 1 / 10000000 * |pen z|

structure Reps (g : Graft K) (r : Hy (Graft ℝ)) : Prop where
  cover : ModelsOn g.cover r.cover slit
  H : ModelsOn g.H r.H slit
  Y : ModelsOn g.Y r.Y slit

end Graft

/-! ## Storage -/

/-- An immutable recipe; the scale of rendering may change. -/
structure Stamp where
  frame : Frame ℝ
  render : ℝ → Graft ℝ
deriving Inhabited

/-- Defines a class of legal recipes. -/
abbrev Rule := Stage.Site → Stamp → Prop

/-- Represents the same K patch over a range of rendering scales.
In particular we can render the whole plate at an archived frame,
with a choice of scale adapted to other ingredients. -/
def Inscribed [Zoom] (r : Hy Stamp) (w : ℝ) (g : Graft K) : Prop :=
  ∀ (d : ℝ), w < d → ∀ (t : K) (s : Hy ℝ), ExactPrice d t → Reads t s →
    g.Reps (r.render s)

/-- The stamp rule really produces patches. Parametrized by
the raw site, width for the resulting patch, allowance for the
size budget, arena, aperture and low-bound factor. -/
def Sound [Zoom] (rule : Rule) (site : Hy Stage.Site)
    (w q : ℝ) (a : Hall K) (μ b : K) : Prop :=
  ∀ r : Hy Stamp, Ev (r.frame.Sane) → Ev (rule site r) →
    ∀ (p : Frame K), p.Link r.frame → Price (-q) p.q →
      0 < p.freq → 0 < p.m → IntK p.m →
      ∃ g : Graft K, g.OK w p a μ b ∧ Inscribed r w g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
