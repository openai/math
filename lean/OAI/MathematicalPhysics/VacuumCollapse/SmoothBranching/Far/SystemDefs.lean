module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.FrameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# The far system: interface for the geometric and algebraic calculation

In the far strip construction (see CLK W.2; Log-Y damped variant used here),
we extract a polynomially weighted first-order system of a specific profile.
It describes a physical vacuum metric in conformal double-null gauge plus a
choice of parallel orthonormal screen frame. Its unknowns include redundant
frame curvature components, organized in symmetric Maxwell pairs.

This file records what else we need from that calculation, besides the
principal part and grading required by `Profile.Good`:

* What regularity is needed to initialize the system from a metric and frame?
* What does control of a physical solution to the system tell us about
  geometric quantities of interest?

Everything in this interface is purely local.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff

/-- The inputs to the formulas for packed variables before singular
weights are applied. -/
abbrev Inputs :=
  ℝ × Mat 4 4 × Mat 2 2 × T3 4 × (Fin 4 → Mat 2 2) × T4 4 × Mat 4 4

def inputJet (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4) : Inputs :=
  (z 0, K z, E z, Coord.christ K z, fun i => pd i E z, Coord.weyl K z, Coord.schouten K z)

/-- Conditions at a regular boundary point, e.g., of a reference
solution with round data and canonical boundary frame. Shape is needed
only within the boundary. -/
structure RegularBoundary (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4) : Prop where
  boundary : z 0 = 0
  cd : ContDiffAt ℝ 5 K z
  frame_cd : ContDiffAt ℝ 5 E z
  shape : ∀ᶠ w in 𝓝 z, w 0 = 0 → Shape (K w) (w 0) ∧ bsh (K w) = 0
  weyl : Coord.weyl K z = 0
  station : pd 1 (σ ∘ K) z = 0
  station_frame : pd 1 E z = 0

/-- The state extracted from physical fields is a smooth function of regular
inputs times a power of η divided by Y, with the numerator vanishing on the
boundary of a regular reference solution. -/
def Profile.RegularInput {ι : Type} (P : Profile ι) (pack : Packing ι) : Prop :=
  ∀ i : ι, ∃ u : Inputs → ℝ,
    (∀ a : Inputs, (σ a.2.1).det ≠ 0 → 0 < f a.2.1 → ContDiffAt ℝ ∞ u a) ∧
    (∀ (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4), 0 < z 0 → Framed 5 K E z →
      pack K E z i = η (z 0) ^ (P.r i) * u (inputJet K E z) / z 0) ∧
    (∀ K E z, RegularBoundary K E z → u (inputJet K E z) = 0)

/-- Values of interest in physical variables after inserting suitable
weights, including the sharper second derivative bound in strong mode. -/
abbrev Outputs :=
  Mat 4 4 × Mat 4 4 × V 2 × V 2 × ℝ × V 2 × Mat 2 2 × Mat 4 4

def observables (d : Bool) (K : V 4 → Mat 4 4) (z : V 4) : Outputs :=
  (K z,
   η (z 0) ^ 8 • pd 0 K z,
   bsh (K z),
   pd 0 (bsh ∘ K) z,
   η (z 0) ^ 24 * Syy K z,
   η (z 0) ^ 9 • Sya K z,
   Saa K z,
   if d then η (z 0) ^ 8 • pd 0 (pd 0 K) z else 0)

/-- State with the improving (tier) estimates absorbed into the variables. -/
def Profile.sharp {ι : Type} (P : Profile ι) (X : V 4 → ι → ℝ)
    (z : V 4) (i : ι) : ℝ :=
  X z i / η (z 0) ^ (P.tier i)

/-- Inputs to the smooth function recovering observables: η, sharpened
state, its conormal Y derivative. -/
def Profile.outputInput {ι : Type} [Fintype ι] (P : Profile ι)
    (X : V 4 → ι → ℝ) (z : V 4) :
    ℝ × (ι → ℝ) × (ι → ℝ) :=
  (η (z 0), P.sharp X z, z 0 • pd 0 (P.sharp X) z)

def Profile.RegularOutput {ι : Type} [Fintype ι] (P : Profile ι)
    (d : Bool) (pack : Packing ι) : Prop :=
  ∃ u : (ℝ × (ι → ℝ) × (ι → ℝ)) → Outputs, ContDiff ℝ ∞ u ∧
    ∀ (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4), 0 < z 0 → Framed 5 K E z →
      u (P.outputInput (pack K E) z) = observables d K z

/-- Existence of a graded far system, with the properties relating the
packed variables to actual physical quantities that are needed to apply
the analytic results. -/
class SystemAPI : Prop where
  system (d : Bool) :
    ∃ (ι : Type) (_ : Fintype ι) (P : Profile ι) (pack : Packing ι),
      P.Good d ∧ P.Supports pack ∧ P.RegularInput pack ∧ P.RegularOutput d pack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
