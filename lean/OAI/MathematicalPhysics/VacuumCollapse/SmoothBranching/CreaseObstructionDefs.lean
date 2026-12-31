module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import Mathlib.LinearAlgebra.Ray

/-!
# Creases and two consequences of seam parametrization

These are definitions and contracts for the Ik2.2 obstruction (leading to an
actual crease in the physical spacetime), and Ij2.3 black-region deduction.
`Param` also feeds the panel argument of Ik2.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

open Set
open scoped ContDiff

variable {N : Mfd 4}

namespace Lor

variable {g : Lor N} {H : Set N} {x : N} {v : V 4}

/-- Incoming generator: a nonzero future null direction at `x` attained by an
affinely parameterized geodesic segment in `H`, with `x` as final point.
We specify null, future and nonzero at the endpoint (hence throughout in a
regular spacetime). -/
structure Incoming (g : Lor N) (H : Set N) (x : N) (v : V 4) : Prop where
  causal : g.causal x v
  null : bil (g.mat x) v v = 0
  ne : v ≠ 0
  seg : ∃ γ : ℝ → Tangent N, ∃ t > (0 : ℝ),
    g.GeoOn γ (Icc 0 t) ∧ γ t = ⟨x, v⟩ ∧ ∀ s ∈ Icc 0 t, (γ s).base ∈ H

lemma Incoming.mem (h : g.Incoming H x v) : x ∈ H := by
  obtain ⟨γ, t, ht, _, he, hH⟩ := h.seg
  exact (he ▸ hH t ⟨ht.le, le_rfl⟩ : (⟨x, v⟩ : Tangent N).base ∈ H)

/-- At least two incoming generator directions (distinct as future rays). -/
def CreaseAt (g : Lor N) (H : Set N) (x : N) : Prop :=
  ∃ v w, g.Incoming H x v ∧ g.Incoming H x w ∧ ¬ SameRay ℝ v w

lemma CreaseAt.mem (h : g.CreaseAt H x) : x ∈ H := by
  obtain ⟨_, _, hv, _⟩ := h
  exact hv.mem

end Lor

namespace Crease

/-- A smooth parametrization up to a compact mask. The mask needn't have
any regularity. Think of `F` as geodesic flow from an early seam: two real
parameters label the ray on the seam; one more measures time along it.
Only specifying the properties used, not requiring injectivity even in
the label. `smooth` is C∞ *at* each parameter (thus e.g. C¹ on some
neighborhood, assuming smooth atlas); on the interior of the mask this gives C∞ on an open set. -/
structure IsParam (g : Lor N) (P H K : Set N) (D : Set (V 2 × ℝ))
    (F : V 2 × ℝ → N) : Prop where
  compact : IsCompact D
  image : F '' D = K
  smooth : ∀ x ∈ D, CdAt (flat 2 ×ᵐ line) N ∞ F x
  crease : ∀ x ∈ D, ∀ y ∈ D, F x = F y → x ≠ y → g.CreaseAt H (F x)
  causal : ∀ x ∈ D, ∀ y ∈ D, x.1 = y.1 →
    g.Causal P (F x) (F y) ∨ g.Causal P (F y) (F x)

/-- Incoming generators on `H`; every compact part of `H` admits one parametrization. -/
structure Param (g : Lor N) (P H : Set N) : Prop where
  incoming : ∀ x ∈ H, ∃ v, g.Incoming H x v
  exists_param : ∀ K, IsCompact K → K ⊆ H → ∃ D F, IsParam g P H K D F

open World

/-- Ik2.2 variant: spacelike annular test slice in place of the far graph.
If no crease, the two labels of `Param` would separate points on an
intermediate separator, impossible topologically. -/
class ObstructionAPI : Prop where
  exists_crease {N : Mfd 4} {g : Lor N} {P H M : Set N}
      (par : Param g P H) (fr : P ∩ frontier M ⊆ H) (op : IsOpen M)
      (slice : V 3 → N) (cont : ContinuousOn slice annulus)
      (rim_pre : ∀ x, rad x = rim → slice x ∈ M)
      (stop_post : ∀ x, rad x = stop → slice x ∉ closure M)
      (phys : MapsTo slice {x | rim < rad x ∧ rad x < stop} P)
      (anti : ∀ x ∈ {x | rim < rad x ∧ rad x < stop}, slice x ∈ H →
        ∀ y ∈ {x | rim < rad x ∧ rad x < stop}, slice y ∈ H →
        g.Causal P (slice x) (slice y) → x = y) :
      ∃ x ∈ {x | rim < rad x ∧ rad x < stop}, g.CreaseAt H (slice x)

/-- Ij2.3: `P` physical, `M` pre-horizon, `B` adds the relevant piece of infinity. -/
class BlackAPI : Prop where
  exists_black {N : Mfd 4} {g : Lor N} {P M H : Set N}
      (reg : g.Regular 2 P) (op : IsOpen M)
      (past : g.PastSet P M) (fr : H ⊆ P ∩ frontier M)
      {x} (hx : g.CreaseAt H x) {B} (pre : B ∩ P ⊆ M) :
      ∃ T, IsOpen T ∧ T.Nonempty ∧ T ⊆ M ∧ ∀ x ∈ T, ∀ q ∈ B \ M, ¬ g.Causal B x q

end Crease

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
