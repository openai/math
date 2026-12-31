module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualReciprocity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Literal seam transpose

On complementary shops, there is no uncontrolled flux through a
spatial chamber boundary. The time-seam flux thus pairs the ordinary
return and the literal dual return as transposes. Since the seam form
is bounded and nondegenerate on sufficiently regular data in both
slots, dichotomies beyond a common strict-decay cut give perfect
duality of **finite dimensional** past spaces.

We avoid extending returns down a negative-order scale; the transfer
uses estimates on powers just at the positive Sobolev working levels
of the two dichotomies.

The sign convention gives
`seam (kick f) w = Pair f (reflect (dual.solve (w,0)))`.
Both returns are run forward in their respective clocks.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.WJ Stabilization.Branching.WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "H" => Phase (I → ℝ)
local notation "W" => Ground (I → ℝ)

/-- Flip the velocity. -/
def flip : H →ₗ[ℝ] H := LinearMap.id.prodMap (-LinearMap.id)

def seam (x : Return I) : H →ₗ[ℝ] H →ₗ[ℝ] ℝ :=
  ((LC.flux x.m.lc 0).flip.comp flip).flip

/-- Reflect a single slab in time. -/
def reflect (x : Return I) (u : W) : W := (Ground.advance x.P u).rev

structure Partners (x y : Return I) : Prop where
  machine : y.m = x.m.dual
  period : y.P = x.P
  rate : y.β = x.β
  shop : x.c.BackToBack y.c

/-- Identities holding without spectral assumptions. -/
structure Exchange (x y : Return I) : Prop where
  sol {u v f g : W} (hu : x.m.Sol x.c 20 x.slab f u) (hv : y.m.Sol y.c 20 y.slab g v) :
    brickPair 0 x.P f (x.reflect v) = brickPair 0 x.P u (x.reflect g) +
      (x.seam (u.pair x.P) (v.pair 0) - x.seam (u.pair 0) (v.pair y.P))

  A {v w} (hv : (x.X 20).mem v) (hw : (y.X 20).mem w) :
    x.seam (x.A v) w = x.seam v (y.A w)
  kick_left {f w} (hf : (x.Y 20).mem f) (hw : (y.X 20).mem w) :
    x.seam (x.kick f) w = brickPair 0 x.P f (x.reflect (y.solve (w,0)))
  kick_right {v g} (hv : (x.X 20).mem v) (hg : (y.Y 20).mem g) :
    x.seam v (y.kick g) = brickPair 0 x.P (x.solve (v,0)) (x.reflect g)

  bound : ((x.X 20).op ((y.X 20).op Gauge.ofNorm)).mem (fun v w => x.seam v w)
  separates_left {v} (hv : (x.X 20).mem v)
      (h : ∀ w, (y.X 32).mem w → x.seam v w = 0) : v = 0
  separates_right {w} (hw : (y.X 20).mem w)
      (h : ∀ v, (x.X 32).mem v → x.seam v w = 0) : w = 0

/-- Perfect pairing on past spaces at a gap. -/
structure Perfect (x y : Return I) : Prop where
  proj {v w} (hv : (x.X 32).mem v) (hw : (y.X 32).mem w) :
    x.seam (x.proj v) w = x.seam v (y.proj w)
  left {v} (hv : v ∈ x.past) (h : ∀ w ∈ y.past, x.seam v w = 0) : v = 0
  right {w} (hw : w ∈ y.past) (h : ∀ v ∈ x.past, x.seam v w = 0) : w = 0
  rank : Module.finrank ℝ x.past = Module.finrank ℝ y.past
  scalar (c : ℝ) :
    (∀ v ∈ x.past, x.A v = c • v) ↔ (∀ w ∈ y.past, y.A w = c • w)

class SeamAPI : Prop where
  exchange {I : Type} [Fintype I] [DecidableEq I]
      {x y : Return I} {r s} (p : x.Partners y) (hx : x.Base r) (hy : y.Base s) :
    x.Exchange y

  gap_iff {I : Type} [Fintype I] [DecidableEq I]
      {x y : Return I} {r s} (p : x.Partners y) (hx : x.Frozen r) (hy : y.Frozen s) :
    x.gap ↔ y.gap
  perfect {I : Type} [Fintype I] [DecidableEq I]
      {x y : Return I} {r s} (p : x.Partners y) (hx : x.Frozen r) (hy : y.Frozen s)
      (hg : x.gap) :
    x.Perfect y

namespace Partners

export SeamAPI (exchange gap_iff perfect)
end Partners

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return
