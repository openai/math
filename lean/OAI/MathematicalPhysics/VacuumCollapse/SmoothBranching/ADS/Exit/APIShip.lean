module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Bend.APIBend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRetain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Anchor

/-!
# Through the exit for cap families

ADS. Specify as input a varying family of compact core fields with
retention and exact matching on an exterior seam. Propagate through
a full-disk exit; read off radiation there from the compact calibration,
even for rough blends.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Ultra Align
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- The calibrated news, taken to be zero before the corner cut. -/
def calNews (l : Sleeve) (f : Rig) (u : ℝ) (θ : V 3) : Mat 3 3 :=
  if l.early ≤ u then (2 : ℝ) • (f.cal l).P f (tx (l.tick u) θ) else 0

variable [Request] [Design] [Scene]

/-- Comparison of the exit signal at the marker, through retarded times
on any cheap scale. -/
def Reads (l : Sleeve) (z : Depth) (f : Hy Rig) (b : Band) (c : Hy Cabin) : Prop :=
  ∀ (θ : Hy (V 3)) (u : Hy ℝ), Ev (rad θ = 1 ∧ b.early ≤ u) → u ≲[z.cheap] 1 →
    ‖c.signal (tx (2 * c.R) ((2 * c.R - u) • θ)) - calNews l f u θ‖ ≺[z.cheap] 1

variable [Arenas] {T : Type} [TopologicalSpace T]

/-- Parameters `U`. Model and bend fixed. -/
structure Crew (U : Set T) (M : Model) (d : Bend) (ρ : ℝ) (z : Depth)
    (f : Hy (T → Rig)) : Prop where
  nonempty : U.Nonempty
  quiet : M.quiet = true
  ok : d.Ok M
  anchor : d.anchor = 2 - Arenas.δ / 2
  origin : d.origin = 2 - Arenas.δ
  radius : GoodR z.R
  shape : @Eq (Hy ℝ) z.h h
  blend (x : Hy T) : Ev (x ∈ U) → Blend M ∞ ρ z (f x)
  retain (x : Hy T) : Ev (x ∈ U) → Retain M ρ z (f x) m
  agree (x : Hy T) : Ev (x ∈ U) →
    Ev (d.Agree M.sl ρ z.R (f x) (arena.corePhy .cap))
  cont : Ev (∀ x ∈ U, Varies M ρ (𝓝[U] x) f (f x))

/-- One band and a family of exits with matching pieces. -/
structure Crossing (U : Set T) (M : Model) (z : Depth) (f : Hy (T → Rig))
    (b : Band) (c : Hy (T → Cabin)) : Prop where
  ready : FleetReady U arena.cap b z.R c
  early : b.early ≤ M.sl.early
  read (x : Hy T) : Ev (x ∈ U) → Reads M.sl z (f x) b (c x)
  arrive : Ev (∀ x ∈ U, ∃ P : Piece, P.Ok ∞ ∧ Sky.Anchored Arenas.δ arena.cap P ∧
    ∃ a, P.Top ∞ ((c x).port b arena.cap) a)

class CrossingAPI : Prop where
  cross {T : Type} [TopologicalSpace T] {U : Set T} {M d ρ z} {f : Hy (T → Rig)}
      (crew : Crew U M d ρ z f) :
    ∃ b, ∃ c : Hy (T → Cabin), Crossing U M z f b c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
