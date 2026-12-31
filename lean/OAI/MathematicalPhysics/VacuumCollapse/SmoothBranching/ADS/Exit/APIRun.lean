module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena

/-!
# Propagation from the center to the exit

ADd. Given a trial and data at the center, propagate in a window
through its target, up to an exit slab ready for the long leg.
The slab and the markers on it are for a fixed trial; the exterior
may still undergo an update.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Align Direct

/-- Choice of a window with margin for a trial. Very early
times (even before `b.early`) are allowed in the target. -/
structure Aims (T : Trial) (b : Band) : Prop where
  ok : b.Ok
  full : b.full = true ↔ T.mode = .quiet
  early : b.early + 100 ≤ T.b.early
  high : ∀ x, x ≠ 0 → T.b.early + b.gap ≤ b.hi x
  target : ∀ q ∈ T.target, q.1 ≤ b.hi q.2.1
  final : T.mode ≠ .quiet → ∀ x, x ≠ 0 → b.hi x + 9 * b.gap ≤ T.b.final x
  last : T.mode = .fold → ∀ x, x ≠ 0 → T.b.last x + b.gap ≤ b.hi x
  low : T.mode = .quiet → b.early + 100 ≤ -T.b.catchBound
  catchHi : T.mode = .quiet → ∀ x, x ≠ 0 → T.b.catchBound + 100 ≤ b.hi x

/-- Input order. -/
def toll (k : ℕ) := (k + 1) * 10 ^ 6

variable [Request] [Design]

/-- Success for the actual data and exterior: reach the exit port,
with entry hypersurface as prescribed, and carry ray/sheet markers
through the solution. -/
structure Arrival [Moment] (k : ℕ) (T : Trial) (s : Sample) (y : Rep)
    (b : Band) (c : Cabin) (C : ℝ) (cut : sph 2 → ℝ)
    (e : Entry) (f : V 4 → e.p.M) : Prop where
  lands : T.Lands (T.mode.order k) s y e
  top : e.p.Top (T.mode.order k) (c.port b y) f
  rays : T.mode = .quiet →
    Ray.Feed e.p.W e.p.K e.e {x | rad x ≤ 1/5}
      (f ∘ Ray.seam (2 * c.R) 1) (Ray.cap T.b.catchBound C)
  sheet : T.mode = .fold →
    Ray.Sail e.p.W e.p.K k
      (e.e ∘ Ray.shell) (-s.sec) (f ∘ Ray.seam (2 * c.R) 1) cut

variable [Scene] [Arenas]

structure Ride (k : ℕ) (T : Trial) (s : Hy Sample) (b : Band) (c : Hy Cabin)
    (C : ℝ) (cut : Hy (sph 2 → ℝ)) : Prop where
  aim : Aims T b
  ready : Ready (T.mode.order k) (arena.ext (.seed T.mode.pol)) b c
  emits : Emits (T.mode.order k) b c T.b.news
  tends : T.mode = .fold → Ray.CutTends k cut (fun θ => T.b.last θ.1)
  arrive : Ev (∀ y, Move (arena.ext (.seed T.mode.pol)) y →
    ∃ e f, Arrival k T s y b c C cut e f)

/-- Contract: the slab and its markers. -/
class RunAD : Prop where
  run (k : ℕ) (T : Trial) (s : Hy Sample)
      (hk : 100 ≤ k)
      (hv : T.Valid (toll k))
      (ha : T.AC (toll k) s (arena.ext (.seed T.mode.pol))) :
    ∃ b, ∃ c : Hy Cabin, ∃ C, ∃ cut : Hy (sph 2 → ℝ), Ride k T s b c C cut

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
