module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserGlobalKBouquet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Parade
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Extra conclusions from a pinned expansion

Interface for macro-target payments and the leading flash. `Afterimage`
is the comparison of slow films after processing a request with
prescribed song (`Wants`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control SmoothBranching.Ultra Branching.Stab.Pole SmoothBranching.Stab.Pole
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast SmoothBranching.Cx

namespace Board

variable {θ : Turf} (B : Board θ)
local notation "H" => (θ.prominence : ℝ)

structure Afterimage (z : Hy ℂ) (l₀ : Lilt θ) (l : Hy (Lilt θ))
    (dl₀ dl : Hy (Duo (Lilt θ))) : Prop where
  origin : Ev (B.LiltPair l₀ z dl₀)
  rate (i) : B.LiltGrade B.ω.sub 1 z (Metric.ball (0 : ℝ) 6) H
    (fun _ => l₀.dfilm (dl₀ i))
  change (i) : B.LiltGrade B.ω.sub (B.ω.a ^ 5) z (Metric.ball (0 : ℝ) 6) H
    (fun _ => l.dfilm (dl i) - B.ω.a ^ 4 • l₀.dfilm (dl₀ i))

end Board

variable [Keys] [Plan] [Album.Base] [Base] [Ray.Layout] [Mount]
variable [Tracks] [Lamp] [Bouquet] [Process]
variable {e : Cal.Env}

namespace Tour

/-- The optional leading-order pin signal requested. -/
def Wants (r : Request e) : Prop :=
  Ev (r.act = 0) ∧
  (∀ j, Ev (∀ w, Set.EqOn (r.force w).uncurry 0
    ((GlobalK.key e).fleet.diamond j (15 * (GlobalK.key e).fleet.L)))) ∧
  ∃ p Z, (GlobalK.key e).Broadcast (Base.show0 e) width width (Bouquet.dev e)
    r.twist r.gain r.force 0 r.song p Z

end Tour

open Tour

namespace Process

structure Premium (r : Request e) (c : Hy (Cx (V e.n))) : Prop where
  paid [UIdx] :
    bforce r = r.force + (Lamp.source e).send (Base.show0 e).P r.twist c
  cost : ‖c‖ ≲[pulse.sub] 1
  cheap : Wants r → ‖c‖ ≲[pulse.sub] pulse.a
  flash : Wants r → ∃ dl₀,
    (board e).Afterimage r.twist (root e) (path e r.point).l dl₀
      (fun i => (response r i).l) ∧
    ∀ i, Ev ((board e).Reads
      ((r.song (probe i)).u.uncurry, (r.song (probe i)).slots) (dl₀ i))

class PremiumAPI [Requested] : Prop where
  premium {e : Cal.Env} (he : Requested.valid e) {r : Request e} (h : Asked r)
    (hp : r.kind = .pin) : ∃ c, Premium r c

end Process

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
