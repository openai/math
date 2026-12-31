module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationCasting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationFlow

/-!
# Staffing and the ticket roll

Readiness for creating the firmware, then selecting the ticket factory.

Two limits as in `Studio`, `Master`. Approach generic on
`Press.roll`, and, late in the roll, approach a working station
using `Press.pulse`. Also records the Lipschitz estimate for
perturbations in tilt. See Hc7–8 and Vp.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

noncomputable section

open Ultra Filter
open scoped FastInstances

/-- What readiness with staff provides. -/
structure Desk.Gift [Costumer] [DeskService] (e : Cal.Env) (d : Desk e.θ) : Prop where
  primed : Primed e d.base
  works : d.Works
  pins : d.r = 0
  built : d.recipe.Built d.base d.n
  baffled : d.base.Baffled
  period : ∃ m : ℕ, d.base.P = m * Real.log 2
  planned : |d.base.rates.s - e.θ.Splan| < (e.θ.S : ℝ)⁻¹

class CostumerAPI [Costumer] [DeskService] [Cusp.Engine] : Prop where
  desk {e : Cal.Env} {s} : Primed e s → ∃ d, Staffed e d ∧ d.base = s
  gift {e : Cal.Env} {d} : Staffed e d → Desk.Gift e d
  persist {e : Cal.Env} {d : Desk e.θ} {x : Hy Feed} {t : Hy (Shot e.θ d.n d.B)} :
    Staffed e d → d.Flow x 0 t → Ev x.Cold → Ev (Page.Built e.θ t.tape) →
    Ev (Primed e t.toConsole)

/-! ## Ticket guarantees -/

variable {θ : Turf}

/-- Scale estimate on two nearby shots. -/
structure Shot.Flicker [Cusp.Engine] {n : ℕ} {B : Finset Meter} (s t : Hy (Shot θ n B)) (r : Hy ℝ) :
    Prop where
  delta : ‖t.delta - s.delta‖ ≲ r
  z : ‖t.z - s.z‖ ≲ r
  image : t.image - s.image ≲g[Take.brightness θ] r
  v : t.v - s.v ≲g[Ground.Iso θ.pitch Set.univ] r
  xi : t.xi - s.xi ≲g[slotGauge] r
  knobs : t.cmd.knobs - s.cmd.knobs ≲g[dialGauge] r

namespace Press

variable (p : Press θ)

/-- Preparation and approximation guarantees. -/
structure Loaded [DeskService] : Prop where
  works : p.desk.Works
  built : p.desk.recipe.Built p.base p.desk.n
  pins : p.desk.r = 0
  baffled : p.base.Baffled
  routed (n) : (p.series n).Routed p.base
  footprint : ∃ R > 0, ∀ n, (p.series n).Tapes p.desk.B p.desk.n (Page.In R)
  presets (n k) : k ∈ p.base.cmd.job.presets → (p.series n).seed.2.2 k = p.base.cmd.knobs k
  faint {n : Hy ℕ} : Near atTop n → p.desk.recipe.Faint p.base p.desk.n p.desk.r (p.series n)

structure Packed [DeskService] [Cusp.Engine] : Prop extends p.Loaded where
  tiny {q : Hy Req} : Near p.pulse q → ‖p.target q‖ ≺₀ 1
  flow {n : Hy ℕ} {q : Hy Req} :
    Near p.roll (n, q) → p.desk.Flow (p.feed n q) (p.target q) (p.shot n q)
  late : ∀ᶠ n in atTop, ∀ q : Hy Req, Near p.pulse q →
    (p.ticket n p.center).Close (p.ticket n q) ∧
    ‖(p.shot n q).delta - (p.shot n p.center).delta‖ ≺₀ 1 ∧
    ‖(p.shot n q).z - (p.shot n p.center).z‖ ≺₀ 1
  lip {n : Hy ℕ} {q q' : Hy Req} {r : Hy ℝ} :
    Near p.roll (n, q) → Near p.roll (n, q') →
    Ev (q' = { (q : Req) with tilt := q'.tilt }) →
    Ev (∀ i, |q'.tilt i - q.tilt i| ≤ r) →
    Shot.Flicker (p.shot n q) (p.shot n q') r

end Press

class Pressing [Studio] [DeskService] [Cusp.Engine] : Prop where
  packed : Ev press.Packed

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
