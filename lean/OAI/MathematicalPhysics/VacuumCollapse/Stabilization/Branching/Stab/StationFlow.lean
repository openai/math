module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationDeck
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationRouting
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Baffle
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run.Union
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Tuning theorem, forward direction

With a working desk, solve the station equations with prescribed outer
readings for nearby inputs (Hc7–8). Compare the pure solver, inner stage
of this construction.

Includes notions of being on the air and closeness that can also be used
when not prescribed by a desk.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open SmoothBranching

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances

variable {θ : Turf}

namespace Console

variable (s : Console θ)

/-- Damping installed. -/
abbrev Baffled : Prop :=
  s.cmd.rack.Baffled θ s.P s.I s.damp

variable [Cusp.Engine]

/-- Actual broadcast, possibly detuned. The outer readings need not vanish. -/
structure OnAir : Prop where
  on : s.On
  high : (Ground.Iso (θ.S - 100) Set.univ).mem s.u
  union : s.Union ⊤ θ.pitch
  nonneg (i) : 0 ≤ s.cmd.slip i
  off (k) : k ∉ s.cmd.active → s.cmd.knobs k = 0
  zero (i) : i ∈ s.cmd.job.c.nodes → s.detune i = 0
  admit : s.cmd.rack.Admit θ s.P s.k s.I

/-- Strong closeness. No assurances on the site. -/
structure Close (t : Hy (Console θ)) : Prop where
  near : s.Near t.toTake
  v : t.v - s.v ≺₀g[Ground.Iso θ.pitch Set.univ] 1
  cap : Ev (t.cap = s.cap)
  east : Ha.Setup.Approx (2 * θ.S) s.east t.east
  job : Ev (t.cmd.job = s.cmd.job)
  kit : Ev (t.cmd.kit = s.cmd.kit)
  device : Ev (t.cmd.device = s.cmd.device)
  xi : t.xi - s.xi ≺₀g[slotGauge] 1
  knobs : t.cmd.knobs - s.cmd.knobs ≺₀g[dialGauge] 1
  slip : t.cmd.slip - s.cmd.slip ≺₀g[dialGauge] 1
  tilt : t.cmd.tilt - s.cmd.tilt ≺₀g[dialGauge] 1

end Console

def Feed.Cold (x : Feed) : Prop :=
  x.k = 0 ∧ x.slip = 0 ∧ x.tilt = 0

/-- Admissible detuning. -/
def Feed.Range (x : Feed) (s : Console θ) : Prop :=
  (x.k = 0 ∧ x.slip = 0) ∨ (1 ≤ x.k ∧ ∀ i, 0 ≤ x.slip i ∧
    x.slip i * Real.log (max x.k 2) ≤ θ.Λ * s.P / 10 ^ 8)

/-- No detuning, tilt or slip. -/
def Console.Cold (s : Console θ) : Prop :=
  s.k = 0 ∧ s.cmd.slip = 0 ∧ s.cmd.tilt = 0

theorem Console.detune_eq (s : Console θ) (i : s.cmd.rack.nodes) :
    s.detune i = s.tune s.cmd.rack i + s.cmd.opening i ^ 2 := rfl

theorem Console.OnAir.tune [Cusp.Engine] {s : Console θ} (h : s.OnAir)
    (i : s.cmd.rack.nodes) :
    s.tune s.cmd.rack i = -(s.cmd.opening i ^ 2) :=
  eq_neg_of_add_eq_zero_left ((s.detune_eq i).symm.trans (h.zero _ i.2))

theorem Console.OnAir.tune_zero [Cusp.Engine] {s : Console θ} (h : s.OnAir) (hc : s.Cold) :
    s.tune s.cmd.rack = 0 := by
  funext i
  simp [h.tune, Cmd.opening, hc.2.1]

theorem Shot.Cast.rack {n : ℕ} {B : Finset Meter} {t : Shot θ n B}
    {s : Console θ} {x : Feed} (h : t.Cast s x) :
    t.cmd.rack = s.cmd.rack := by
  rw [Cmd.rack, Cmd.rack, h.job, h.kit]

lemma Shot.Cast.cold {n : ℕ} {B : Finset Meter} {t : Shot θ n B}
    {s : Console θ} {x : Feed} (h : t.Cast s x) (hx : x.Cold) :
    t.Cold :=
  ⟨h.k.trans hx.1, h.slip.trans hx.2.1, h.tilt.trans hx.2.2⟩

namespace Desk

variable (d : Desk θ)

structure Variant (x : Hy Feed) : Prop where
  cipher : Ev (Ha.Cipher x.west x.east ⊤ d.base.P)
  west : Ha.Setup.Approx (2 * θ.S) d.base.setup x.west
  east : Ha.Setup.Approx (2 * θ.S) d.base.east x.east
  recipe : d.recipe.Faint d.base d.n d.r x.recipe
  rates : ‖x.rates - d.base.rates‖ ≺₀ 1
  range : Ev (x.Range d.base)
  baffled : Ev (x.k ≠ 0) → d.base.Baffled
  freq : x.k⁻¹ ≺₀ 1
  slip : x.slip ≺₀g[dialGauge] 1
  tilt : x.tilt ≺₀g[dialGauge] 1

structure Flow [Cusp.Engine] (x : Hy Feed) (y : Hy (Volts d.B)) (t : Hy (Shot θ d.n d.B)) :
    Prop where
  variant : d.Variant x
  cast : Ev (t.Cast d.base x)
  site : Ev (t.site = d.plant t.toRun t.cmd)
  read : Ev (t.read = y)
  air : Ev t.OnAir
  close : d.base.Close t.toConsole
  delta : ‖t.delta‖ ≺₀ 1
  z : ‖t.z‖ ≺₀ 1

end Desk

class DeskService where
  Works {θ : Turf} : Desk θ → Prop

namespace Desk

export DeskService (Works)
end Desk

class DeskAPI [DeskService] [Cusp.Engine] : Prop where
  legal {θ : Turf} {d : Desk θ} : d.Works → d.recipe.Legal d.base d.n
  seed {θ : Turf} {d : Desk θ} : d.Works → d.recipe.seed = d.base.input
  cold {θ : Turf} {d : Desk θ} : d.Works → d.base.Cold
  air {θ : Turf} {d : Desk θ} : d.Works → d.base.OnAir
  play {θ : Turf} {d : Desk θ} {x : Hy Feed} {y : Hy (Volts d.B)} :
    d.Works → d.Variant x → ‖y‖ ≺₀ 1 → d.Flow x y (d.deck.play x y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
