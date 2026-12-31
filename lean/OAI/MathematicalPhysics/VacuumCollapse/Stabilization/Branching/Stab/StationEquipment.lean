module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationWiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Pure
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run.Playable
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Hypotheses for tuning

Station equipped for tuning nearby stations with prescribed outputs.
These are rank hypotheses on *genuine linearized solutions*. See Hc7.

We already use a pure square test: in the inner solve the outer
variables are fixed and we solve the pure problem including the bridge
detunings and any auxiliary pins. Each remaining control (rod) is
prepared to realize an outer reading after such a solve. So after
linearization in the genuine equations, its pure wire coefficients need
no adjustment and it yields the right output.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra

variable {θ : Turf} {n r : ℕ}

def Recipe.spool (c : Recipe) (n : ℕ) (i : Fin n) : Page := c.wires i

def Recipe.jolt (c : Recipe) (r : ℕ) {B : Finset Meter} (z : Volts B) : V r :=
  fun i => c.boost z i

@[simp] theorem Recipe.jolt_zero (c : Recipe) {B : Finset Meter} :
    c.jolt r (0 : Volts B) = 0 := by
  funext i
  simp [jolt]

theorem Recipe.wind_spool (c : Recipe) (n : ℕ) :
    Pure.wind (c.spool n) = c.wind n := by
  apply LinearMap.ext
  intro a
  rw [Pure.wind_apply]
  rfl

def Recipe.Matched [Tracks] (c : Recipe) (s : Console θ) (p : Fin r → Pure.Probe θ n) :
    Prop :=
  ∀ z : Volts s.board, ∃ g v,
    let e := c.blade s.board z
    s.Hit s.cmd e g v ∧
    s.dtune s.cmd.rack g.u = 0 ∧ Pure.pins p (0, g.body) = c.jolt r z ∧
    ∀ i : s.board, s.doutputs g.u v e.2.1 e.2.2 i = z i

variable [Cusp.Engine] [Tracks] [Gear.Climate]

structure Equipped (s : Console θ) (n r : ℕ) (c : Recipe) (plant : Plant θ) : Prop where
  tuned : s.Tuned s.cmd.rack
  cold : s.Cold
  union : s.Union ⊤ θ.pitch
  guard : Ha.Guard θ s.east s.xi s.cap s.v s.P
  wired : ∃ U, s.Wired U
  readings (i : s.board) : s.outputs i = 0
  site : s.site = plant s.toRun s.cmd
  seed : c.seed = s.input
  legal : c.Legal s n
  control : ∃ p : Fin r → Pure.Probe θ n,
    Pure.Square s.toTake s.cmd.rack (c.spool n) p ∧ c.Matched s p

class DeskMaker [DeskService] : Prop where
  make {θ : Turf} {s : Console θ} {n r c plant} :
    Equipped s n r c plant → ∃ deck, Desk.Works ⟨s, n, r, c, plant, deck⟩
  equipped {θ : Turf} {d : Desk θ} :
    d.Works → Equipped d.base d.n d.r d.recipe d.plant

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
