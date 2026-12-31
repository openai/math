module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf

/-!
# Producing the ticket factory

Data and filter conventions for going from a station solver to the actual
tickets as in Vp, but using a *single* good approximation as advice
throughout.

`Press`: desk at a generic station, producing tickets by running the same
solver with simple recipes. Two limits: making the approximation better
and better and taking small requests; or keeping a sufficiently good fixed
recipe and taking small requests. The `Studio` and `Master` classes exhibit
the actual tickets in terms of such a press.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false

noncomputable section

open Filter

/-- Change `α 0` only. -/
def redial (r : Frame.Rates) (a : ℝ) : Frame.Rates :=
  (r.κ, ![r.κ * a, r.b 1], r.ω)

namespace Req

def target (q : Req) : Meter → ℝ
  | .pin => q.pin
  | _ => 0

structure Tight (Λ P a ε : ℝ) (q : Req) : Prop where
  ok : q.ok Λ P
  h : |q.h| < ε
  alpha1 : |q.alpha1 - a| < ε
  pin : |q.pin| < ε
  tilt (i) : |q.tilt i| < ε

/-- Filter of small requests. -/
def small (Λ P a : ℝ) : Filter Req :=
  ⨅ n : ℕ, principal {q | q.Tight Λ P a (n + 1 : ℝ)⁻¹}

variable (Λ P a : ℝ)

instance : (small Λ P a).IsCountablyGenerated := by unfold small; infer_instance

theorem pure_le_small : pure (base a) ≤ small Λ P a := by
  refine le_iInf fun n => le_principal_iff.mpr ?_
  refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, fun _ => ?_⟩ <;>
    simp only [base, sub_self, Pi.zero_apply, abs_zero] <;> positivity

end Req

/-- Tickets and their generic station. -/
structure Press (θ : Turf) where
  desk : Desk θ
  series : ℕ → Recipe
  deriving Inhabited

namespace Press

variable {θ : Turf} (p : Press θ)

abbrev base := p.desk.base

def alpha : ℝ := p.base.rates.α 0

def center : Req := Req.base p.alpha

/-- Taking small requests (fixed hardware). -/
def pulse : Filter Req := Req.small θ.Λ p.base.P p.alpha

/-- Approaching generic. -/
def roll : Filter (ℕ × Req) := atTop ×ˢ p.pulse

instance : p.pulse.IsCountablyGenerated := by unfold pulse; infer_instance
instance : p.roll.IsCountablyGenerated := by unfold roll; infer_instance

theorem pure_le_pulse : pure p.center ≤ p.pulse := Req.pure_le_small ..

def feed (n : ℕ) (q : Req) : Feed where
  west := p.base.setup
  east := p.base.east
  rates := redial p.base.rates q.alpha1
  k := q.h ^ (-Param.bStar)
  slip := q.slip
  tilt := q.tilt
  recipe := p.series n

def target (q : Req) : Volts p.desk.B :=
  fun i => q.target i

def shot (n : ℕ) (q : Req) : Shot θ p.desk.n p.desk.B :=
  p.desk.deck.play (p.feed n q) (p.target q)

def ticket (n : ℕ) (q : Req) : Console θ :=
  (p.shot n q).toConsole

end Press

open Ultra

class Studio where
  machine : Hy (∀ θ : Turf, Press θ)
  issue : Hy ℕ

/-- The ticket-producing press. `machine` is just for ragged types: the press
itself is specified only at the actual turf. -/
abbrev press [Studio] [UIdx] : Press Param.turf := Studio.machine Param.turf

variable [Studio] [Cal.Device] [Cal.Program] [Bench] [Scope] [Venue] [Display] [Stock]

class Master : Prop where
  std_turf : Std Param.YY Param.turf
  std_machine : Std Param.YY Studio.machine
  std_issue : Std Param.TicketLvl Studio.issue
  vast : NearAt Param.YY atTop Studio.issue
  generic : Ev (view generic Param.turf = press.base)
  factory : Ev (∀ q, view (factory q) Param.turf = press.ticket Studio.issue q)
  period : Ev (press.base.P = Cal.Device.fw.P * Real.log 2)
  center : Ev (press.center = baseReq)
  tiny {q : Hy Req} : IsTiny q → NearAt Param.YY press.roll (Studio.issue, q)
  late {q : Hy Req} : IsLate q → NearAt Param.TicketLvl press.pulse q

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
