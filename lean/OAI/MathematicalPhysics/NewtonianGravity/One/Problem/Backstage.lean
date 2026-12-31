module

public import OAI.MathematicalPhysics.NewtonianGravity.One.WorkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Column
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.FarRule
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Range
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Forecast

/-!
# Encounter panel guarantees

Interface for the actual choices of pose, assignment of access through the
isolated systems, settings, and flight-paired references (Paper I §§ZB–C).

`ScreenOK` gives prediction of the panels, including dependence on dither.
Here we specify their geometric properties and the ability to identify
which access is being used. As the accesses and polarity do not depend
on dither, this uses only having heard the schedule.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem

open Three (Knobs)
open Two.Final (Access)
open NC Filter

/-- Margin from matching. -/
def tipMargin (P : Problem) (k : Knobs) : ℝ :=
  select fun d => 0 < d ∧ (P.atlas k).Playable (P.rig k) d ∧
    ∀ᶠ w in Predict.songs (P.theme k) (P.atlas k).J, (P.atlas k).Plays (P.rig k) w d

variable {P : Problem}

/-- Which hyperbolic access is used. -/
def Query.access (q : P.Query) (s : Side) : Access P.D.d :=
  (P.atlas q.k).access q.song q.i s

@[expose] section

namespace Query

variable (q : P.Query)

/-- Discrete payload available from the setting. -/
def tag : ℕ :=
  code (q.song.msg q.i.natAbs, q.x.c, q.i, q.x.seed, q.site, code (q.flip, q.order))

/-- Triple spin in units of circular binary action. -/
def ratio (s : Side) :=
  q.spin / P.t.circ P.m q.site q.y 0 (q.vel s)

/-- Limiting orbital data at one end. -/
def rays (p : Panel P.D) (s : Side) :=
  (p.tip s).rays q.sign (q.ratio s)

/-- These properties hold at every query and panel in a good run. -/
structure Performs (p : Panel P.D) : Prop where
  margin : 0 < P.tipMargin q.k
  tag : p.setting.head.tag = q.tag
  prog : p.setting.head.prog = q.x.prog
  config : q.inst.Configured q.setup q.k q.n p.setting
  cert (s) : Match.Certified (Train.split q.site) (P.farRule q.k) s
    q.inst.toTerminalSite (q.access s)
  axis (s) : (q.access s).Axis q.inst.plant (p.setting.head.axis (q.access s).out)
  yaw : ∃ j : ℤ,
    |(p.tip .future).level - (p.tip .past).level -
      2 * Real.pi * (p.setting.turns q.k q.n + j)| ≤ 20 * q.L ^ (-q.k.A)
  bound (s) : ‖p.tip s‖ ≤ q.L ^ (0.005 * q.k.A)
  column (s) : Match.OnColumn q.inst.toTerminalSite (q.access s) q.n
    (q.inst.rule.full q.n p.setting) (p.tip s)
  size (s) : q.ratio s ∈ Set.Icc (P.tipMargin q.k) (P.tipMargin q.k)⁻¹
  hit (s) : Match.Hit (P.tipMargin q.k) (p.tip s) q.sign (q.ratio s)
    (P.t.speed P.m q.site q.y 0 (q.vel s)) (Train.ray q.site (s.time 1) (q.vel s))
  pole : ‖(p.tip .future).pole - (p.tip .past).pole‖ ≤ q.L⁻¹

end Query

/-- Reference guarantees for the actual choices. -/
structure Backstage (P : Problem) : Prop where
  perform : ∀ᶠ q in P.queries, ∀ p ∈ Set.range q.panel, q.Performs p
  shape : ∀ᶠ q in P.queries, ∀ ζ,
    (q.rays (q.panel ζ) .future).2 = (q.next.rays (q.next.panel ζ) .past).2
  freeze (s) {p q : P.Query} : p.k = q.k → p.index s = q.index s → p.access s = q.access s
  finite (k s) : Set.Finite ((fun q : P.Query => q.index s) '' {q | q.k = k})
  index ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄ (s) :
    Heard S q → Free S fun a => (q a).index s
  flip ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄ :
    Heard S q → Free S fun a => (q a).flip

end
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
