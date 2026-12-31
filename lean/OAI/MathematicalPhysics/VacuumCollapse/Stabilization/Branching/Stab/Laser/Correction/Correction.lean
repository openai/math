module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Round
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.SolverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.Credit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiEntry
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.PickAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.Field
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction

open scoped Names

open_stabilization_methods

/-!
# Correction of a laser arc

Here we package one stage of correction, with a polynomial
surjectivity test supplied on the approximate arc, giving
an exact arc with control of first derivatives of the change.
See Hm4. The correction is after locking detuning but before
locking allocator outputs. This file gives neither nil columns
nor spectral claims at the corrected arc; those are separate
arguments.

Also see the game (`Laser.Contest`) used for this correction.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable [Keys] [Cusp.Engine] [Tracks] {e : Cal.Env}

local notation "Field" => Ground (Ten ℝ)

structure Local {θ : Turf} (τ : Take θ) (r : Gear.Rack)
    (k : Hy Cord) (p : Hy Props) (b : Hy (Band θ)) : Prop where
  playing : Ev ((b.take τ).Playing b.source)
  calibrated : Ev ((b.take τ).tune r = 0)
  approach : MR.Approach 100 r.keep uf (fun _ => b.u) τ.u
  aiming : Frame.Aim pulse.poly τ.P (θ.xt / 11) τ.u τ.rates τ.frame
    b.u (b.take τ).rates (b.take τ).frame
  close : ‖(b.take τ).frame 0 - τ.frame 0‖ ≺₀ 1
  credit : Solar.Credit pulse τ b.u r p
  powered : Powered (b.take τ) r k

structure Contest (τ : Take e.θ) (r : Gear.Rack) (R : ℝ) (k : Hy Cord)
    (p : Hy Props) (a : Arc e (Band e.θ)) : Prop where
  base : τ.Live ⊤
  off : τ.k = 0
  meters : MR.Licensed r τ.u
  columns (d : r.nodes → ℝ) :
    ∃ v : Field, Phi.Canon v ∧ Function.Periodic v τ.P ∧
      (Ground.Iso (e.θ.pct 80) univ).mem v ∧ τ.dtune r v = d
  pos : 0 < R
  chord : Chord e.θ R k
  house : Round.House τ R a 5
  point (x : Hy (Cue e)) (hx : Ev (‖x‖ < 5)) : Local τ r k p (a.fn x)

structure Win (τ : Take e.θ) (r : Gear.Rack) (R : ℝ) (a c : Arc e (Band e.θ)) : Prop where
  jets_u : Ev (Jets (Ground.Iso (e.θ.S - 100) univ) (Metric.ball 0 5)
    (fun x => (c.fn x).u) (fun x v => (c.vel x v).u))
  jets_slots : Ev (Jets (Gauge.ofNorm.cube e.θ.pitch univ) (Metric.ball 0 5)
    (fun x => (c.fn x).slots) (fun x v => (c.vel x v).slots))
  jets_page : Ev (Jets (Page.gauge (fret e.θ)) (Metric.ball 0 5)
    (fun x => (c.fn x).page) (fun x v => (c.vel x v).page))
  continuous : Ev (∀ x, ‖x‖ < 5 →
    (Take.brightness e.θ).Tendsto (fun y => ((c.fn y).take τ).image)
      (nhds x) (((c.fn x).take τ).image))
  plays : Ev (∀ x, ‖x‖ < 5 →
    ((c.fn x).take τ).On ∧ (c.fn x).source = 0 ∧ ((c.fn x).take τ).tune r = 0 ∧
    Function.support (c.fn x).page ⊆ Page.box (R + 1))
  loop : Ev (∀ x, ‖x‖ < 5 → ∀ v,
    ((c.fn x).take τ).Loop (c.vel x v).tape (c.vel x v).song ∧
    (c.vel x v).source = 0 ∧ Function.support (c.vel x v).page ⊆ Page.box (R + 1))
  exact_at : Ev (∀ x, ‖x‖ < 5 → (a.fn x).source = 0 → c.fn x = a.fn x)
  like (x : Hy (Cue e)) (hx : Ev (‖x‖ < 5)) : Cusp.Like univ ((c.fn x).take τ).tip τ.tip
  difference (x : Hy (Cue e)) (hx : Ev (‖x‖ < 5)) :
    ((c.fn x).take τ).image - ((a.fn x).take τ).image ≺₀g[pulse.poly, Take.brightness e.θ] 1 ∧
    (c.fn x).page - (a.fn x).page ≺₀g[pulse.poly, Page.gauge (fret e.θ)] 1
  change_vel (x : Hy (Cue e)) (hx : Ev (‖x‖ < 5)) (v : Hy (Cue e)) (hv : ‖v‖ ≲ 1) :
    (c.vel x v).u - (a.vel x v).u ≺₀g[pulse.poly, Ground.Iso (e.θ.S - 100) univ] 1 ∧
    (c.vel x v).slots - (a.vel x v).slots ≺₀g[pulse.poly, Gauge.ofNorm.cube e.θ.pitch univ] 1 ∧
    (c.vel x v).page - (a.vel x v).page ≺₀g[pulse.poly, Page.gauge (fret e.θ)] 1

class API : Prop where
  correct {e : Cal.Env} {τ : Take e.θ} {r : Gear.Rack} {R : ℝ}
    {k : Hy Cord} {p : Hy Props} {a : Arc e (Band e.θ)} :
    Contest τ r R k p a → ∃ c, Win τ r R a c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction
