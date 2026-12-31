module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeForward
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity

/-!
# Virtual aligned chart for coupled packets

ECouple.2. Want exact strong alignment for pulse construction even
when prescribing an alignment error in an outer chart. Two tools:

* `Lift` realizes a prescribed error (to **first order**, as needed)
  by corrections to the regular part and angle, not moving the spatial pose.
* `Draft.virtual`: with a tapered correction to the regular part (think:
  taper the actual correction, not the drive that would induce it) and
  tapered changes of settings, compute slots including a new chart.
  Solve **all** the slots by their velocity equations from before turn-on.
  Used around birth, on a long but finite post-start window.
  No evaluation of rough fields at the displaced axis.

As in the forward estimates, this is all about operation on plots. Here the
*anchor* uses the trimmed frame and regular witness; the reference
slots are the ones after trim.

See `virtualFacts`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge ER Cyl

/-- Window length for virtual coordinates. -/
def virtualLength [Epoch] : ℋ ℝ := 4 * p * Real.log K.val / rates.κ

namespace Draft
variable [Epoch] [Cur] (x : Draft) (B : TenF)

/-- Regular part at trim (Eulerian). -/
def piece := x.trimPart B ∘ x.back

/-- Reference trimmed configuration with regular part. -/
def anchor : Cfg cfg := (x.trim.frame, x.trimPart B)

variable (start : ℝ) (b : TenF) (f : Frozen)

/-- Eulerian regular part including the tapered correction. -/
def virtualLab := (x.trimPart B + b) ∘ x.back

/-- RHS for virtual slots relative to reference. -/
def virtualRhs (t : ℝ) (w : Source.Slots cfg) : Source.Slots cfg :=
  let v := x.trim.slots t
  Source.velocity f (x.virtualLab B b) rates t (v + w) -
    Source.velocity (station.law .inner).base (x.piece B) rates t v

/-- Virtual slots: exact past, then solve forward. -/
def virtual (t : ℝ) :=
  x.trim.slots t + Ode.flow (x.virtualRhs B b f) start t 0

end Draft

namespace Spool
open Function Filter Topology

variable [Epoch] (S : Spool) {n : ℕ} (pc : ℋ (ℝ → X n)) (p : ℋ (X n))
    (x : ℋ (X n → Draft)) (B : ℋ (X n → TenF))
    (start : ℋ ℝ) (b : ℋ (X n → TenF)) (f : ℋ (X n → Frozen))

/-- Tiny tapered metric correction `b` (in the reference chart), and new setting
`f` (data changed by a tiny tapered correction, estimated in Eulerian on the tube).
No change at the parameter center nor before `start + 1`. -/
structure Nudge : Prop where
  center : Ev (b p = 0 ∧ f p = (station.law .inner).base)
  past : Ev (∀ q, ∀ y : X 4, y 0 < start + 1 →
    b q y = 0 ∧ (f q).data y = (station.law .inner).base.data y)
  metric (y : ℋ (X 4)) :
    K.g.Sym ⊤ (uncurry b)
      (p, y) (Sum.elim (pc (y 0)) (fun _ => S.R)) (K.val ^ (-0.001 : ℝ))
  setting (y : ℋ (X 4)) (hy : Ev (y ∈ tube 1)) :
    K.g.Sym ⊤ (uncurry fun q => (f q).data - (station.law .inner).base.data)
      (p, y) (Sum.elim (pc (y 0)) (fun _ => S.R)) (K.val ^ (-0.001 : ℝ))

/-- Slot equations as germs on corrected data; estimates at center,
including smallness of slot change. Also smallness of slot and Eulerian-metric
deviations from center (jointly with the plot parameters). -/
structure Virtual : Prop where
  germ : Ev (∀ t ≤ start + virtualLength, ∀ᶠ z in 𝓝 (p, t),
    let q := z.1
    let r := z.2
    let g := (x q).virtualLab (B q) (b q)
    let s := (x q).virtual (B q) start (b q) (f q)
    let A := Source.chart (fun a => (s a).pose)
    Source.Usable cfg.arity (f q) g rates r (s r) ∧
    HasDerivAt s (Source.velocity (f q) g rates r (s r)) r ∧
    skew cfg rates (fun y => pullMetric A (tensor g) (X.cons r y)) = 0 ∧
    (r < start + 1 → s r = (x q).trim.slots r))
  close (t : ℋ ℝ) (ht : Ev (t ≤ start + virtualLength)) : K.g.Sym ⊤
    (uncurry fun q => (x q).virtual (B q) start (b q) (f q) - (x q).trim.slots)
    (p, t) (Sum.elim (pc t) (fun _ => S.R)) (K.val ^ (-0.0005 : ℝ))
  slot_dev (t : ℋ ℝ) (ht : Ev (t ≤ start + virtualLength)) : K.g.Sym ⊤
    (uncurry fun q => (x q).virtual (B q) start (b q) (f q) - (x p).trim.slots)
    (p, t) (Sum.elim (pc t) (fun _ => S.R)) trimOut
  lab_dev (y : ℋ (X 4)) (hz : Ev ((x p).back y ∈ S.slow.zone)) : K.g.Sym ⊤
    (uncurry fun q => (x q).virtualLab (B q) (b q) - (x p).piece (B p))
    (p, y) (Sum.elim (pc (y 0)) (fun _ => S.R)) trimOut

/-- A pose-preserving correction `z` to lift the prescribed error variation `d`.
`act`: on any matching plot (even with different costs), run along a line
through the parameter point, adding `z` at the linear level. The modified
anchor's error then has derivative `d` at zero. -/
structure Lift (w : ℋ (ℝ → ℝ)) (base : ℋ (Cfg cfg))
    (d : ℋ (ℝ → Source.Frame cfg)) (z : ℋ (Cfg cfg)) : Prop where
  pose : Ev (z.pose = 0)
  frame : S.Frame w z.frame
  rem (y : ℋ (X 4)) : K.g.Sym ⊤ z.rem y (fun _ => S.R) (w (y 0))
  act {T : Spool} {m : ℕ} {c : ℋ (ℝ → X m)} {q : ℋ (X m)}
      {u : ℋ (X m → Draft)} {v : ℋ (X m → TenF)} :
    T.Ok → T.Plot c q u v → Ev ((u q).anchor (v q) = base) →
    Ev (∀ t a, HasDerivAt (fun s : ℝ =>
      let r := q + s • a
      Cfg.error ((u r).anchor (v r) + s • z) rates t) (d t) 0)

end Spool

/-- Estimates on virtual alignment and first-order lift. -/
structure VirtualFacts [Epoch] : Prop where
  virtual {S : Spool} {n : ℕ} {pc : ℋ (ℝ → X n)} {p : ℋ (X n)}
      {x : ℋ (X n → Draft)} {B : ℋ (X n → TenF)}
      {start : ℋ ℝ} {b : ℋ (X n → TenF)} {f : ℋ (X n → Frozen)} :
    S.Ok → S.Plot pc p x B → S.Nudge pc p start b f →
    S.Virtual pc p x B start b f
  lift {S : Spool} {w : ℋ (ℝ → ℝ)} {x : ℋ Draft} {B : ℋ TenF}
      {d : ℋ (ℝ → Source.Frame cfg)} :
    S.Ok → S.Tiny (fun _ => trimSmall) (x - still) (B - stillPart) →
    K.g.SoftEnv w → S.Frame w d →
    ∃ z : ℋ (Cfg cfg), S.Lift (fun t => trimOut⁻¹ * w t) (x.anchor B) d z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
