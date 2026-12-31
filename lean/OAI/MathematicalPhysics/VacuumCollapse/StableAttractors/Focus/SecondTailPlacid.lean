module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPulseBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trim -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Regular trim for a placid logbook

Before finishing an evaluation we need exact alignment and voice equations
on an axis plot, without changing the series there. We work with the
canonical regular parts of all coefficients; we trim **after** evaluation,
keeping spatial pose fixed. Here we study the bare metric correction
before localization to a small collar. See `Settle`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

public section
noncomputable section

open Tail Veil ER Aug Set Filter Topology
open scoped Accelerate

variable {c : Source.Config}

namespace Chord
/-- Trim a regular chord to enforce velocity: use `Cfg.trim` on metric
and frame for strong alignment, and refresh the retarded voice slots.
Express in pulled metric components here. -/
def trim (j : Job c) (q : Chord c) : Chord c := /-impl-/
  let p := q.play j
  let r := j.root.v
  let x : Wedge.Cfg c := (fun t => (q.slots t).1, p.G)
  let d := (x.correction r).rem
  let bump : TenF := fun y => pack (Mat.pull (unpack (d y)) (jac p.phi y))
  (q.metric + bump, (x.trim r).slots r p.par.base, q.profile)
end Chord

@[expose] section
namespace Scroll
variable (s : Scroll c) (j : Job c) (e : ℝ × ℝ)

/-- Plot with regular metric, using canonical extension of each
coefficient from the core. -/
def floor : Chord c :=
  (Book.eval e (fun t => regPart j.D (s.metric t)), (s.plot e).2)

/-- Trimmed regular plot. -/
def flat : Chord c := (s.floor j e).trim j

/-- Regular metric correction. -/
def bump : TenF := (s.flat j e).metric - (s.floor j e).metric

/-- Slow cusp remainder: gap between corrected slow metric
(plot + bump) and trimmed regular metric + cusp. -/
def gap : TenF := (s.plot e).metric - (s.floor j e).metric - (s.flat j e).cusp j

/-- Base analogue. -/
def baseGap : TenF :=
  j.base.pull - (j.chord.under j).metric - (j.chord.under j).cusp j

variable (v : Job.Venue j) (K : Scale) (pin : Bool) (s : ℋ (Scroll c))
local notation "k" => K.val
local notation "e(" y ")" => (a k, y)
local notation "d(" y ")" => s.flat j e(y)
local notation "p(" y ")" => Chord.play d(y) j
local notation "dr" => j.drift k

/-- Input: through all *standard* ticks we have trench, and through
emission order the primal chords are even quiet (except degree 0). -/
structure Placid : Prop where
  packed : Packed v K s
  rhythm : Ev (Rhythm v pin s)
  trench (z : Tick) : Trench j K.g univ s.toLogbook z
  quiet (z : Tick) (_ : z ≤ ⟨j.order, false⟩) (_ : z ≠ 0) : Ev (s.chord z = 0)

/-- Output: properties after evaluation of the scale parameter at `a k`.
In particular:

* velocity equation exact (germ through variation parameter `y = 0`);
* drift bounds on slots and regular metric: deviations from base at
  `y = 0` cost `dr` (scale power at next order);
* trim changes cost *any* power of `k`, even through one y-derivative;
* on the arena control `gap` at remainder order, plus an extra term costing
  any power of `k` but at leading tail order (Taylor relations enforced
  only through standard ticks). -/
structure Settled : Prop where
  path : Pulse.Path j K s (s.flat j)
  velocity (t : ℋ ℝ) :
    Ev (∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
      (p(z.1).slots z.2).pose.Valid ∧ Temporal (unpack (p(z.1).g (p(z.1).ray z.2))) ∧
      HasDerivAt p(z.1).slots (p(z.1).velocity z.2) z.2)
  profile (y : ℋ ℝ) : Ev (d(y).profile = (s.plot e(y)).profile)
  pose (y : ℋ ℝ) : Ev (∀ t, (d(y).slots t).pose = ((s.plot e(y)).slots t).pose)
  periodic : Ev ((d(0)).Periodic j ∧ Cyl.Periodic (s.bump j e(0)) j.root.L)
  past : pin = true → Ev (∀ᶠ y in 𝓝 (0 : ℝ),
    (∀ t < 0, d(y).slots t = d(0).slots t) ∧
    ∀ x : Pt, x 0 < 0 → d(y).metric x = d(0).metric x ∧
      s.bump j e(y) x = s.bump j e(0) x)
  smooth : Ev (COn ⊤ d(0).slots univ)
  metric (x : ℋ Pt) :
    K.g.Sym ⊤ (fun z => d(z.1).metric z.2) (0, x) 1 1
  slots (t : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => d(z.1).slots z.2) (0, t) 1 1
  metric_drift (x : ℋ Pt) :
    K.g.Sym ⊤ (d(0).metric - (j.chord.under j).metric) x 1 dr
  slot_drift (t : ℋ ℝ) :
    K.g.Sym ⊤ (d(0).slots - j.base.slots) t 1 dr
  slot_change (t : ℋ ℝ) (N : ℝ) :
    K.g.Sym ⊤ (fun z => d(z.1).slots z.2 - (s.plot e(z.1)).slots z.2)
      (0, t) 1 (k ^ N) (Mask.limit 1).left
  change (x : ℋ Pt) (N : ℝ) :
    K.g.Sym ⊤ (fun z => s.bump j e(z.1) z.2) (0, x) 1 (k ^ N) (Mask.limit 1).left
  track (t : ℋ ℝ) :
    Cv (tape 1 p(0).g (p(0).ray t) -
      tape 1 j.base.g (j.base.ray t)) 0 ∧
    Cv (tape 1 p(0).par.base.data (p(0).ray t) -
      tape 1 j.base.par.base.data (j.base.ray t)) 0
  split : WSmooth K.g j.D univ (fun _ => dr) j.m
    ((s.plot e(0)).metric - j.base.pull)
  ring (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ ((s.plot e(0)).metric - (s.floor j e(0)).metric) x (j.cost x) (j.ρ x ^ j.m)
  under : Ev (∀ y, EqOn (s.plot e(y)).metric (s.floor j e(y)).metric (j.D.core ∩ j.D.punct))
  base_gap (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) :
    ordinary.Sym ⊤ (baseGap j) x (j.cost x) (j.ρ x ^ order c)
  gap (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) (N : ℝ) :
    K.g.Sym ⊤ (fun z => s.gap j e(z.1) z.2) (0, x) (Sum.elim 1 (j.cost x))
      (j.ρ x ^ order c + k ^ N * j.ρ x ^ j.m) (Mask.limit 1).left
  gap_drift (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) (N : ℝ) :
    K.g.Sym ⊤ (s.gap j e(0) - baseGap j) x (j.cost x)
      (dr * j.ρ x ^ order c + k ^ N * j.ρ x ^ j.m)
  silent (_ : Ev (∀ z, z ≠ 0 → s.chord z = 0)) :
    Ev (∀ y, d(y) = j.chord.under j ∧ s.bump j e(y) = 0)

end Scroll
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
