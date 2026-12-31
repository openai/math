module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Scroll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe.SecondConicProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# Finishing a mock evaluation at the source

Our [V] H6-type step at the end of the focused construction (K).
Statements in `Tail.Finish`.

Input: a `Prepared` (in particular already baked) mock plot, with
trench and incoming amplitude conditions on standard coefficients.
We finish it by trimming the velocity, installing the precise cusp,
and pruning a higher remainder on a slowly negligible final piece of
the tail. Metric changes are negligible. Extend to solutions (up to
a high-quality forcing) with global regularity to high orders.
See `ApproxOK` (primal), `ApproxLin` (linearized), `Probe.Good`.

* `finish`: single mock (Train).
* `batch`: internal family, including compatibility of profiles
  modulo negligible (Carve).
* `probe`: around a quiet primal; actually keep the primal play!
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Mock

set_option autoImplicit false

public section
noncomputable section

open Set Aug Tail ER Veil Wedge

variable {c : Source.Config} {j : Job c} (v : j.Venue) (K : Scale)
local notation "k" => K.val

@[expose] section

/-- Extra conditions on a mock. Primal jobs take `pin := true`, target
`Target.zero`; we can come back with other mocks to realize pinning
targets around this primal. -/
structure Prepared (pin : Bool) (u : ℋ (Harp j)) (r : ℋ Target)
    (m : ℋ (Mock c)) : Prop extends Basic v K pin m where
  baked : Baked j K r m
  trench (z : Tick) : Trench j K.g univ m.scroll.toLogbook z
  inc (t : Tone) :
    v.IncAmp K.g univ ⟨j.order, !pin⟩ u m.scroll.toLogbook t (m.scroll.A t)
  quiet (z : Tick) (_ : z ≤ ⟨j.order, false⟩) (_ : z ≠ 0) : Ev (m.scroll.chord z = 0)
  carve : j.order ≠ 1 → Ev (∀ z : Tick, z ≠ 0 → m.scroll.profile z = 0)

/-- Effective slow metric on exterior (also defined near nodes). -/
def enhanced (m : Mock c) (k' : ℝ) (p : Play c) : TenF :=
  (m.scroll.plot (a k', 0)).metric + (p.pull - m.metric 0)

/-- Exterior image with omitted fast component. -/
def faint (m : Mock c) (k' : ℝ) (p : Play c) : Image :=
  ⟨m.enhanced k' p, m.scroll.phi (a k', 0), 0⟩

/-- Primal finish (includes availability of pin finish). -/
structure Done (u : ℋ (Harp j)) (m : ℋ (Mock c)) (p : ℋ (Play c)) : Prop where
  approx : ApproxOK K j.base j.box p
  pins (r : ℋ Target) (_ : Admissible j K r) (m' : ℋ (Mock c)) (_ : Ev (m'.primal = m.primal))
      (_ : Prepared v K true u r m') : ∃ x, ApproxLin K p (r.force p) x
  slots (t : ℋ ℝ) : K.g.Sym ⊤ (p.slots - j.base.slots) t 1 (j.drift k)
  slot_change (t : ℋ ℝ) (d : ℝ) :
    K.g.Sym ⊤ (p.slots - (m.play j k 0).slots) t 1 (k^d)
  frozen : Ev (p.frozen = (m.play j k 0).frozen)
  ice : Ev (p.ice = (m.play j k 0).ice)
  cores : Ev (EqOn p.pull (m.metric 0) v.cores)
  change (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) (d : ℝ) :
    K.g.Sym ⊤ (p.pull - m.metric 0) x (j.cost x) (k^d)
  split : WSmooth K.g j.D univ (fun _ => j.drift k) j.m (m.enhanced k p - j.base.pull)
  eik (x : ℋ Pt) (_ : j.Optic x) (_ : K.Negl (j.ρ x)) (d : ℝ) :
    K.g.Sym ⊤ (m.faint k p).eik x (j.cost x) (k^d / j.ρ x)
  upper : ∃ w < j.D.upper, ∃ d > 0, ∀ x : ℋ Pt,
    Ev (x ∈ j.arena ∧ ‖j.D.rel x‖ ≤ d ∧
       j.D.v x ∈ Icc (barrier j.D.b w (j.D.θ x)) (j.D.hi (j.D.θ x))) →
    K.g.Sym ↑(c.r + 950) (p.pull - j.base.pull) x 1 (j.drift k)
  support : j.order ≠ 1 →
    Ev (tsupport (p.profile - j.base.profile) ⊆ ⋃ i, v.patch i (32 * j.w))
  msg (x : ℋ (X 3)) : j.order ≠ 1 →
    K.g.Sym ⊤ (p.profile - j.base.profile) x (fun _ => k) (a k ^ j.order)

/-- Consistency of a pair for Carve. -/
def Consistent (u u' : ℋ (Harp j)) (m m' : ℋ (Mock c)) (p p' : ℋ (Play c)) : Prop :=
  (∀ (i : j.Id) (h : ℤ) (x : ℋ Pt), Ev (Label x) → K.Negl (u i h x - u' i h x)) →
  (∀ x : ℋ Pt, Ev (x ∈ v.exterior) →
    K.Negl (m.scroll.phi (a k, 0) x - m'.scroll.phi (a k, 0) x)) →
  ∀ x : ℋ (X 3), K.Negl (p.profile x - p'.profile x)

/-- Target aligned derivative for a probe. -/
def readback (m : Mock c) (k' : ℝ) : TenF :=
  (k' / (2*a k')) • fun x => deriv (fun y => m.metric y x) 0

/-- Hypotheses in probe mode: quiet scroll chords, readback controlled with
weight m and negligible in dark regions. Finish will preserve these. -/
structure Quiet (b : ℝ) (u : ℋ (Harp j)) (m : ℋ (Mock c)) : Prop
    extends Prepared v K false u Target.zero m where
  primal_metric : Ev (EqOn (m.metric 0) j.base.pull j.arena)
  only (z : ℋ Tick) (_ : Ev (z ≠ 0)) : Ev (m.scroll.chord z = 0)
  cost (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ (m.readback k) x (k • j.cost x) (k ^ 5 * j.ρ x ^ j.m)
  dark (e : ℝ) (_ : b < e) (x : ℋ Pt) (_ : Ev (x ∈ j.arena ∧ x ∉ j.tubes e))
      (_ : Job.Away (j.vertices b) x) (d : ℝ) :
    K.g.Sym ⊤ (m.readback k) x (j.cost x) (k ^ d * j.ρ x ^ j.m)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Mock
