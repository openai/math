module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Approx
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Probe.SecondConicProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Extending a finished plot

Last stage of Tail Finish, comparing with [V] H6.

This only requires a regular plot good enough for extraction, with
all trimming and residual estimates already done. It handles:

* re-extension for high regularity of the cusp-subtracted part;
* exact velocity of the resulting play;
* exact linearized equations for a re-extended response;
* high estimates even through the axis for force and tail.

Plot in a parameter `y` (any normalizations already done).
Two cases:

* pin: Normalize so the derivative of residual is negligible after
  subtracting a target; response trivial in past.
* probe: At base; slots stationary in y.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Graft

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open Tail Aug ER
open scoped Accelerate

public section

variable {c : Source.Config} (j : Job c)

@[expose] section

/-- Acceleration (AL): lab components evaluated at the aligned point. -/
def acc (q : Play c) : TenF :=
  q.law.F q.g ∘ q.phi

/-- Agrees in inputs (except force), and paths on the wedge. -/
structure Copy (q p : Play c) : Prop where
  stage : p.toStage = q.toStage
  rates : p.rates = q.rates
  slots : p.slots = q.slots
  profile : p.profile = q.profile
  metric : EqOn p.G q.G q.D

/-- Wedge periodicity. -/
def Repeats (g : TenF) :=
  ∀ x ∈ j.D.wedge, g (x + X.cons j.root.L 0) = g x

/-- Vanishes in the past on wedge. -/
def Vacates (g : TenF) :=
  ∀ x ∈ j.D.wedge, x 0 < 0 → g x = 0

variable (q : ℝ → Play c) (msg : Source.Profile)

/-- Exact properties, including transfer assumptions.

`transfer` and `wave` are written for all sufficiently regular
copies for convenience (in applications easy to check by locality
and actuator readings on-domain). `W` is the target acceleration
in the *linearized* problem, `e` error after moving to AL.
-/
structure Exact (W : Play c → TenF) (e : TenF) : Prop where
  stage (y : ℝ) : (q y).toStage = j.base.toStage
  rates (y : ℝ) : (q y).rates = j.root.v
  settings : (q 0).Settings
  pose : ∀ t, ((q 0).pose t).Valid
  temporal : ∀ x ∈ j.D.wedge, Temporal (unpack ((q 0).G x))
  field (x : X 4) (_ : x ∈ j.D.wedge) :
    CAt (8 * c.W : ℕ) (fun z => (q z.1).g z.2) (0, (q 0).phi x)
  profile (y : ℝ) : (q y).profile = (q 0).profile + y • msg
  valid : Source.Valid (q 0).profile ∧ tsupport (q 0).profile ⊆ j.box
  message : Source.Valid msg ∧ tsupport msg ⊆ j.box
  slots : COn ⊤ (q 0).slots univ
  velocity (t) :
    ∀ᶠ y in 𝓝 0, HasDerivAt (q y).slots ((q y).velocity t) t
  transfer (p : Play c) (_ : Copy (q 0) p) (_ : p.Reg univ (6 * c.W) p.path) :
    EqOn (acc p) (acc (q 0)) j.D.wedge ∧ p.velocity = (q 0).velocity
  wave (p : Play c) (_ : Copy (q 0) p) (_ : p.Reg univ (6 * c.W) p.path)
      (x : X 4) (_ : x ∈ j.D.wedge) :
    HasDerivAt (fun y => acc (q y) x) (W p (p.phi x) + e x) 0

/-- Variation at y=0. -/
def dot (u : ℝ → TenF) : TenF := fun x => deriv (fun y => u y x) 0

/-- Rhythm assumptions for pinning (msg zero). -/
structure Pins (e : TenF) : Prop where
  slots : Function.Periodic (q 0).slots j.root.L
  cusp : Cyl.Periodic (q 0).cusp j.root.L
  tail : Repeats j (q 0).tail
  acceleration : Repeats j (acc (q 0))
  slot_past (t : ℝ) (_ : t < 0) : ∀ᶠ y in 𝓝 0, (q y).slots t = (q 0).slots t
  cusp_past (x : X 4) (_ : x 0 < 0) : dot (fun y => (q y).cusp) x = 0
  tail_past : Vacates j (dot (fun y => (q y).tail))
  error_past : Vacates j e

/-- Rhythm assumptions for probes. -/
structure Probes (e : TenF) : Prop where
  base : Copy (q 0) j.base
  slots (y : ℝ) : (q y).slots = j.base.slots
  cusp : Cyl.Periodic (dot (fun y => (q y).cusp)) j.root.L
  tail : Repeats j (dot (fun y => (q y).tail))
  error : Repeats j e

variable (K : Scale)

def cuspLow (c : Source.Config) : ℕ := 99 * c.r / 100 + 10000

/-- Very high control of acceleration from interior. Extends by CK. -/
structure Dust (u : ℋ TenF) : Prop where
  cont : Ev (ContinuousOn u j.D.wedge)
  neg (x : ℋ (X 4)) (_ : Ev (x ∈ interior j.D.wedge)) (a : ℝ) :
    K.g.Sym ↑(c.r + 25000) u x 1 (K.val ^ a)

/-- Hypotheses. Quantitative bounds on both primal and variation.

`L.Bd 0 K.val` means `L` faster than `K`:
every fixed power of `K.val` has free cost. This weakens the unit-cost
symbol estimates (intended to yield moderateness for `K`). -/
structure Test (q : ℋ (ℝ → Play c)) (msg : ℋ Source.Profile)
    (W : ℋ (Play c → TenF)) (e : ℋ TenF) : Prop where
  exact : Ev (Exact j q msg W e)
  pose (t : ℋ ℝ) : ordinary.Safe {z | Source.Pose.Valid z} ((q 0).pose t)
  slots (L : Scale) (_ : L.Bd 0 K.val) (t : ℋ ℝ) :
    L.g.Sym ⊤ (fun z => (q z.1).slots z.2) (0, t) 1 1 (Mask.limit 1).left
  cusp (L : Scale) (_ : L.Bd 0 K.val) (x : ℋ (X 4)) :
    L.g.Sym (cuspLow c) (fun z => (q z.1).cusp z.2) (0, x) 1 1 (Mask.limit 1).left
  cusp_uc (x : ℋ (X 4)) (_ : Ev (x ∈ j.arena)) :
    UCAt ⊤ (fun z => (q z.1).cusp z.2) (0, x)
  msg0 (L : Scale) (_ : L.Bd 0 K.val) (y : ℋ (X 3)) :
    L.g.Sym ⊤ (q 0).profile y 1 1
  msg1 (L : Scale) (_ : L.Bd 0 K.val) (y : ℋ (X 3)) :
    L.g.Sym ⊤ msg y 1 1
  tail0 (L : Scale) (_ : L.Bd 0 K.val) :
    WSmooth L.g j.D univ 1 (Tail.order c - 1) (q 0).tail
  tail1 (L : Scale) (_ : L.Bd 0 K.val) :
    WSmooth L.g j.D univ 1 (Tail.order c - 1) (dot (fun y => (q y).tail))
  acceleration : Dust j K (acc (q 0))
  error : Dust j K e

/-- Conclusions for pin. -/
structure PinOutput (q : ℋ (ℝ → Play c)) (W : ℋ (Play c → TenF)) (p : ℋ (Play c)) : Prop where
  copy : Ev (Copy (q 0) p)
  approx : ApproxOK K j.base j.box p
  uc (x : ℋ (X 4)) (_ : Ev (x ∈ j.arena)) : UCAt ⊤ p.G x
  lin : ∃ x, ApproxLin K p (W p) x

/-- Conclusions for probe. -/
structure ProbeOutput (q : ℋ (ℝ → Play c)) (msg : ℋ Source.Profile) (p : ℋ Probe) : Prop where
  msg : Ev (p.profile = msg)
  lin : Ev (j.base.Lin Set.univ p.feed p.run)
  periodic : Ev (Cyl.Periodic p.g j.base.L ∧ Cyl.Periodic p.force j.base.L)
  force : CNeg K (c.r + 18000) p.force
  metric : CMod K (99 * c.r / 100) p.g
  tail : CMod K (c.r + 18000) (j.base.linTail p.feed p.run)
  variation : Ev (EqOn (p.g ∘ j.base.phi) (dot (fun y => (q y).G)) j.D.wedge)
  uc (x : ℋ (X 4)) (_ : Ev (x ∈ j.arena)) : UCAt ⊤ (p.g ∘ j.base.phi) x
  msg_bd (n : ℕ) : CMod K n p.profile

end
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Graft
