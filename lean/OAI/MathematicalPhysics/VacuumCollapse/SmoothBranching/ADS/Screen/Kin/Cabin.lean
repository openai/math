module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinMsg

/-!
# Inner loads and compatibility at the screen

See ADS qscreen.

We keep work and compatibility in screen units (before pulling this inner
region back to lab coordinates). Time T is also in inner units.
The radius-three cylinder carries `Kin.msg`, the load dual to the
kinematic variables; the bulk carries a **contravariant density**.

Compatibility is divergence plus two charges. On-shell and off-shell,
with control potentials or without them, this *one* compatibility is
what the solver can expect from its residual. Crucially its two charges
are pointwise in T, including all the terms for time-dependent
kinematics. Thus even with oscillatory corrections we can cut, freeze
and transport loads or test compatibility to leading order in both
matching faces.

An annulus of fixed width suffices here, also for corrections computed
only in a much thinner disposable collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ext
open scoped Matrix

variable [Zoom]

/-- Fixed annulus, all times. -/
def cabin : Set (KV 4) :=
  {x | AxK.srad x ∈ Set.Icc 3 4}

/-- Layout for both configurations and loads. Pairing is by `work`. -/
abbrev Pair := Inn × (K → Knob)

def ann (T : K) (f : KV 4 → K) : K :=
  ∫ᶻ r in 3..4, r ^ 2 * ∫ᶻ n, f (ktx T (r • n.1)) ∂kArea2

def slab (P : K) (f : KV 4 → K) : K :=
  ∫ᶻ T in 0..P, ann T f

def work (P : K) (F b : Pair) : K :=
  slab P (fun x => EE.pair (F.1 x) (b.1 x)) +
    ∫ᶻ T in 0..P, pair (F.2 T) (b.2 T)

/-- Bare load, without any controls. -/
def bare (p : Pilot) (Λ : K) (c : Pair) : Pair :=
  (EE.Spot.density Λ (EE.Spot.vol c.1) c.1, fun T => msg p c.1 (c.2 T) T)

/-- Differential of the bare load at `c`. -/
def dBare (p : Pilot) (Λ : K) (c h : Pair) : Pair :=
  (EE.Spot.linDensity Λ (EE.Spot.vol c.1) c.1 h.1,
    fun T => dmsg p c.1 h.1 (c.2 T) (h.2 T) T)

/-- Time derivative (componentwise). -/
def dTime (a : K → Knob) (T : K) : Knob :=
  (fun n => difZ (fun t => (a t).1 n) T 1,
    difZ (fun t => (a t).2.1) T 1,
    difZ (fun t => (a t).2.2) T 1)

def lev (b : Knob) : Knob := (0, b.2)
def spinSlot : Knob := (0, 0, 1)

def angular (b : Knob) : Knob :=
  (fun n => difZ (fun y => b.1 (KSph.toSph y)) n.1
    (ksp (AxK.axis (ktx 0 n.1))), 0, 0)

/-- Twice outgoing density flux from the bulk. -/
def flux (G F : Inn) (X : KV 4 → KV 4) (T : K) : K :=
  18 * ∫ᶻ n, (fun x => conormal x ⬝ᵥ F x *ᵥ G x *ᵥ X x) (face T n) ∂kArea2

def timeCharge (c F : Pair) (T : K) : K :=
  flux c.1 F.1 (fun _ => AxK.dt) T + pair (F.2 T) (dTime c.2 T) -
    difZ (fun t => pair (F.2 t) (lev (c.2 t))) T 1

def axisCharge (c F : Pair) (T : K) : K :=
  flux c.1 F.1 AxK.axis T + pair (F.2 T) (angular (c.2 T)) -
    difZ (fun t => (F.2 t).2.2) T 1

structure Compat (c F : Pair) : Prop where
  div : ∀ x ∈ cabin, EE.Spot.divDen c.1 F.1 x = 0
  time : ∀ T, timeCharge c F T = 0
  axis : ∀ T, axisCharge c F T = 0

/-- A gauge field is constrained to be a time translation plus
rotation, with time-dependent rates, at the screen. -/
def gaugeTrace (X : KV 4 → KV 4) (α β : K → K) : Prop :=
  ∀ T n, X (face T n) = α T • AxK.dt + β T • AxK.axis (face T n)

def gaugeKnob (a : K → Knob) (α β : K → K) (T : K) : Knob :=
  α T • dTime a T + β T • angular (a T) +
    difZ α T 1 • lev (a T) + difZ β T 1 • spinSlot

def gauge (c : Pair) (X : KV 4 → KV 4) (α β : K → K) : Pair :=
  (EE.Spot.lieCov X c.1, gaugeKnob c.2 α β)

def Fits (p : Pilot) (c : Pair) : Prop :=
  ∀ T n, gap p c.1 (c.2 T) T n = 0

def dFits (p : Pilot) (c h : Pair) : Prop :=
  ∀ T n, cut n (h.1 (face T n)) = dpin p (c.2 T) (h.2 T) n

def Same (c d : Pair) : Prop :=
  Set.EqOn c.1 d.1 cabin ∧ c.2 = d.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
