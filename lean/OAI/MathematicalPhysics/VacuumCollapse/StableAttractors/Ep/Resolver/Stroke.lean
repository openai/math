module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Ice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeVirtual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHum

/-!
# A stroke of the resolver

Inputs are an affine plot through the tuned uncut configuration:

* a raw draft direction with zero message, and a direction for the
  regular witness;
* small regular and scale corrections;
* per packet, the variation of its message sent to the slow and ribbon
  solvers, and a direct field to include in the burst near that slot.

Objects from a single displaced input (`Stroke`) include
* the regular geometry and acceleration law (+ scale);
* per birth, a **virtual stage** (`stage`) turning on regular and
  scale corrections from a starting depth;
* `spark`: sum the pulse fields for that stage and the varied messages.

So given plot directions (`Strokes`) we'll use `(s.atQ q).spark`, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Wedge Packet

variable [Epoch]

/-- One direction, or the displacement at a point of a plot. -/
abbrev Stroke :=
  (Draft × TenF) × (TenF × (ℤ → ℝ)) × (BID → CMsg) × (BID → CLight)

/-- Two directions. -/
abbrev Strokes := Fin 2 → Stroke

namespace Strokes

/-- Displacement plot. -/
def atQ (s : Strokes) (q : X 2) : Stroke := q 0 • s 0 + q 1 • s 1

end Strokes

namespace Stroke

variable (s : Stroke)

abbrev dx := s.1.1
abbrev dB := s.1.2
abbrev bump := s.2.1.1
abbrev M := s.2.1.2
abbrev sent := s.2.2.1
abbrev extra := s.2.2.2

/-!
`dx` and `dB` displace the draft and its regular witness.
`bump` and `M` are the regular and scale corrections.
`sent` is the change of pulse messages, `extra` the CP extras.
-/

variable [Cur]

def draft := uDraftOn tuned + s.dx
def rawB := uPartOn tuned + s.dB
/-- New regular in moving aligned chart. -/
def regular := s.draft.trimPart s.rawB + s.bump
def labB := s.regular ∘ s.draft.back
def msg := letter + s.sent

def law := lawPlus (station.law .inner) s.M
def cert := s.law.base.F s.labB ∘ s.draft.chart

def reference : Stage :=
  ⟨(station.law .inner).base, s.draft.piece s.rawB, s.draft.trim.slots, 1⟩

/-! ## Virtual stage -/

variable (b : Birth)

def start : ℝ := b.atDepth 1.2

def ramp (t : ℝ) := Real.smoothTransition (t - (start b + 1))

def bumpAt : TenF := fun x => ramp b (x 0) • s.bump x

def settings : Frozen :=
  let f := (station.law .inner).base
  { f with a := fun x => f.a x + ramp b (x 0) • scaleAux s.M x }

def amplitude (t : ℝ) : ℝ :=
  Real.exp (-(∫ r in (start b)..t, ramp b r * scaleZ s.M r))

/-- Virtual stage for one birth, driven prior to the flight. -/
def stage : Stage :=
  { fr := s.settings b
    g := s.draft.virtualLab s.rawB (s.bumpAt b)
    slots := s.draft.virtual s.rawB (start b) (s.bumpAt b) (s.settings b)
    amp := s.amplitude b }

def direct (i : BID) : CLight :=
  s.extra i ∘ (birth i).uncom ∘ (s.stage (birth i)).back

/-- Total burst (to be spliced). Here in the resolver "spark" is the
sum of **fires**, a field, not to be confused with `Ep.spark` (per birth,
acceleration flash). -/
def spark : TenF :=
  fun x => fold fun i => realPair
    ((s.stage (birth i)).fire (birth i) (s.msg i) (s.direct i) x)

end Stroke

/-! ## The basic stage regime -/

/-- Single price as a function of time. -/
abbrev Wage := ℝ → ℝ

/-- Plot price per axis as a function of time. -/
abbrev Pay := ℝ → X 2

/-- Stroke bounds for draft, regular correction and scale. No control
on messages sent per birth required for this part. -/
structure Rig (m : Mode) (w : ℋ Wage) (s : ℋ Stroke) : Prop where
  -- weights positive, do not drop in forward time; tolerate bounded offsets.
  step : K.g.StepEnv w
  near {t r : ℋ ℝ} : ordinary.Dom (t-r) 1 → K.g.Dom (w t) (w r)
  tiny : m.spool.Tiny (fun t => trimSmall * w t) s.dx s.dB
  msg : Ev (s.dx.msg = 0)
  small (x : ℋ (X 4)) :
    K.g.Sym ⊤ s.bump x (fun _ => m.cap) (pay (-0.006) * w (x 0))
  scale (i : ℋ ℤ) :
    K.g.Dom (s.M i) (pay (-0.006) * w (mark i))

def Rigged (m : Mode) (pc : ℋ Pay) (s : ℋ Strokes) : Prop :=
  ∀ j, Rig m (fun t => pc t j) (s j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
