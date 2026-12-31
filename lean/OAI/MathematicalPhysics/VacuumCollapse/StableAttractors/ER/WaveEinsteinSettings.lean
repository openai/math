module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation

/-!
# Channels and settings (V E1, EBoard.V)

Settings store one block's channels, including optional scale feedback.
Scale actuators are stored as their primitives (contribution to log scale).
A fixed offset can instead be included in the prescribed part of the log scale.

We also provide the law with channels repeated at period P. This is for
Λ=0 with the other settings periodic (up to an additive constant in ℓ).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open MeasureTheory

structure Channel (ι : Type) (E : Type) where
  sensor : X 4 → ι → ℝ
  act : X 4 → E

/-- Unrestricted settings. `ell` is the prescribed part of log scale.
`Lambda` is the cosmological constant in its units. -/
structure Settings where
  ell : ScalF
  Lambda : ℝ
  conn : X 4 → Four (Ten ℝ)
  T : VecF
  b : VecF
  f : TenF
  gauge : List (Channel IdS (X 4))
  constraint : List (Channel (Fin 4) (Ten ℝ))
  cap : List (Channel IdS (Ten ℝ))
  scale : List (Channel IdS ℝ)

variable {ι E : Type}

/-- Reading: spacetime integral testing the components directly, without any
metric pairing (in particular no doubling of off-diagonals for `IdS`). -/
def Channel.read [Fintype ι] (c : Channel ι E) (u : X 4 → ι → ℝ) : ℝ :=
  ∫ x, ∑ i, c.sensor x i * u x i

/-- Channel outputs. -/
def response [Fintype ι] [AddCommMonoid E] [SMul ℝ E]
    (cs : List (Channel ι E)) (u : X 4 → ι → ℝ) :=
  (cs.map fun c => c.read u • c.act).sum

def Channel.onAct {F : Type} (f : (X 4 → E) → X 4 → F)
    (c : Channel ι E) : Channel ι F :=
  ⟨c.sensor, f c.act⟩

namespace Settings
variable (s : Settings)

def base : Frozen where
  a x := Raw.aux (grad4 s.ell x) (s.conn x) (s.T x) (s.b x)
  lam x := s.Lambda * Real.exp (2 * s.ell x)
  f := s.f

/-- Gauge channels together with gradient of scale channels,
expressed in auxiliary slots. -/
def auxCh : List (Channel IdS (Aux ℝ)) :=
  s.gauge.map (Channel.onAct fun r x => Raw.aux 0 0 0 (r x)) ++
  s.scale.map (Channel.onAct fun r x => Raw.aux (grad4 r x) 0 0 0)

/-- Law for one block. -/
def law : Law where
  base := s.base
  ia := response s.auxCh
  ilog := response s.scale
  ic := response s.constraint
  cap := response s.cap

/-- Actual log scale. -/
def actual (g : TenF) : ScalF :=
  s.ell + response s.scale g

end Settings

/-- Shift field: time x ↦ x + τ. -/
def shift (τ : ℝ) (f : X 4 → E) (x : X 4) : E :=
  f (x + X.cons τ 0)

def shiftBlock (t P : ℝ) (x : X 4) : ℝ :=
  (⌊(x 0 - t) / P⌋ : ℤ) * P

/-- Repeat channels of the interval `[t,t+P)`. -/
def responseRep [Fintype ι] [AddCommMonoid E] [SMul ℝ E]
    (t P : ℝ) (cs : List (Channel ι E)) (u : X 4 → ι → ℝ) (x : X 4) :=
  let τ := shiftBlock t P x
  shift (-τ) (response cs (shift τ u)) x

/-- Repeated law. Use at Λ=0. There is no need for bookkeeping
of accumulated scale multiplier here: the `ilog` slot can be zero,
as `base.lam` is zero anyway. The gradient feedback remains. -/
def Settings.repeated (s : Settings) (t P : ℝ) : Law where
  base := s.base
  ia := responseRep t P s.auxCh
  ilog := 0
  ic := responseRep t P s.constraint
  cap := responseRep t P s.cap

/-! ## Support and regularity -/

section Channel
variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity and support conditions relative to a region W;
a sensor-actuator time gap of at least d. -/
structure Channel.Good (c : Channel ι E) (k : ℕ∞) (W : Set (X 4)) (d : ℝ) : Prop where
  sensorCD : ContDiff ℝ k c.sensor
  actCD : ContDiff ℝ k c.act
  sensorCompact : HasCompactSupport c.sensor
  actCompact : HasCompactSupport c.act
  sensorSupp : tsupport c.sensor ⊆ W
  actSupp : tsupport c.act ⊆ W
  delay : ∀ x ∈ tsupport c.sensor, ∀ y ∈ tsupport c.act, x 0 + d ≤ y 0

end Channel

/-- Scale actuator needn't be spatially localized. Its gradient should
vanish near and beyond block endpoints (specified separately). -/
structure Channel.GoodScale (c : Channel IdS ℝ) (k : ℕ∞) (W : Set (X 4)) (d : ℝ) :
    Prop where
  sensorCD : ContDiff ℝ k c.sensor
  actCD : ContDiff ℝ (↑(k + 1 : ℕ∞)) c.act
  sensorCompact : HasCompactSupport c.sensor
  sensorSupp : tsupport c.sensor ⊆ W
  delay : ∀ x ∈ tsupport c.sensor, ∀ y ∈ tsupport c.act, x 0 + d ≤ y 0

namespace Settings

structure RegBase (s : Settings) (k : ℕ∞) (D : Set (X 4)) : Prop where
  ell : COn (k+1) s.ell D
  conn : COn k s.conn D
  T : COn k s.T D
  b : COn k s.b D
  f : COn k s.f D

structure Channels (s : Settings) (k : ℕ∞) (W : Set (X 4)) (d : ℝ) : Prop where
  gauge : ∀ c ∈ s.gauge, c.Good k W d
  constraint : ∀ c ∈ s.constraint, c.Good k W d
  cap : ∀ c ∈ s.cap, c.Good k W d
  scale : ∀ c ∈ s.scale, c.GoodScale k W d

/-- Scale actuators vanish until some distance into the block and
are constant from some distance before the end. -/
def ScaleEnds (s : Settings) (t₁ t₂ : ℝ) : Prop :=
  ∀ c ∈ s.scale, ∃ δ > 0, (∀ x : X 4, x 0 ≤ t₁ + δ → c.act x = 0) ∧
    ∃ a : ℝ, ∀ x : X 4, t₂ - δ ≤ x 0 → c.act x = a

end Settings

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
