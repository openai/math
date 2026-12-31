module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Strong alignment correction: estimate setup

ESlow.7, [V] H6 (alignment also used in K). We phrase this as
**defect correction**, with size parameter σ which can even be 0,
useful e.g. on a truncated jet (preservation of a lower-order solution).

Axis assumptions only: we only need to control the metric and
setting **tapes** queried at the ray. Whenever the actual fields have
these same tapes, this suffices for the velocity equation.
Estimates on the correction itself hold globally in space.

Test plots at the center, through a parameter mask. We do require
regularity with bounded derivatives uniformly on the past locally
in parameters, to justify operations on retarded integrals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Filter Topology Function ER Cyl

variable {c : Source.Config}

namespace Cfg

/-- Slot curve with given voices. -/
def tune (x : Cfg c) (v : ℝ → Source.Voices c) (t : ℝ) : Source.Slots c :=
  (x.frame t, v t)

/-- Velocity residual. -/
def residual (x : Cfg c) (b : Rates) (f : Frozen) (v : ℝ → Source.Voices c) (t : ℝ) :=
  deriv (x.tune v) t - Source.velocity f x.lab b t (x.tune v t)

/-- Trace used by velocity. -/
abbrev Trace (c : Source.Config) :=
  Source.Slots c × Source.GTape c.arity × Source.DTape c.arity

def trace (x : Cfg c) (f : Frozen) (v : ℝ → Source.Voices c) (t : ℝ) : Trace c :=
  let y := (x.pose t).event t
  (x.tune v t, tape c.arity x.lab y, tape c.arity f.data y)

/-- Open set of safe traces. -/
def arena (c : Source.Config) : Set (Trace c) :=
  {z | z.1.Valid ∧ Temporal (unpack z.2.1.value)}

end Cfg

/-- Setup for retarded operations on plots. Reads are made with these
prices at point `p`, on past through time `endTime`.
`R` time derivative cost; `pc` may vary with time. -/
structure Dial (P ι : Type) where
  G : Gauge
  p : ℋ P
  endTime : ℋ ℝ
  R : ℋ ℝ
  pc : ℋ (ℝ → ι → ℝ)
  mask : Mask ι

namespace Dial

variable {P ι : Type} (d : Dial P ι)

def cost (t : ℋ ℝ) : ℋ (ι ⊕ Unit → ℝ) :=
  Sum.elim (d.pc t) (fun _ => d.R)

def cost4 (t : ℋ ℝ) : ℋ (ι ⊕ Fin 4 → ℝ) :=
  Sum.elim (d.pc t) (fun _ => d.R)

structure Ok : Prop where
  cap : Ev (1 ≤ d.R)
  prices (i : ι) : d.G.SoftEnv (fun t => d.pc t i)

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

/-- Symbol estimates on past, plus past regularity. -/
structure Bd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℋ (P → ℝ → E)) (σ : ℋ ℝ) : Prop where
  past : Ode.UPastReg ⊤ F d.p d.endTime
  sym (t : ℋ ℝ) (ht : Ev (t ≤ d.endTime)) :
    d.G.Sym ⊤ (uncurry F) (d.p, t) (d.cost t) σ d.mask.left

variable (b : Rates) (x : ℋ (P → Cfg c)) (f : ℋ (P → Frozen))
    (v : ℋ (P → ℝ → Source.Voices c))

/-- Trace conditions. `v` is supplied (not necessarily exact). -/
structure Primed : Prop where
  ok : d.Ok
  good : Source.Good c b
  germ : Ev (∀ᶠ q in 𝓝 (d.p, d.endTime), ∀ t ≤ q.2,
    Source.Usable c.arity (f q.1) (x q.1).lab b t ((x q.1).tune (v q.1) t))
  trace : d.Bd (fun p => (x p).trace (f p) (v p)) 1
  safe (t : ℋ ℝ) (ht : Ev (t ≤ d.endTime)) :
    ordinary.Safe (Cfg.arena c) ((x d.p).trace (f d.p) (v d.p) t)
  stable : Ode.UStable d.G ((x d.p).system b (f d.p)) d.endTime

/-- Small slot error. Either σ small enough *after* fixed derivative
losses, or base point slots exact (so trimming won't change base). -/
structure Armed (σ : ℋ ℝ) : Prop extends d.Primed b x f v where
  limit : d.G.Dom (σ * d.R ^ c.W) 1
  residual (t : ℋ ℝ) (ht : Ev (t ≤ d.endTime)) :
    d.G.Sym ⊤ (uncurry fun p => (x p).residual b (f p) (v p))
      (d.p, t) (d.cost t) σ d.mask.left
  tiny : (¬ d.G.Dom (1 : ℋ ℝ) (σ * d.R ^ c.W)) ∨
    Ev (∀ t ≤ d.endTime, (x d.p).residual b (f d.p) (v d.p) t = 0)

/-- After correction: exact slot equation as germs, and the changes
charged to the old defect. Difference estimates on the whole trace.
Metric correction bounds global in space, through all derivatives. -/
structure Trimmed (σ : ℋ ℝ) : Prop where
  primed : d.Primed b (fun p => (x p).trim b) f
    (fun p => ((x p).trim b).voices b (f p))
  germ : Ev (∀ᶠ q in 𝓝 (d.p, d.endTime), ∀ t ≤ q.2,
    let y := (x q.1).trim b
    let s := y.slots b (f q.1)
    HasDerivAt s (Source.velocity (f q.1) y.lab b t (s t)) t)
  change : d.Bd (fun p =>
    ((x p).trim b).trace (f p) (((x p).trim b).voices b (f p)) -
      (x p).trace (f p) (v p)) (σ * d.R ^ c.W)
  correction (z : ℋ (X 4)) (ht : Ev (z 0 ≤ d.endTime)) :
    d.G.Sym ⊤ (uncurry fun p => ((x p).correction b).rem)
      (d.p, z) (d.cost4 (z 0)) (σ * d.R ^ c.W) d.mask.left

end Dial

namespace Cfg

/-- Configuration shift on an open past. -/
structure Shift (T d : ℝ) (x y : Cfg c) : Prop where
  frame : ∀ t < T, y.frame (t + d) = x.frame t
  rem : ∀ z : X 4, z 0 < T → y.rem (z + X.cons d 0) = x.rem z

/-- Velocity readable. -/
def Reads (x : Cfg c) (b : Rates) (f : Frozen) (t : ℝ) : Prop :=
  Source.Usable c.arity f x.lab b t (x.tune 0 t)

end Cfg

/-- A line-lift: input frame drive e, output metric and angle
variation z. The actuation is stated on paths, so variation of
base with no error is also allowed. -/
structure Spark (G : Gauge) (R : ℋ ℝ) (w : ℋ (ℝ → ℝ)) (b : Rates)
    (x : ℋ (Cfg c)) (e : ℋ (ℝ → Source.Frame c)) (z : ℋ (Cfg c)) : Prop where
  pose : Ev (z.pose = 0)
  frame (t : ℋ ℝ) : G.Sym ⊤ z.frame t (fun _ => R) (w t)
  rem (y : ℋ (X 4)) : G.Sym ⊤ z.rem y (fun _ => R) (w (y 0))
  act : Ev (∀ t (u : ℝ → Cfg c),
    u 0 = x →
    CAt c.arity (uncurry fun s => (u s).frame) (0, t) →
    CAt c.arity (uncurry fun s => (u s).rem) (0, X.cons t focus) →
    (∀ᶠ s in 𝓝 (0:ℝ), (u s).error b t = 0) →
    HasDerivAt (fun s : ℝ => Cfg.error (u s + s • z) b t) (e t) 0)

/-- Dial used to generate a spark via a plot. -/
def sparkDial (G : Gauge) (R : ℋ ℝ) (w : ℋ (ℝ → ℝ)) (T : ℋ ℝ) : Dial ℝ Unit :=
  ⟨G, 0, T, R, (fun t _ => w t), ⊤⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
