module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Wave reduction with delayed feedback: channel conventions

Basic definitions; see Ha2–4, Xg, Af1; also scale calibration Ca2.

Feedback uses nonoverlapping *short* slabs (also letting us use repetitions
without changing the equation). All sensors in a slab precede all actuators.
The tests live in an interior region; in applications they have periodic
extensions. Use a fixed spatial fundamental cube, even without periodicity.

For Einstein use ten component variables (`U`) with a distinguished scale
component; see the algebraic reduction for local formulas. We have the
following conventions for feedback, specializing or slightly varying the
manuscript:

* Use linear sensors on U omitting scale for X channels (hence reading
  components of the determinant-normalized matrix). Actuate `b`.
* The C sensors read the constraint. Implement the actuators as covariant
  stress terms.
* The allocator reads all components of U, including scale; its actuator
  acts instead by contravariant density.
* Scale channel (for normalization) shares the slab convention, and there
  may be an offset (bias, calibration constant).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set MeasureTheory SmoothBranching.WJ SmoothBranching.EAlg
open scoped Matrix

/-! ### Ground jets -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Ground.j1 (u : Ground E) : Ground (Jet1 E) :=
  fun t x => (u t x, grad u.uncurry (tx t x))

def Ground.j2 (u : Ground E) : Ground (Jet2 E) :=
  fun t x => (u.j1 t x, hess u.uncurry (tx t x))

@[simp] theorem Ground.uncurry_j1 (u : Ground E) :
    u.j1.uncurry = WJ.j1 u.uncurry := by
  funext z
  simp [Ground.uncurry, Ground.j1, WJ.j1]

@[simp] theorem Ground.uncurry_j2 (u : Ground E) :
    u.j2.uncurry = WJ.j2 u.uncurry := by
  funext z
  simp [Ground.uncurry, Ground.j2, Ground.j1, WJ.j2, WJ.j1]

end

namespace Ha

/-! ### Slab schedule -/

def slabNo (span t : ℝ) : ℤ := ⌊t / span⌋

def first (span : ℝ) (n : ℤ) : Set ℝ :=
  Icc (n * span) (n * span + span / 2)

def cube : Set (V 3) := Metric.closedBall 0 (1/2)

/-- Reading window of a short slab. -/
def sample (span : ℝ) (n : ℤ) (f : Ground ℝ) : ℝ :=
  ∫ t, (∫ x, f t x ∂(volume.restrict cube)) ∂(volume.restrict (first span n))

/-- Schedule, on short slabs, of scalar channel values. -/
abbrev Slots (K : Type*) := ℤ → ℕ → K

/-- Actuate by scalar multiples. -/
def push {E : Type*} [AddCommMonoid E] [SMul ℝ E] (span : ℝ) (count : ℕ)
    (v : ℕ → Ground E) (r : Slots ℝ) : Ground E := fun t x =>
  ∑ i ∈ Finset.range count, r (slabNo span t) i • v i t x

def senses {I : Type*} [Fintype I] (span : ℝ) (v : ℕ → Ground (I → ℝ))
    (u : Ground (I → ℝ)) : Slots ℝ := fun n i =>
  sample span n (fun t x => v i t x ⬝ᵥ u t x)

/-- Supported in the sensor region of slabs, with margin. -/
def Early (span pad : ℝ) {E : Type*} [Zero E] (v : Ground E) : Prop :=
  ∀ t x, v t x ≠ 0 → t - slabNo span t * span ∈ Icc pad (span/2 - pad)

/-- Supported in the actuator region, with margin. -/
def Late (span pad : ℝ) {E : Type*} [Zero E] (v : Ground E) : Prop :=
  ∀ t x, v t x ≠ 0 → t - slabNo span t * span ∈ Icc (span/2 + pad) (span - pad)

/-! ### Delayed linear operator -/

/-- Linear wave feedback. -/
@[ext]
structure Delay (I : Type*) where
  span : ℝ
  count : ℕ
  sensor : ℕ → Ground (Jet1 (I → ℝ))
  sender : ℕ → Ground (I → ℝ)
  deriving Inhabited

namespace Delay

variable {I : Type*}

structure Timed (d : Delay I) (pad : ℝ) : Prop where
  sensor : ∀ i, Early d.span pad (d.sensor i)
  sender : ∀ i, Late d.span pad (d.sender i)

variable [Fintype I]

def dot (p q : Jet1 (I → ℝ)) : ℝ :=
  p.1 ⬝ᵥ q.1 + ∑ i, p.2 i ⬝ᵥ q.2 i

def readings (d : Delay I) (u : Ground (I → ℝ)) : Slots ℝ := fun n i =>
  sample d.span n (fun t x => dot (d.sensor i t x) (u.j1 t x))

/-- Add this term to the acceleration residual (i.e. subtract from RHS). -/
def act (d : Delay I) (u : Ground (I → ℝ)) : Ground (I → ℝ) :=
  push d.span d.count d.sender (d.readings u)

end Delay

/-! ### Einstein feedback -/

/-- Settings and channels. -/
@[ext]
structure Setup where
  span : ℝ
  nx : ℕ
  nc : ℕ
  na : ℕ
  localS : Ground PDE.Ein.Settings
  recvX : ℕ → Ground (Ten ℝ)
  sendX : ℕ → Ground (Vec ℝ)
  recvC : ℕ → Ground (Vec ℝ)
  sendC : ℕ → Ground (Ten ℝ)
  recvA : ℕ → Ground (Ten ℝ)
  sendA : ℕ → Ground (Ten ℝ)
  deriving Inhabited

/-- Additional non-homogeneous inputs and single scale channel.
`dell` is the gradient of *twice* log-scale (before actuation);
`lam` is the cosmological constant times the physical scale squared. -/
@[ext]
structure Paint where
  dell : Ground (Vec ℝ)
  lam : Ground ℝ
  recv : Ground (Ten ℝ)
  send : Ground (Vec ℝ)
  bias : ℤ → ℝ
  deriving Inhabited

/-- Data for evaluating the residual wave operator. -/
@[ext]
structure Scene where
  setup : Setup
  paint : Paint
  xi : Slots ℝ
  deriving Inhabited

namespace Setup

def readX (s : Setup) (u : Ground (Ten ℝ)) : Slots ℝ := senses s.span s.recvX u

def readC (s : Setup) (c : Ground (Vec ℝ)) : Slots ℝ := senses s.span s.recvC c

def readA (s : Setup) (u : Ground (Ten ℝ)) : Slots ℝ := senses s.span s.recvA u

def reps (s : Setup) (P : ℝ) : ℕ := ⌊P / s.span⌋₊

/-- Keys for the allocator outputs (and inputs) on one period. -/
def cells (s : Setup) (P : ℝ) : Finset (ℤ × ℕ) :=
  (Finset.Ico 0 (s.reps P : ℤ)).product (Finset.range s.na)

/-- Valid periodic allocator schedule. -/
def Valid {K : Type*} [Zero K] (s : Setup) (P : ℝ) (ξ : Slots K) : Prop :=
  Function.Periodic ξ (s.reps P : ℤ) ∧ ∀ n i, s.na ≤ i → ξ n i = 0

def tile {K : Type*} [Zero K] (s : Setup) (P : ℝ) (ξ : Slots K) : Slots K :=
  fun n i => if i < s.na then ξ (n % (s.reps P : ℤ)) i else 0

/-- Timing properties and conventions, including scale invariance of X channels. -/
structure Timed (s : Setup) (pad : ℝ) : Prop where
  recvX : ∀ i, Early s.span pad (s.recvX i)
  recvC : ∀ i, Early s.span pad (s.recvC i)
  recvA : ∀ i, Early s.span pad (s.recvA i)
  sendX : ∀ i, Late s.span pad (s.sendX i)
  sendC : ∀ i, Late s.span pad (s.sendC i)
  sendA : ∀ i, Late s.span pad (s.sendA i)
  zeroX : ∀ i, s.nx ≤ i → s.recvX i = 0 ∧ s.sendX i = 0
  zeroC : ∀ i, s.nc ≤ i → s.recvC i = 0 ∧ s.sendC i = 0
  zeroA : ∀ i, s.na ≤ i → s.recvA i = 0 ∧ s.sendA i = 0
  scale : ∀ i t x, s.recvX i t x (ix 1 1) = 0

/-- Time periodicity. -/
structure Periodic (s : Setup) (P : ℝ) : Prop where
  span_pos : 0 < s.span
  pos : 0 < P
  reps : (s.reps P : ℝ) * s.span = P
  localS : Function.Periodic s.localS P
  recvX : ∀ i, Function.Periodic (s.recvX i) P
  sendX : ∀ i, Function.Periodic (s.sendX i) P
  recvC : ∀ i, Function.Periodic (s.recvC i) P
  sendC : ∀ i, Function.Periodic (s.sendC i) P
  recvA : ∀ i, Function.Periodic (s.recvA i) P
  sendA : ∀ i, Function.Periodic (s.sendA i) P

end Setup

def Paint.basic (rate : ℝ) : Paint :=
  ⟨fun _ _ => Pi.single 0 (2 * rate), 0, 0, 0, 0⟩

def Setup.shrink (s : Setup) : Scene := ⟨s, Paint.basic (-1), 0⟩

def Setup.expand (s : Setup) (ξ : Slots ℝ) : Scene := ⟨s, Paint.basic 1, ξ⟩

/-- Signal values delivered to actuators. -/
abbrev Signals (K : Type*) := Slots K × Slots K × Slots K × (ℤ → K)

variable {K : Type*}
abbrev Signals.x (m : Signals K) := m.1
abbrev Signals.c (m : Signals K) := m.2.1
abbrev Signals.a (m : Signals K) := m.2.2.1
abbrev Signals.scale (m : Signals K) := m.2.2.2

namespace Scene

def output (s : Scene) (u : Ground (Ten ℝ)) : Slots ℝ := s.setup.readA u + s.xi

def readScale (s : Scene) (u : Ground (Ten ℝ)) (n : ℤ) : ℝ :=
  sample s.setup.span n (fun t x => s.paint.recv t x ⬝ᵥ u t x)

structure Timed (s : Scene) (pad : ℝ) : Prop where
  setup : s.setup.Timed pad
  recv : Early s.setup.span pad s.paint.recv
  send : Late s.setup.span pad s.paint.send

structure Periodic (s : Scene) (P : ℝ) : Prop where
  setup : s.setup.Periodic P
  dell : Function.Periodic s.paint.dell P
  lam : Function.Periodic s.paint.lam P
  recv : Function.Periodic s.paint.recv P
  send : Function.Periodic s.paint.send P
  bias : Function.Periodic s.paint.bias (s.setup.reps P : ℤ)
  xi : s.setup.Valid P s.xi

end Scene
end Ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
