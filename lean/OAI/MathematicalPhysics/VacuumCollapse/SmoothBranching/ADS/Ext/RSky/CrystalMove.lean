module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Campaign

/-!
# Schedules for gauge normalization

Here are the probe geometries on which we solve linearized transport.
All three have anisotropic costs, for stability under flow; the fresh solve
uses them critically also to save Fourier support. See ADS `roptic`.

* Chime: across the fresh band about the glancing inclination. We let
  variations in time and longitude see almost the full width of the
  aperture, in compensation for the much higher fees in the other variables.
  Also a time change along the characteristics is built in, moving with
  the grazing angle. Intrinsically, our rectangle is **before** that move.
* Chord: initial stationary solve, with extra symmetry.
* Beat: when applying forcing. Now we can safely pay high fees for all
  variables, with a small extra overhead for the fiber parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-- A rectangular set of widths on the labels. -/
structure WindowCost where
  cv : ℝ
  θ : ℝ
  ψ : ℝ
  t : ℝ

namespace WindowCost

variable [Zoom] (w : WindowCost)

structure high (x : Label K) : Prop where
  c : High w.cv x.c
  v : High w.cv x.v
  θ : High w.θ x.θ
  ψ : High w.ψ x.ψ
  t : High w.t x.t

def sees (x : K → Label K) : Prop :=
  ∀ u ∈ delta, w.high (x u - x 0)

end WindowCost

namespace Wave

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Zoom] (a : Wave)

/-- Cost of slowing time. -/
abbrev baseCost : ℝ := a.p.dw * s 800

/-- Longitude fee. -/
def j : ℝ :=
  if a.y.age.val ≤ 20 then s 380 else 1e-5 * a.y.fee.wide

abbrev crystalTime : ℝ := a.j - a.baseCost

def grid : WindowCost :=
  ⟨a.w 40, a.w 40, a.j, a.crystalTime⟩

/-- Chime, before moving. -/
def chime : ScheduleZ (Label K) where
  dom := slab a.ridge
  probe := a.grid.sees
  rel x y := a.Turn (y - x)

/-- A forward and reverse move for chime.
It conjugates fast-angle parametric flow to a variable-rate
characteristic flow in physical labels. -/
structure Move (a : Wave) where
  forward : Label K → Label K
  reverse : Label K → Label K
  rate : Note

variable {a} in
/-- The schedule after moving; this one is directly in physical labels. -/
def Move.schedule (m : a.Move) : ScheduleZ (Label K) :=
  { a.chime with probe := fun x => a.chime.Trial (m.reverse ∘ x) }

variable {a} in
structure Move.Correct [Harbor.Legacy] (m : a.Move) : Prop where
  openFee : m.schedule.Open (a.w 48)
  forth : a.chime.Map m.schedule m.forward
  back : m.schedule.Map a.chime m.reverse
  left : ∀ x ∈ slab a.ridge, m.reverse (m.forward x) = x
  right : ∀ x ∈ slab a.ridge, m.forward (m.reverse x) = x
  cv : ∀ x ∈ slab a.ridge, (m.forward x).c = x.c ∧ (m.forward x).v = x.v
  time {x} : m.schedule.Trial x →
    ∀ u ∈ delta, High a.crystalTime ((x u).t - (x 0).t)
  delta : ∀ x ∈ slab a.ridge, Price 0 ((m.forward x).t - x.t)
  rateWage : Wage a.chime m.rate
  speed : ∀ x ∈ slab a.ridge, m.rate x ∈ Set.Icc 3 12
  jac : ∀ x ∈ slab a.ridge,
    difZ m.forward x ((a.tune.ω x)⁻¹ • a.tune.X x) =
      m.rate x • a.tune.X (m.forward x)
  turn : ∀ x ∈ slab a.ridge, ∀ h, a.Turn h → m.forward (x+h) = m.forward x + h
  anchor : ∀ x ∈ slab a.ridge, m.forward x.anchor = x.anchor

def chordCost : WindowCost :=
  ⟨a.w 40, a.w 38, a.w 38, a.w 38⟩

def chord : ScheduleZ (Label K) where
  dom := slab a.core
  probe := a.chordCost.sees
  rel x y := x.c = y.c ∧ IntK ((y.θ - x.θ) / (2 * K.pi))

def beatCost : WindowCost :=
  ⟨a.w 181, a.w 180, a.w 180, a.w 180⟩

def beat : ScheduleZ (Label K) where
  dom := slab a.core
  probe := a.beatCost.sees
  rel x y := a.Loop (y - x) ∨ (x.c ∈ a.axis ∧ ∃ ψ, y = x.atAng x.θ ψ)

/-- Time allowed to hit a patch in beat. -/
def travel : K :=
  if a.y.age.val < 20 then 1000 else 1000 / a.p.slow

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
