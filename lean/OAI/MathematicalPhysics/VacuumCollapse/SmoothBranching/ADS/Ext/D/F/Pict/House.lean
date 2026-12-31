module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.PictRenewal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Arcade

/-!
# Box Office

Execution environment for renewing the vacuum field through emission
(ADS demit). We will operate in this setting in the era of low projection,
with the next year's weather machinery. See `D.Purse` and `F.Pict.Slate`.

Plans:
* Enter with prior earnings on the surrogate equations, using no programs.
* Clean the prior field: retain it at larger depth, erase it down to a
  stationary anchor at smaller depth.
* Add fresh work! Pay for this with the slate mechanism. In the fan,
  this already reaches the target. At emission, we'll come up short.
* At emission the slate never even sees the active studio: we seal and
  control in the blank one. Rescue converts to the active one, with
  programs, and gets high accuracy.

This file sets up the conventions. Target prices in this stage:
* Fan enters `.65`, earns through `.58` on the target region;
* Emission enters `.58`, can recover in the blank studio (e.g. through
  price `50u`), finally aims to earn through `.47`.

Optical earnings are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

section

variable [Request] [Design] [Forecast] [Zoom]

structure House extends Purse where
  /-- Stationary anchor. -/
  ga : MF
  /-- Goal depth. -/
  goal : K
  G : K
  net : K → K

/-- Program, varying by key. -/
abbrev Wire (s : Studio) (τ : Type) := Key τ → s.Program

variable {τ : Type}

/-- Set the additional parameters. -/
def wind (s : Studio) (g : Line τ) (f : Wire s τ) (r : τ → K) : Wind s where
  g v := g (key r (.rest v))
  f v := f (key r (.rest v))

namespace House

open scoped Classical

variable (b : House)

def c : Chance := ⟨b.y, b.h.ann, b.h.mz, b.G, b.net⟩

abbrev frame (a : Act) : Frame := ⟨b.c, a⟩
def studio : Act → Studio
  | .fan => b.active
  | .emit => b.blank

abbrev u : ℝ := b.z.year.p 0
abbrev roi : Set K4 := b.door b.goal
abbrev outside : Set K4 := b.outer b.goal

/-- Entrance frontier. -/
def front : Act → K
  | .fan => 1e-14 * b.z.dial.Ldiam
  | .emit => b.goal

def entry (_b : House) : Act → ℝ
  | .fan => 0.65
  | .emit => 0.58

/-- Clean the prior work; splice onto anchor. -/
def clean (a : Act) (g : Line τ) : Line τ :=
  fun k X => b.ga X + (b.frame a).trim X • (g k X - b.ga X)

/-- Clean even more: use this as the total with no expensive tag. -/
def set (a : Act) (g : Line τ) : Line τ :=
  fun k X => b.clean a g k X - (b.frame a).seat X • (b.clean a g k X - b.ga X)

/-- To be inserted with expensive tags. -/
def insert (a : Act) (g : Line τ) : Line τ :=
  b.clean a g - b.set a g

/-- Active surrogate. -/
def sur (g : Line τ) (f : Wire b.active τ) : Line τ :=
  fun k => (b.active.single (sky k) (g k) (f k)).F1

/-- Equation relative to clean prior, with shutter. -/
def debt (g₀ g : Line τ) (f : Wire b.active τ) : Line τ :=
  b.sur g f - stub (b.frame .emit) (b.sur (b.clean .emit g₀) 0)

abbrev ListSlate (a : Act) (σ τ : Type) := Slate (b.frame a) (b.studio a) σ τ

variable [Finite τ]

structure Bed (a : Act) (g : Line τ) : Prop where
  symm : Symm g
  real : Pair g g
  width : Width b.c.F75 g
  sync : Sync (b.frame a) g
  price : Price (b.z.x * b.z.page.v 225) (g - venue b.active)

/-- Prior work: a bed earning on the entrance region. -/
structure Entry (a : Act) (g : Line τ) : Prop extends b.Bed a g where
  pays (k X) : X ∈ b.door (b.front a) →
    Price (b.tier (b.entry a) X) (b.sur g 0 k X)

/-- Program qualification in rescue. -/
structure Voice (f : Wire b.active τ) : Prop where
  pair (k) : b.active.PairedProgram (f k) (f k)
  price (k i) : Price (17 * b.u) (f k i)
  width (i) : UniformZ b.c.F75 (fun z : Key τ × K4 => f z.1 i z.2)
  tent (k) : b.Sheltered (sky k) (f k)
  fresh (k i) : Function.support (f k i) ⊆ (b.frame .emit).work
  turn (r a a' i X) : f (key r (still a + a')) i X =
    f (key r a') i (a.turn.pos X)
  beat {a} : (b.frame .emit).beat a → ∀ r a', f (key r (a + a')) = f (key r a')

variable {σ : Type} [Finite σ]

/-- Plan of work. -/
structure Plan (a : Act) (g : Line τ) (q : b.ListSlate a σ τ) : Prop where
  ready : q.Ready
  entry : b.Entry a g
  plain_sum :
    ∑ d ∈ (MI.cap (b.studio a).cap).filter q.Stat, q.base d = b.set a g
  base_sum : q.base.eval = b.clean a g
  warm {d} : d.size ≤ (b.studio a).cap → Studio.cool b.z.year * d.size ≤ q.cost d
  bills {d} : d.size ≤ (b.studio a).cap → q.Bills d → b.z.x * b.z.page.v 225 ≤ q.cost d

end House
end

/-! ## A lawful house for emission

We include a precise description of the anchor on a carriage large
enough to contain the whole region of work.
-/

namespace House

open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] (b : House)

abbrev track := b.c.f / b.c.m.v 240.9

def ground : Set K4 := {X | High b.track (b.h.level X)}

/-- The reference quiet metric. -/
def cart : MF := fun X => (b.h.ann.gCart X).map fun d : K => (d : KC)

/-- Admissibility. Studied at the beginning of both renewal steps. -/
structure Lawful : Prop where
  valid : b.Valid
  chance : b.c.Valid
  goal_at : b.At b.goal
  goal_small : b.goal ≤ 0.01 * b.c.emit.width
  goal_price : Price b.c.ω b.goal
  fee : b.z.x = b.c.f
  page : Menu.Next b.y.page b.z.page
  old : b.z.old = b.y.x
  old_page : b.z.oldPage = b.y.page
  age_ne : b.z.age ≠ 0

  ga_rate : Rate b.track b.ground b.ga
  ga_close {X} : X ∈ b.ground → Price (b.c.f * b.c.m.v 230) (b.ga X - b.cart X)
  ga_turn (a : Sky) {X} : X ∈ b.ground → a.turn.pull b.ga X = b.ga X
  ga_vac {X} : X ∈ b.ground → Raw.E (b.h.lam : KC) b.ga X = 0
  ga_real {X} : X ∈ b.ground → ∀ i j, conj (b.ga X i j) = b.ga X i j
  ga_symm {X} : X ∈ b.ground → (b.ga X).IsSymm

  venue {X} (a) : |b.h.level X| ≤ 3 * b.z.dial.Ldiam → b.active.venue a X = b.cart X
  venue_width : UniformZ b.c.F75 (fun z : Sky × K4 => b.active.venue z.1 z.2)
  lam : b.active.Λ = b.h.lam
  lam_price : Price 0 b.h.lam

  arcade : Clip.Arcade b.h.ann b.z true b.active.air
  blank_arcade : Clip.Arcade b.h.ann b.z false b.blank.air
  blank_move : b.blank.air.move ⊆ b.active.air.move

  rotates : b.active.Rotates
  repeats {c a} : Beat c b.y.time b.h.mz a → b.active.Repeats a
  blank_rotates : b.blank.Rotates
  blank_repeats {c a} : Beat c b.y.time b.h.mz a → b.blank.Repeats a

  quiet {σ} [Finite σ] (t : b.blank.Take σ) : t.Fine →
    ∀ d : MI (b.blank.Tag σ), d.size ≤ b.blank.cap → ∀ θ X,
    b.h.level X ∈ Set.Icc (1.49 * b.z.dial.Ldiam) (1.51 * b.z.dial.Ldiam) →
    t.h d (θ,X) = t.g d X

end House

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict
