module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs

/-!
# Local wave equation on a short clear patch

Shared tool for Part IV (in particular ELaunch.1).

* `ShortWave.Box` is a cylinder over a closed ball with a nondegenerate time interval.
* We solve smooth linear wave equations with sources and data supported strictly inside
  the spatial ball. The time is short enough that waves cannot hit the spatial boundary.
* `PowerBox` prepares the corresponding hypotheses for estimates with a frequency cap.
  Time smallness depends only on low-order bounds and ellipticity.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave

set_option autoImplicit false

open Wave
open scoped ContDiff

abbrev Field (ι : Type) := X 4 → ι → ℂ

abbrev Data (ι : Type) := X 3 → Pair ι ℂ

/-- Time interval, spatial center, spatial radius. -/
structure Box where
  lo : ℝ
  hi : ℝ
  x : X 3
  r : ℝ
deriving Inhabited

namespace Box

variable (b : Box)

/-- Time interval. -/
def I : Set ℝ := Set.Icc b.lo b.hi

def dt : ℝ := b.hi - b.lo

/-- Slab with no spatial restriction. -/
def slab : Set (X 4) := {p | p 0 ∈ b.I}

/-- Closed box. -/
def zone : Set (X 4) := {p ∈ b.slab | dist (X.tail p) b.x ≤ b.r}

end Box

variable {ι : Type} [Fintype ι]

/-- Wave operator. -/
def P (a : LinearEq ι) (u : Field ι) : Field ι :=
  fun x => pds [0, 0] u x - (a x).acc u x

/-- Displacement/velocity pair. -/
def traces (u : Field ι) (t : ℝ) : Data ι :=
  fun x => (slice u t x, slice (pd 0 u) t x)

/-- Support bound asserted only for times in the slab. -/
def Tight (b : Box) (q : ℝ) (f : Field ι) : Prop :=
  ∀ p ∈ b.slab, q < dist (X.tail p) b.x → f p = 0

/-- Initial spatial support bound. -/
def TightAt (b : Box) (q : ℝ) (g : Data ι) : Prop :=
  ∀ y, q < dist y b.x → g y = 0

/-- A local wave problem on a short box, with gross control constant `M`. -/
structure Good (b : Box) (M : ℝ) (a : LinearEq ι) (order : ℕ∞ := ⊤) : Prop where
  len : b.lo < b.hi
  rpos : 0 < b.r
  small : b.r ≤ 1
  big : 10 ≤ M
  short : b.dt * M ^ (1000 : ℕ) ≤ b.r
  localSmooth : ∃ s, IsOpen s ∧ b.zone ⊆ s ∧ COn order a s
  hyp (p : X 4) (hp : p ∈ b.zone) : (a p).p.Good
  ellip (p : X 4) (hp : p ∈ b.zone) (ξ : X 3) :
    ‖ξ‖ ^ 2 ≤ M * (a p).p.quad ξ
  low (p : X 4) (hp : p ∈ b.zone) : ‖a p‖ ≤ M
  lip (p : X 4) (hp : p ∈ b.zone) (i : Fin 4) : ‖pd i (fun y => (a y).p) p‖ ≤ M

/-- Claimed solution properties. The equation on the box suffices for estimates;
the constructed solution will also satisfy it on the slab, if the source has the
required support. -/
structure Solves (b : Box) (a : LinearEq ι) (t : ℝ) (g : Data ι) (f u : Field ι) :
    Prop where
  smooth : COn ⊤ u b.slab
  tight : Tight b (9 * b.r / 10) u
  data : traces u t = g
  pde : Set.EqOn (P a u) f b.zone

/-- Power estimates setting. Coefficient slope `σ`; derivative on principal
coefficients starts the slope for free. -/
structure PowerBox (K : Scale) (σ : ℝ) (b : ℋ Box) (a : ℋ (LinearEq ι))
    (order : ℕ∞ := ⊤) : Prop where
  nonneg : 0 ≤ σ
  short : ∃ M : ℋ ℝ,
    K.Bd 0 M ∧
    (∀ c : ℝ, 0 < c → Ev (b.dt * M ^ (1000 : ℕ) < c)) ∧
    Ev (Good b M a order)
  principal : (View.of K b.zone).Band 1 σ 0 (fun y => (a y).p)
  band : (View.of K b.zone).Band 0 σ 0 a

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave
