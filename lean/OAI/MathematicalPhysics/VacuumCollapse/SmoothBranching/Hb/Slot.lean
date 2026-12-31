module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharCut

/-!
# Slots (Hb3.3)

Apply the box dynamics on a time cut (a `Cell`) of a chamber metric.
These definitions are used at a bridge and during continuation (even
before enforcing all equations). Thus e.g. the metric is not assumed
periodic in `Cell.Valid`, and forced detuning can be used for reading
phases in a `Cell` whether or not matched to the actual detuning.
Periodicity here is `Function.Periodic g (tx p 0)`.

An `Address` is a parameter for the slot phase at a spacetime event.
It uses a particular seam (period number) in the box, a point on one
wing there (coordinates on one of the stable/unstable sheets), and an
observation time. `Address.value` uses unit speed and no offset. On periodic
metrics with negative detuning −D² in range, traversal along the ray
through the box keeps this value by Abel's equation. At zero detuning
on peeled rays the value is intrinsic up to additive constants
depending only on changes of chart, independently of how late a seam is
used and through changes of period by repetition.

To be `Valid`, an address needs to be peeled and able to follow the ray
to the observation time. It is `Visible` if also nonsingular over
spacetime. Thus at a visible address one has an optical phase germ.
A `Reader` is the advice needed to select a *particular* visible branch
near a given address. A `Setting` is the advice to construct a cell.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Set Topology
open Bichar hiding Phase
open scoped ContDiff Matrix.Norms.Elementwise

/-- Pinching condition on the blocks in an `IsBasis` or a chart.
This weaker condition suffices in place of the elliptic condition:
one can absorb a small exponential slack in estimates for individual
vectors, and get a sharp estimate for a *determinant*. -/
structure Pinched (rate gap p : ℝ) (b : Block × Block) : Prop where
  stable : ∀ v, v ≠ 0 → ‖b.1 v‖ ∈ Ioo
    (Real.exp ((-rate - gap) * p) * ‖v‖) (Real.exp ((-rate + gap) * p) * ‖v‖)
  unstable : ∀ v, v ≠ 0 → ‖b.2 v‖ ∈ Ioo
    (Real.exp ((rate - gap) * p) * ‖v‖) (Real.exp ((rate + gap) * p) * ‖v‖)

/-- Return on local projective directions, using time cuts 0 and `p`. -/
def hop (c : Cut) (p : ℝ) (g : Met) (x : Phase) : Phase :=
  c.chart (ray g 0 (c.ofChart x) p)

/-- There is a bridge at `e`, with this stable and unstable block.
Uses some regular coordinates on the cut; invariant under changes
of these coordinates (for a sufficiently regular return). -/
structure AtBridge (p : ℝ) (g : Met) (e : Bichar.Phase) (b : Block × Block) : Prop where
  pos : 0 < p
  unit : rad e.2 = 1
  lives : Lives g 0 e p
  fixed : ray g 0 e p = e
  smooth : ContDiffAt ℝ 2 (fun y => ray g 0 y p) e
  basis : ∃ c : Cut, c.Valid e ∧ ContDiffAt ℝ 3 c.coord e.1 ∧
    ContDiffAt ℝ 3 c.space (c.coord e.1) ∧ ∃ l, IsBasis (hop c p g) (c.chart e) l b

structure Cell where
  win : Window
  face : Fin 3 × Bool
  chart : Chart
  turn : Phase → ℝ

def clockRes (c : Chart) : ℝ := deriv (deriv (deriv c.f)) 0 / 6 - 1

/-- The particular residue in the clock asymptote. -/
def HasClockRes (c : Chart) : Prop :=
  ∀ s, Tendsto (fun a => c.clock s 0 a + 1 / a - clockRes c * Real.log |a|)
    (𝓝[{a | 0 < signed s a}] 0) (𝓝 0)

namespace Cell

/-- Coordinates on the cut. Use signed-permutation cuts when constructing cells. -/
def cut (c : Cell) : Cut := Cut.affine (Cut.front c.face.1 c.face.2) 0

def dir (c : Cell) (u : BP) : Bichar.Phase :=
  normed (c.cut.ofChart (c.chart.ray u))

def coords (c : Cell) (e : Bichar.Phase) : BP :=
  c.chart.coords (c.cut.chart e)

/-- In the open working box. -/
def inside (c : Cell) (e : Bichar.Phase) : Prop :=
  0 < c.cut.omega e ∧ c.cut.chart e ∈ c.win.domain ∧ ‖c.coords e‖ < c.win.r

def datum (c : Cell) (p : ℝ) (g : Met) : Datum :=
  fun x => (hop c.cut p g x, c.turn x)

structure Valid (c : Cell) (p : ℝ) (g : Met) : Prop where
  pos : 0 < p
  chart : Hb.Valid c.win (c.datum p g) c.chart
  residue : HasClockRes c.chart
  lives : ∀ x ∈ c.win.domain, Lives g 0 (c.cut.ofChart x) p ∧
    0 < c.cut.omega (ray g 0 (c.cut.ofChart x) p)
  smooth : ∀ e, c.inside e → ContDiffAt ℝ 2 (fun y => ray g 0 y p) e

/-- Pinned at zero detuning, on a periodic metric. -/
structure Pinned (c : Cell) (p : ℝ) (g : Met) : Prop where
  valid : c.Valid p g
  zero : c.chart.d = 0
  per : Function.Periodic g (tx p 0)

end Cell

abbrev Wing := ℝ × Side

@[ext] structure Address where
  i : ℤ
  x : ℝ × Wing

namespace Address

instance : MetricSpace Address :=
  MetricSpace.induced (fun a : Address => (a.i, a.x))
    (fun _ _ h => Address.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) inferInstance

instance : Inhabited Address := ⟨⟨0,0⟩⟩

def start (a : Address) (c : Cell) (s : End) : Bichar.Phase :=
  c.dir (wing s a.x.2.1 a.x.2.2)

/-- The segment at this address lies in `U`. -/
def within (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (U : Set (V 4)) : Prop :=
  Through g U (a.i * p) (a.start c s) a.x.1

def direction (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Bichar.Phase :=
  pRay g (a.i * p) (a.start c s) a.x.1

def event (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : V 4 :=
  tx a.x.1 (a.direction c p g s).1

def value (a : Address) (c : Cell) (p : ℝ) (s : End) (D : ℝ) : ℝ :=
  p * (c.chart.clock s D a.x.2.1 + a.i)

/-- Address on either side of the wing. -/
structure Good (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop where
  bound : ‖a.x.2‖ < c.win.r
  lives : Lives g (a.i * p) (a.start c s) a.x.1

/-- On the half that stays in the box (at zero detuning),
including central leaf `a.x.2.1 = 0`. -/
structure Stays (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop where
  good : a.Good c p g s
  sign : 0 ≤ signed s a.x.2.1

/-- On the peeled side (excluding central leaf). -/
structure Valid (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop where
  good : a.Good c p g s
  sign : 0 < signed s a.x.2.1

structure Visible (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop where
  valid : a.Valid c p g s
  jac : Function.Bijective (fderiv ℝ (fun x => (mk a.i x).event c p g s) a.x)

/-- This is a visible address and `U` is its unit-speed clock phase germ. -/
structure Reads (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End)
    (D : ℝ) (U : V 4 → ℝ) : Prop where
  visible : a.Visible c p g s
  agree : ∀ᶠ x in 𝓝 a.x, U ((mk a.i x).event c p g s) = (mk a.i x).value c p s D

end Address

structure Reader where
  i : ℤ
  center : ℝ × Wing
  r : ℝ

namespace Reader

def address (b : Reader) (c : Cell) (p : ℝ) (g : Met) (s : End) (z : V 4) : Address :=
  ⟨b.i, Classical.epsilon fun x =>
    dist x b.center ≤ b.r ∧ (Address.mk b.i x).event c p g s = z⟩

def phase (b : Reader) (c : Cell) (p : ℝ) (g : Met) (s : End) (D : ℝ) (z : V 4) : ℝ :=
  (b.address c p g s z).value c p s D

def within (b : Reader) (c : Cell) (p : ℝ) (g : Met) (s : End) (U : Set (V 4)) : Prop :=
  ∀ x, dist x b.center ≤ b.r → (Address.mk b.i x).within c p g s U

structure Pass (b : Reader) (c : Cell) (p : ℝ) (g : Met) (s : End) (z : V 4) : Prop where
  valid : ∀ x, dist x b.center ≤ b.r → (Address.mk b.i x).Valid c p g s
  near : dist (b.address c p g s z).x b.center < b.r
  event : (b.address c p g s z).event c p g s = z
  visible : (b.address c p g s z).Visible c p g s
  unique : ∀ x, dist x b.center ≤ b.r → (Address.mk b.i x).event c p g s = z →
    x = (b.address c p g s z).x

end Reader

/-- Fixed choices to make a cell in a neighborhood of metrics. -/
structure Setting where
  win : Window
  face : Fin 3 × Bool
  chart : Met → Chart
  turn : Met → Phase → ℝ
  keep : Set (V 4)
  pass : Met → Prop

def Setting.cell (s : Setting) (g : Met) : Cell :=
  ⟨s.win, s.face, s.chart g, s.turn g⟩

section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure TendsCellAt (m : ℕ) (l : Filter ι) (C : ι → E → Cell) (C₀ : E → Cell)
    (e : E) : Prop where
  fixed : ∀ᶠ y in 𝓝 e, (C₀ y).win = (C₀ e).win ∧ (C₀ y).face = (C₀ e).face
  eventually_fixed : ∀ᶠ y in l ×ˢ 𝓝 e,
    (C y.1 y.2).win = (C₀ e).win ∧ (C y.1 y.2).face = (C₀ e).face
  chart : TendsChartAt m (C₀ e).win l (fun i y => (C i y).chart) (fun y => (C₀ y).chart) e

end

structure Setting.Works (s : Setting) (n : ℕ) (p : ℝ) : Prop where
  compact : IsCompact s.keep
  valid : ∀ {g}, s.pass g → (s.cell g).Valid p g
  protects : ∀ {g}, s.pass g → ∀ x ∈ s.win.domain,
    Through g (interior s.keep) 0 ((s.cell g).cut.ofChart x) p
  localized : ∀ {g g' : Met}, s.pass g → (∀ z ∈ s.keep, g =ᶠ[𝓝 z] g') →
    s.pass g' ∧ s.cell g = s.cell g'
  plot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {m : ℕ} {l : Filter ι} {G : ι → E → Met} {G₀ : E → Met} {e}
      (hm : m ≤ n) (h : s.pass (G₀ e))
      (t : ∀ z ∈ s.keep, PlotAt (m + 60) l G G₀ (e,z)) :
    (∀ᶠ y in 𝓝 e, s.pass (G₀ y)) ∧ (∀ᶠ y in l ×ˢ 𝓝 e, s.pass (G y.1 y.2)) ∧
      TendsCellAt m l (fun i y => s.cell (G i y)) (fun y => s.cell (G₀ y)) e

/-- Extra predicate, to ensure computability in applications. -/
class Skill where
  ready : Setting → ℝ → Prop

/-- A tail bundle: varying ray converging to the bridge uniformly in the
tail. `e` is the limiting point at the seam. Useful for matching address
representations through changes of cut. -/
def Bundle (p : ℝ) (s : End) {ι : Type} (l : Filter ι) (G : ι → Met)
    (t : ι → ℝ) (y : ι → Bichar.Phase) (e : Bichar.Phase) : Prop :=
  ∀ U ∈ 𝓝 e, ∃ r : ℝ, ∀ᶠ i in l, ∀ j : ℤ, r ≤ signed s j →
    Lives (G i) (t i) (y i) (j * p) ∧ pRay (G i) (t i) (y i) (j * p) ∈ U

instance : Inhabited Chart := ⟨⟨0,0,0,0,0⟩⟩
instance : Inhabited Window := ⟨⟨∅,0,0,0,0,∅⟩⟩
instance : Inhabited Reader := ⟨⟨0,0,0⟩⟩
instance : Inhabited Cell := ⟨⟨default, (0, false), default, 0⟩⟩
instance : Inhabited Setting := ⟨⟨default, (0, false), fun _ => default, 0, ∅, fun _ => False⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
