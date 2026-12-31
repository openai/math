module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Fields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Pockets

/-!
# Assembly of tapes (EUncut)

'Album': an array of ribbon indices with metadata that remains fixed
through variations of controls and through plots. Each tape ('case') has:

* a span and terminal `hi` at which to test the inner solver;
* a slightly shorter time range forming the actual box for assembly;
* the center time (translation from this tape's lab coordinates
  to the lab coordinates of the assembly);
* a smooth taper, 1 on a slightly smaller core, supported in the interior.

`Album.write` takes per-index fields, each in its **own** lab coordinates,
tapers and assembles them. `waves` writes the physical wave contributions,
`noise` the contributions of their acceleration residuals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Wedge

/-- Layout of a single tape (ribbon placement). -/
structure Case where
  s : Span
  hi : ℝ
  center : ℝ

namespace Case
variable (c : Case)

/-- Offset to add in going from local to full lab coordinates. -/
def offset : X 4 := X.cons c.center 0

/-- Full pocket. Tube coordinates. -/
def box := c.s.Box (c.hi - c.s.width)

/-- Inner cross section. -/
def Narrow (x : X 4) : Prop := |x 0| ≤ 4 * c.s.r ∧ ‖xx x‖ ≤ c.s.width / 2

/-- Core. -/
def Clear (x : X 4) : Prop :=
  c.Narrow x ∧ c.s.lo + c.s.width ≤ x 3 ∧ x 3 ≤ c.hi - 2 * c.s.width

def rise (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 1)
def stamp (t : ℝ) : ℝ := rise (1 - t) * rise (1 + t)

/-- Smooth taper before terminal cutoff. Tube coordinates. -/
def openTape (x : X 4) : ℝ :=
  stamp (x 0 / (8 * c.s.r)) *
    (stamp (x 1 / c.s.width) * stamp (x 2 / c.s.width)) *
    rise ((x 3 - c.s.lo) / c.s.width)

/-- Smooth taper to the box, identically one on the clear core (for positive scales). -/
def tape (x : X 4) : ℝ :=
  c.openTape x * rise ((c.hi - c.s.width - x 3) / c.s.width)

/-- Taper a field, in local lab coordinates. -/
def record {E : Type*} [SMul ℝ E] (g : Tube) (f : X 4 → E) (z : X 4) : E :=
  c.tape (g.back z) • f z

end Case

/-- Tape layouts for a family of ribbons. -/
structure Album (ι : Type*) where
  active : Set ι
  atIndex : ι → Case
  /-- For a crude local-finiteness guard. -/
  radius : ℝ

namespace Album

variable {ι : Type*}

instance : CoeFun (Album ι) (fun _ => ι → Case) := ⟨atIndex⟩

variable (A : Album ι)

def pockets : Pockets ι (X 4) where
  box i := {x | i ∈ A.active ∧ x ∈ (A i).box}
  buffer i := {z | i ∈ A.active ∧ |z 0 - (A i).center| < A.radius}

variable (g : ι → Tube)

/-- Place local tube coordinates into global lab. -/
def place (i : ι) (x : X 4) : X 4 :=
  (g i).emb x + (A i).offset

def foot (i : ι) : Set (X 4) :=
  A.place g i '' (A i).box

/-- Union of active box images in lab. -/
def zone : Set (X 4) := ⋃ i ∈ A.active, A.foot g i

/-- Taper, shift from centered to global lab and assemble. Uses a time guard
in addition to the pocket constraint; see `Pockets`. -/
def write {E : Type*} [Zero E] [SMul ℝ E] (f : ι → X 4 → E) : X 4 → E :=
  A.pockets.join (A.place g) fun i z => (A i).record (g i) (f i) (z - (A i).offset)

/-- Ribbon contribution assembled with phase shift `ψ`, including the mean. -/
def waves (Q : ι → Fields) (ψ : ℝ) : TenF :=
  A.write g fun i => (g i).wave (A i).s (Q i) ψ

/-- Assemble the slow residual contributions (`Fields.η`). Even this assembly
uses the taper — not computed literally as the residual of `waves`. -/
def noise (Q : ι → Fields) : TenF :=
  A.write g fun i => (g i).push (Q i).η

/-! ## Topological hypotheses -/

structure Legit : Prop where
  r : ∀ i ∈ A.active, 0 < (A i).s.r
  width : ∀ i ∈ A.active, 0 < (A i).s.width
  /-- Centers locally finite in time. -/
  fin (t : ℝ) : {i | i ∈ A.active ∧ |(A i).center| ≤ t}.Finite

structure Spaced : Prop where
  bound : ∀ i ∈ A.active, ∀ x ∈ (A i).box, |(g i).emb x 0| < A.radius
  apart : ∀ ⦃i⦄, i ∈ A.active → ∀ ⦃j⦄, j ∈ A.active →
    ∀ ⦃z⦄, z ∈ A.foot g i → z ∈ A.foot g j → i = j

open Filter Topology

structure PocketAt {P : Type*} [TopologicalSpace P] (c : Case) (g : P → Tube)
    (p : P) : Prop where
  emb : ∀ x ∈ c.box, ContinuousAt (fun z => (g z.1).emb z.2) (p, x)
  back : ∀ x ∈ c.box, ContinuousAt (fun z => (g z.1).back z.2) (p, (g p).emb x)
  left : ∀ x ∈ c.box, (g p).back ((g p).emb x) = x
  right : ∀ x ∈ c.box, ∀ᶠ z in 𝓝 (p, (g p).emb x),
    (g z.1).emb ((g z.1).back z.2) = z.2

/-- Sufficient to read off the joint germ of any assembly. -/
structure SoundAt {P : Type*} [TopologicalSpace P] (g : P → ι → Tube) (p : P) : Prop where
  legit : A.Legit
  spaced : A.Spaced (g p)
  pocket : ∀ i ∈ A.active, PocketAt (A i) (fun p => g p i) p

abbrev Sound : Prop := A.SoundAt (fun _ => g) ()

end Album

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
