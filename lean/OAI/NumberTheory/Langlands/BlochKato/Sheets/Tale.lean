module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Foot
public import OAI.Analysis.Langlands.Age.Support
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Part
public import OAI.NumberTheory.Langlands.BlochKato.CurveBasic

/-!
# Diagonal and relay tilt tales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Analysis.Langlands

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}

def nib (B : Surface G) : Submodule ℝ B.D where
  carrier := {d | (B.age d).Compact}
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, map_zero, map_add, map_smul] using Age.Compact.zero
  add_mem' {x y} h k := by
    simpa only [Set.mem_ofPred_eq, map_zero, map_add, map_smul] using Age.Compact.add h k
  smul_mem' c _ h := by
    simpa only [Set.mem_ofPred_eq, map_zero, map_add, map_smul] using Age.Compact.smul h c

abbrev Nib (B : Surface G) := ↥(nib B)

def Nib.foot (d : Nib B) (z : PhasePair G p) (s : ℝ) := B.foot z s d.val

lemma Nib.compact (d : Nib B) : (B.age d.val).Compact := d.property

instance : IsDirectedOrder (Nib B) := by
  constructor
  intro d e
  have h : (B.age (d.val ⊔ e.val)).Compact := by
    have e : B.age (d.val ⊔ e.val) = B.age d.val ⊔ B.age e.val := B.age.map_sup' ..
    rw [e]; exact d.compact.sup (Nib.compact _)
  exact ⟨⟨_,h⟩, show d.val ≤ d.val ⊔ e.val from le_sup_left,
    show e.val ≤ d.val ⊔ e.val from le_sup_right⟩

variable {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q U : Part E}

/-- Measurable up to completion, bounded. -/
structure Light {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (f : PhasePair G p → X) : Prop where
  meas : AEMeasurable f (legMeasure G p)
  bounded : ∃ s, IsCompact s ∧ Set.range f ⊆ s

def Through (r : m.Index) (f : m.Index → ℝ) :=
  ∃ a, ∀ s, s ≤ r → f s = a * s.val

abbrev tune (m : Mesh) : (m.Index → ℝ) ≃ₗ[ℝ] Curve m := Curve.valueEquiv.symm

structure Mappe (P : Part E) (α : Type) where
  s : Stencil E
  ok : P.Carries s
  val : s.I → α

def Mappe.product {α} [Add α] (w : P.Connect Q U)
    (a : Mappe P α) (b : Mappe Q α) : Mappe U α where
  s := (w.cross a.ok b.ok).pair
  ok := w.pair a.ok b.ok _
  val i := a.val i.1 + b.val i.2

def Mappe.mean (a : Mappe P ℝ) := a.s.avg a.val

def Mappe.original (d : Mappe P (Nib B)) (z : PhasePair G p) (s : m.Index) :
    Mappe P ℝ := ⟨_, d.ok, fun i => (d.val i).foot z s.val⟩

structure Tale (B : Surface G) (p : Nat.Primes) (m : Mesh) (P : Part E) where
  /-- Original split comparison: cell scalar divisors. -/
  start : Mappe P (Nib B)
  /-- Flag of pole orders relative to free. -/
  color : PhasePair G p → m.Index → Mappe P ℝ
  /-- Twice budget density. -/
  twice : PhasePair G p → ℝ

namespace Tale

/-- Independent products of blocks, via a binary grouping tree.
The three stencils here (original product, tilt product, phase-dependent product flag)
are just the ordinary meet grids. -/
def product (w : P.Connect Q U) (a : Tale B p m P) (b : Tale B p m Q) :
    Tale B p m U where
  start := Mappe.product w a.start b.start
  color z s := Mappe.product w (a.color z s) (b.color z s)
  twice z := a.twice z + b.twice z

/-- Score perturbation: vector of changes on the mesh, indexed by phase and chamber. -/
abbrev Change (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (p : Nat.Primes) (m : Mesh) (S : Stencil E) :=
  PhasePair G p → S.I → m.Index → ℝ

variable {S : Stencil E}

def price (h : Change G p m S) (z : PhasePair G p) :=
  S.avg (fun i => ‖tune m (h z i)‖^2)

/-- Outside the piece H one just needs measurability and boundedness. -/
structure Even (H : Set (PhasePair G p)) (h : Change G p m S) : Prop where
  light (i s) : Light (fun z => h z i s)
  center (z) (hz : z ∈ H) (s) : S.avg (fun i => h z i s) = 0

/-- Diagonal change on a wire (or more generally any one split). -/
def diagonal (d : Mappe P (Nib B)) (h : Change G p m d.s) : Tale B p m P where
  start := d
  color z s := ⟨_, d.ok, fun i => (d.val i).foot z s.val + h z i s⟩
  twice := price h

/-- A relay block.

W is a coarsening on which the old pole scores through the stop are given by a
fixed flag (scores varying but ordered). E.g. take an ordering of the source
indices decreasing in score on this phase part (breaking ties), and the cumulative
flag.

S is the new flag, on the same block; it can mix the coordinates of d arbitrarily.
`cross` (grid law) is automatic for two chains (`Stencil.Chain.cross`).
-/
structure Relay (B : Surface G) (p : Nat.Primes) (m : Mesh) (P : Part E) where
  d : Mappe P (Nib B)
  r : m.Index
  W : Stencil E
  π : d.s.Collapse W
  S : Stencil E
  ok : P.Carries S
  cross : W.Cross S
  h : Change G p m S

variable (b : Relay B p m P)

/-- Use through the stop, where the choice of lift doesn't matter. -/
def Relay.score (z : PhasePair G p) (s : m.Index) (w : b.W.I) :=
  (b.d.val ((b.π.onto w).choose)).foot z s.val

def Relay.tale : Tale B p m P where
  start := b.d
  color z s := if s ≤ b.r then
    ⟨b.cross.pair, (b.d.ok.push b.π).pair b.ok _,
      fun i => b.score z s i.1 + b.h z i.2 s⟩
    else b.d.original z s
  twice := price b.h

structure Relay.Valid (H : Set (PhasePair G p)) (a : Nib B) : Prop where
  split : b.d.s.Split
  ordered (z) (hz : z ∈ H) (s) (l : s ≤ b.r) {i j} (k : b.π.cell i ≤ b.π.cell j) :
    (b.d.val j).foot z s.val ≤ (b.d.val i).foot z s.val
  even : Even H b.h
  anti (z) (hz : z ∈ H) : Antitone (b.h z)
  stopped (z) (hz : z ∈ H) (i s) (l : b.r ≤ s) : b.h z i s = 0
  /-- A dominating scalar (in the MS take maxima of scores in the input). -/
  upper (i) : b.d.val i ≤ a
  linear (z) (hz : z ∈ H) (i) :
    Through b.r (fun s => a.foot z s.val - (b.d.val i).foot z s.val)

inductive Built (H : Set (PhasePair G p)) : {P : Part E} → Tale B p m P → Prop
  | diag {P : Part E} (d : Mappe P (Nib B)) (sp : d.s.Split) {h : Change G p m d.s}
      (v : Even H h) : Built H (diagonal d h)
  | relay {P : Part E} {b : Relay B p m P} {a : Nib B} (v : b.Valid H a) : Built H b.tale
  | prod {P Q U : Part E} (w : P.Connect Q U) {a : Tale B p m P} {b : Tale B p m Q} :
      Built H a → Built H b → Built H (product w a b)

end Tale

end OAI.NumberTheory.Langlands.BlochKato.Sheets
