module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval
public import OAI.NumberTheory.ShaFiniteness.Flags.Convex
public import OAI.NumberTheory.ShaFiniteness.Direct.Step
public import OAI.NumberTheory.ShaFiniteness.Direct.Simple

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

universe u
variable {L : Type u} [RankLat L]

/-- Finite product with sum lengths. -/
abbrev LatPi {ι : Type*} (M : ι → Type*) :=
  WProd M (fun _ => ⟨1, one_pos⟩)

/-- An exhaustion by successive intervals, repetitions allowed.
`I` indexes **steps**, not vertices. `tele` expresses telescoping,
so implicitly there must be no gaps before, after or between steps. -/
structure Grading (L : Type*) [RankLat L] where
  I : Type
  [linearOrder : LinearOrder I]
  [fintype : Fintype I]
  lo : I → L
  hi : I → L
  le (i) : lo i ≤ hi i
  before : ∀ {i j}, i < j → hi i ≤ lo j
  tele (f : L → ℝ) : ∑ i, (f (hi i) - f (lo i)) = f ⊤ - f ⊥

attribute [instance] Grading.linearOrder Grading.fintype

namespace Grading

variable (g : Grading L)

abbrev Cell (i : g.I) : Type u := Set.Icc (g.lo i) (g.hi i)

instance (i : g.I) : Fact (g.lo i ≤ g.hi i) := ⟨g.le i⟩

/-- Graded lattice. -/
abbrev Gr := LatPi g.Cell

/-- Graded pieces of a cut. -/
def grade (x : L) : g.Gr :=
  WProd.mk fun i => ⟨g.lo i ⊔ (g.hi i ⊓ x), le_sup_left, sup_le (g.le i) inf_le_left⟩

/-- Scorewise grading. -/
def gradeF : F L → F g.Gr := pushF g.grade

/-- A cut is on the chain (a vertex). -/
def Vertex (x : L) : Prop := x = ⊥ ∨ ∃ i, x = g.hi i

/-- A cut comparable to the grading chain. -/
def Aligned (x : L) : Prop := ∀ i, x ≤ g.hi i ∨ g.hi i ≤ x

/-- A cell tuple proceeding in order. -/
def Ordered (x : g.Gr) : Prop :=
  ∀ ⦃i j⦄, i < j → x i = ⊤ ∨ x j = ⊥

/-- Concatenate ordered graded pieces. Also defined on unordered tuples. -/
def concat (x : g.Gr) : L := ⨆ i, ⨆ (_ : x i ≠ ⊥), (x i : L)

def AlignedF (x : F L) : Prop := ∀ t, g.Aligned (cut x t)
def OrderedF (x : F g.Gr) : Prop := ∀ t, g.Ordered (cut x t)

/-- Concatenate ordered flags. -/
def concatF : F g.Gr → F L := pushF g.concat

/-- Assign nonincreasing scores to chain steps. -/
def flag (s : g.I → ℝ) : F L :=
  assemble _ fun t => ⨆ i, ⨆ (_ : t ≤ s i), g.hi i

end Grading

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Blocks

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

/-- Width as function of sector charges, in unnormalized units. -/
def width (x : F L) (c : ι → ℝ) : ℝ :=
  -pair x (b.flag c) - pair x (b.flag (-c))

open scoped symmDiff in
/-- Sector signs acting by length-preserving lattice automorphisms.
`meet_act` holds in the categorical setting since the intersection is
sign-stable, thus decomposes by the two projectors. -/
structure Signs where
  act : Set ι → RIso L L
  act_xor (s t) : act (s ∆ t) = act s * act t
  meet_act (s) (A : L) :
    A ⊓ act s A = (b.mask s ⊓ A) ⊔ (b.mask sᶜ ⊓ A)

end OAI.NumberTheory.ShaFiniteness.Blocks
