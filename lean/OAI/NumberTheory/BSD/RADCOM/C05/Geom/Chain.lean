module

public import OAI.NumberTheory.ShaFiniteness.Flags.Interval
public import OAI.NumberTheory.ShaFiniteness.Flags.Product
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.RADCOM

/-- Chain of cuts, viewed as an ordered list of consecutive intervals in the lattice,
from ⊥ to ⊤. Uses a small index type; steps of length zero allowed. -/
structure FChain (L : Type*) [PartialOrder L] [BoundedOrder L] where
  ι : Type
  [finite : Fintype ι]
  [order : LinearOrder ι]
  lo : ι → L
  hi : ι → L
  le (i) : lo i ≤ hi i
  disjoint {i j} : i < j → hi i ≤ lo j
  telesc (f : L → ℝ) : ∑ i, (f (hi i) - f (lo i)) = f ⊤ - f ⊥

attribute [instance] FChain.finite FChain.order

/-- Unweighted product of rank lattices with d₁ metric. -/
abbrev RProd {ι : Type*} (L : ι → Type*) := WProd L (fun _ => ⟨1, zero_lt_one⟩)

namespace FChain

section

variable {L : Type*} [PartialOrder L] [BoundedOrder L] (c d : FChain L)

instance fact (i : c.ι) : Fact (c.lo i ≤ c.hi i) := ⟨c.le i⟩

abbrev Layer (i : c.ι) : Type _ := Set.Icc (c.lo i) (c.hi i)

/-- All steps have positive mass. -/
def Strict : Prop := ∀ i, c.lo i < c.hi i

/-- `d` refines `c`, with prescribed map on layers (unique for strict chains). -/
structure Refine where
  parent : d.ι → c.ι
  mono : Monotone parent
  lo_le (i) : c.lo (parent i) ≤ d.lo i
  le_hi (i) : d.hi i ≤ c.hi (parent i)
  telesc (j : c.ι) (f : L → ℝ) :
    ∑ i with parent i = j, (f (d.hi i) - f (d.lo i)) = f (c.hi j) - f (c.lo j)

end

variable {L : Type*} [RankLat L] (c : FChain L)

def mass (i : c.ι) := len (c.hi i) - len (c.lo i)

/-- Graded rank lattice. -/
abbrev Gr := RProd c.Layer

/-- Grade of a cut. -/
def grade (U : L) : c.Gr := WProd.mk fun i =>
  ⟨c.lo i ⊔ c.hi i ⊓ U, le_sup_left, sup_le (c.le i) inf_le_left⟩

/-- Grade of a flag. -/
def gradeF : F L → F c.Gr := pushF c.grade

/-- Graded cut can be concatenated if using any later entry entails filling all earlier. -/
def CanCat (U : c.Gr) : Prop :=
  ∀ i j, i < j → U i = ⊤ ∨ U j = ⊥

/-- Graded flag can be concatenated if scores already in order by layers. -/
def CanCatF (x : F c.Gr) : Prop := ∀ t, c.CanCat (cut x t)

/-- Concatenate graded cut. Use only when `CanCat`. -/
def cat (U : c.Gr) : L := ⨆ i, ⨆ (_ : U i ≠ ⊥), (U i : L)

/-- Concatenate graded flag. Use only when `CanCatF`. -/
def catF : F c.Gr → F L := pushF c.cat

/-- Flag from scores per layer (use for antitone scores). -/
def flag (s : c.ι → ℝ) : F L :=
  assemble (F L) fun t => ⨆ i, ⨆ (_ : t ≤ s i), c.hi i

variable {c d : FChain L}

/-- Transport from one grading to a refinement. -/
def Refine.tr (r : Refine c d) (U : c.Gr) : d.Gr :=
  WProd.mk fun i => d.grade (U (r.parent i) : L) i

/-- Transport flags from one grading to a refinement. -/
def Refine.trF (r : Refine c d) : F c.Gr → F d.Gr := pushF r.tr

end FChain
end OAI.NumberTheory.BSD.RADCOM
