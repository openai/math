module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Edges
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.NetDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09
open Sheet
open scoped Classical

/-- Tape data at every width. -/
structure Weaver (W : Coh) (G : QGroup) where
  spool : ℝ → W.C.Ob
  ker : ℝ → Profile G → W.G.Cut
  second : ℝ → Profile G → W.G.Cut
  maskBase : ℝ → ℝ → ℝ → W.G.Cut

namespace Weaver
variable {W : Coh} {G : QGroup} (L : Weaver W G)

/-- Product description: name each factor with a distinct color and
give it a width (before clipping). -/
@[ext] structure Cloth (_L : Weaver W G) (ι : Type) where
  color : ι ↪ ℝ
  width : ι → ℝ

def base (w : ℝ) : Kernel W G :=
  ⟨L.spool w, L.ker w, max w 0, 1⟩

def shadeBase (w : ℝ) : Kernel W G :=
  ⟨L.spool w, L.second w, max w 0, 1⟩

section Slot
variable [W.Strict]

/-- Tape, tagged with color `c`. -/
def tape (c w : ℝ) : Kernel W G := (L.base w).tag c

/-- Second generation tape, differing only on kernel assignments. -/
def shade (c w : ℝ) : Kernel W G := (L.shadeBase w).tag c

/-- Mask at a half-open portion. -/
def mask (c w l r : ℝ) : W.G.Cut :=
  ((W.η.ob (L.spool w)).enter c).map (L.maskBase w l r)

end Slot

variable {L}

/-- Two sublists form a partition. -/
structure Divides {ι J K : Type} (f : J ↪ ι) (g : K ↪ ι) : Prop where
  disj : ∀ j k, f j ≠ g k
  cover : ∀ i, i ∈ Set.range f ∨ i ∈ Set.range g

/-- Remaining vertices at a star center. -/
structure Removes {ι J : Type} (i : ι) (f : J ↪ ι) : Prop where
  ne : ∀ j, f j ≠ i
  cover : ∀ k, k ≠ i → k ∈ Set.range f

/-- All indices, as a finite set. -/
def indices (ι : Type) [Finite ι] : Finset ι := Set.toFinite Set.univ |>.toFinset

/-- Product over all indices. -/
def batch {ι : Type} [Finite ι] {M : Type*} [Monoid M] (X : ι → M) : M :=
  (indices ι).ten X

namespace Cloth
variable {ι J : Type} (c : L.Cloth ι)

def pull (f : J ↪ ι) : L.Cloth J :=
  ⟨f.trans c.color, c.width ∘ f⟩

def erase (i : ι) : L.Cloth {j // j ≠ i} :=
  c.pull (.subtype _)

def erase₂ (i j : ι) : L.Cloth {k // k ≠ i ∧ k ≠ j} :=
  c.pull (.subtype _)

def recolor (d : ι ↪ ℝ) : L.Cloth ι :=
  ⟨d, c.width⟩

variable [W.Strict]

def slot (i : ι) : Kernel W G :=
  L.tape (c.color i) (c.width i)

def shade (i : ι) : Kernel W G :=
  L.shade (c.color i) (c.width i)

def mask (i : ι) (l r : ℝ) : W.G.Cut :=
  L.mask (c.color i) (c.width i) l r

variable [Finite ι]

/-- Product of tapes. -/
def obj : W.C.Ob := batch fun i => (c.slot i).obj

/-- Its full cut. -/
def full : W.G.Cut := (W.η.ob c.obj).full

/-- A diagonal constraint as a cylinder on the product. For distinct indices only. -/
def edge (i j : ι) (P : Profile G) : W.G.Cut :=
  (c.slot i).diag (c.slot j) P * (c.erase₂ i j).full

/-- Section. -/
def sec (E : Edges ι (Profile G)) : W.G.Cut :=
  meets c.full fun ij : {ij : ι × ι // ij.1 ≠ ij.2} =>
    c.edge ij.1.1 ij.1.2 (E ij.1.1 ij.1.2)

/-- Product of slot kernels. -/
def kernels (F : ι → Profile G) : W.G.Cut :=
  batch fun i => (c.slot i).ker (F i)

/-- Product of second generation kernels. -/
def shades (F : ι → Profile G) : W.G.Cut :=
  batch fun i => (c.shade i).ker (F i)

/-- Net on the product of tapes with given cut imposed. -/
def net (M : W.G.Cut) : KNet W G ι where
  obj := c.obj
  mask := M
  tape := c.slot
  side i := (c.erase i).obj
  arrow _ := (W.η.ob c.obj).id

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
