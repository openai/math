module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Slot
public import OAI.NumberTheory.Langlands.BlochKato.Stitch
public import OAI.NumberTheory.Langlands.CellFrame.FramePoint

/-!
# Finite cloth patterns

Short age lanes; on each lane, external scores given on a finite
cell frame. `lift` is chosen large enough so all stitched ages, which
will impose **negative** conditions in square models, are nonnegative.
`width` is a chosen upper bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Analysis.Langlands

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (E : Type) [CompleteLattice E]

structure Cloth (ι : Type) where
  age : ι → Age G
  I : ι → Type
  [fintype : ∀ j, Fintype (I j)]
  frame : ∀ j, CellFrame E (I j)
  val : ∀ j, I j → ℝ
  lift : ι → ℝ
  width : ι → ℝ

attribute [instance] Cloth.fintype

namespace Cloth

variable {G E} {ι : Type} (x : Cloth G E ι)

def pin (j : ι) : Stitch G E where
  I := x.I j
  frame := x.frame j
  cap := x.width j • x.age j
  f u := (x.lift j - x.val j u) • x.age j

def stitches [Fintype ι] : Stitches G E where
  ι := ι
  pin := x.pin

/-- Age with amplitudes. `span i c` uses horizontal orientation
when viewing vertically along direction `i`. -/
def span [Fintype ι] (i : Bool) (c : ι → ℝ) : Age G :=
  Stitch.turn (!i) (∑ j, c j • x.age j)

variable [Ranked E] [CutOK E]

def temp (j : ι) : Score2 E := (x.frame j).point (x.val j)


structure Valid : Prop where
  nn (j) : 0 ≤ x.age j
  short (j) : Surface.Short (x.age j)
  sep : Pairwise fun j j' => x.age j ⊓ x.age j' = 0
  center (j) : (x.temp j).mean = 0
  lift (j) : x.lift j ∈ Set.Icc 0 (x.width j)
  bound (j u) : x.lift j - x.val j u ∈ Set.Icc 0 (x.width j)

end Cloth
end Descent
end OAI.NumberTheory.Langlands.BlochKato
