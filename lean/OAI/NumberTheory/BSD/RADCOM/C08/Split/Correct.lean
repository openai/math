module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Test
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Sync
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueTask
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs

/-!
# Test correction lemma
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet MeasureTheory

section
variable {C : Sheet} [C.Tensor] {B H X : C.Ob}

abbrev colHost (B H : C.Ob) := B * (H * H)

variable [C.Rectangle] [C.Length] [C.Ranked]
  {K : Type*} [MetricSpace K] [Group K] [MeasurableSpace K]

/-- Link through one column. Use for bipartite tests. -/
def link (T : Label (B * B * H).End K) : Label (pairHost B H).End K :=
  (((Slot.test₁ B H).lab T).pair ((Slot.test₂ B H).lab T)).map fun x => x.1 * x.2⁻¹

/-- Mean distance under joint label. Use for commuting labels. -/
def meanDist (L M : Label X.End K) : ℝ :=
  ∫ x, dist x.1 x.2 ∂(L.pair M).prob

def rectComm (L : Label (pairHost B H).End K) : Prop :=
  ((Slot.right _ (colHost B H)).lab L).Commutes
    ((Slot.mid (B * B) (colHost B H) _).lab L)

def defect (L : Label (pairHost B H).End K) : ℝ :=
  meanDist ((Slot.right _ (colHost B H)).lab L)
    ((Slot.mid (B * B) (colHost B H) _).lab L)


def Corrected (ε : ℝ) (L : Label (pairHost B H).End K) : Prop :=
  ∃ Z : Label (B * B).End K, ((Slot.right (B * B) (colHost B H)).lab Z).Commutes L ∧
    meanDist ((Slot.right (B * B) (colHost B H)).lab Z) L ≤ ε ∧
    ∃ (D : C.Ob) (f : C.Arr) (Y : Label (D * D).End K),
      (f :ₒ D ⟶ B) ∧ f.Mono ∧ (1 - ε) * B.rk ≤ D.rk ∧
      Y.Intertwines Z (f * f) ∧ Y.IsCocycle
end

/-- If bipartite tests have low rectangle defect, produce a true cocycle
on a summand of high mass, close to the link through a column. -/
class CorrectTask : Prop where
  correct (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] [Splitting C] (tail : Tail C)
    (K : Type) [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (align : Exchange.Alignable K) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {B H : C.Ob}, 0 < B.rk → 0 < H.rk →
    ∀ T : Label (B * B * H).End K, Test T →
    rectComm (link T) ∧ (defect (link T) ≤ δ → Corrected ε (link T))

end OAI.NumberTheory.BSD.RADCOM.Split
