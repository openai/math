module

public import OAI.NumberTheory.Langlands.ED.Mix.Scene
public import OAI.NumberTheory.Langlands.ED.Mix.Sandwich
public import OAI.NumberTheory.Langlands.ED.Mix.Displays
import OAI.NumberTheory.Langlands.ED.Mix.AmbientBobbin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! # Normalized scene -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix.Scene
open ArithmeticIntersections FundamentalCurve Arith
open scoped Ac

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

private theorem map_recoil (X S P Y : R.Bundle) :
    (((X.tensor S).tensor P).tensor Y).map (((X.tensor P).tensor Y).tensor S)
      (recoil ..).hom = (recoil X.gen S.gen P.gen Y.gen).hom := by
  simp only [recoil, IsoA.trans, IsoA.tensor, IsoA.refl]
  erw [Bundle.map_seq _ (((X.tensor P).tensor S).tensor Y), Bundle.map_tensor,
    map_swap, map_swap, Bundle.map_aid]
  rfl

variable (D : Scene s)

local notation "S" => l.slots.slot w g

section
variable (l w g)

def jetLow : (D.deck.tensor S).Cut := train _ _ (D.left l w g)

def jetHigh : (D.deck.tensor S).Cut :=
  stop (D.left l w g) (D.both l w g) D.b

end

theorem display {Y : Patch R} {x : Y.V.Cut}
    (h : Displays Y x (D.raw l w g) (D.rawLow l w g) (D.rawHigh l w g)) :
    Displays Y x (D.deck.tensor S) (D.jetLow l w g) (D.jetHigh l w g) := by
  unfold jetLow jetHigh
  erw [← recoil_fringe, ← recoil_crosscut, ← map_recoil D.C S D.E D.Y]
  exact h.transport _

def factor := D.Y.rank + 2 * D.Y.rank * D.E.rank

theorem edge (fits : D.jetLow l w g ≤ D.jetHigh l w g)
    {p q : (S).Cut} (h : p ≤ q) (z : TimeGroup G) {e : ℝ}
    (dx : dist (pane p q (D.left l w g))
      (pane p q (veil _ (s.act D.C z D.x))) ≤ e)
    (da : dist (pane p q (D.both l w g))
      (pane p q (veil _ (s.act (D.C.tensor D.E) z D.a))) ≤ e) :
    gap (pane p q (veil _ (D.low z))) (pane p q (D.jetHigh l w g)) +
      gap (pane p q (D.jetHigh l w g)) (pane p q (veil _ (D.high z))) ≤
      D.factor * e :=
  sandwich h fits dx da

end OAI.NumberTheory.Langlands.ED.Mix.Scene
