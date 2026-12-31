module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Bouquet
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Decreasing limits of binary joins, pointwise
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

open RankMetric

theorem sup_decreasing {B : Bouquet} {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {x y : ι → B.Crown} (hx : Antitone x) (hy : Antitone y) :
    (⨅ i, x i) ⊔ (⨅ i, y i) = ⨅ i, x i ⊔ y i := by
  funext w
  let := Ranked.metricSpace (B.Leaf w)
  have h : Antitone fun i => x i w := fun _ _ h => hx h w
  have k : Antitone fun i => y i w := fun _ _ h => hy h w
  simp only [Pi.sup_apply, iInf_apply]
  exact tendsto_nhds_unique
    ((tendsto_atTop_iInf h).sup_nhds (tendsto_atTop_iInf k))
    (tendsto_atTop_iInf (h.sup k))

end OAI.NumberTheory.Langlands.BlochKato.Square
