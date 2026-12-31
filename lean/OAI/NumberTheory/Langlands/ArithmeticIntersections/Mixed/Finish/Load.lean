module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Load
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Width
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

/-!
# Load closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open First OrdFrame Arith

theorem load {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {B : Base} [B.Valid]
    {k : ℕ} {m : o.Axes} {W : o.Width} {X : B.R.Bundle}
    {P : ScorePair (M.Slab (T.K k) m W) X.Cut}
    (h : M.Offer B) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hr : M.Return B k m W (m.r (T.K k))⁻¹ X P) :
    Palettes.Good B.pal (.Iic (T.K k)) ∧
      ∃ E : Reed (T.K k) X.Cut, E.Full 1 W.w ∧
        (M.reed (T.K k) m W).Sync E P ∧
        (Hub.ofReed X E).Foundation B.pal (.Iic (T.K k)) 1 W.w := by
  let := widthTheory
  let := resonanceTheory
  let := HaveCanSpec.proved
  let := Arith.haveGroupingKit
  exact ⟨B.palGood.mono (Set.subset_univ _) (show ⊥ ≤ T.K k from bot_le), Mixed.load h hm hw hr⟩

/-- Reading paired stages also over the regular full bases before EC. -/
theorem load_reed {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {B : Base}
    [B.Regular] [Full B.R]
    {k : ℕ} {m : o.Axes} {W : o.Width} {X : B.R.Bundle} {E : Reed (T.K k) X.Cut}
    {P : ScorePair (M.Slab (T.K k) m W) X.Cut}
    (h : M.Full) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hn : X.Neutral)
    (hr : P.Resonant (M.ar k) _ (B.pal (T.K k)) X)
    (hf : E.Full (P.ratio * m.r (T.K k)) W.w)
    (hs : (M.reed (T.K k) m W).Sync E P) :
    Palettes.Good B.pal (.Iic (T.K k)) ∧
      (Hub.ofReed X E).Foundation B.pal (.Iic (T.K k)) (P.ratio * m.r (T.K k)) W.w := by
  let := widthTheory
  let := resonanceTheory
  let := HaveCanSpec.proved
  let := Arith.haveGroupingKit
  refine ⟨B.palGood.mono (Set.subset_univ _) (show ⊥ ≤ T.K k from bot_le),
    Hub.foundation_of_sync h hm hw hn hr (Hub.covers_ofReed X E) ?_ ?_⟩ <;>
    rwa [Hub.reed_ofReed]

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
