module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.InterpProof


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.WX

open P2 Log SharedCat

variable {C : Context} (W : WX C)

/-- Strict scalar interpolation in a window. -/
theorem interpolation
    (hb : W.b.Bounded)
    (hs : ∀ j, Set.Infinite {x : ℝ | x ∈ C.model.axes ∧ C.model.pool x ⊆ W.support j})
    (i : W.I) (p : Cut W.L) (a t : ℝ) (h : a ≤ t) (m : ℕ)
    (hp : ∀ j, p.val j = m • Leg.band a t)
    (P : Pole) (hP : 0 < C.R.b + P.width)
    (d : W.T)
    (hd : d = LegTwist.base W.ref + LegTwist.unary i (Ctrl.const _ P)) :
    let f := (Γmap (QSlot.π (W.XG (.clear _) 1) [LegTwist.legCut i p])).app d
    (C.R.b + P.width < m * (Real.exp t - Real.exp a) → IsSplitMono f) ∧
    (m * (Real.exp t - Real.exp a) < C.R.b + P.width → IsSplitEpi f) := by
  exact W.interpolation_impl hb hs i p a t h m hp P hP d hd

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
