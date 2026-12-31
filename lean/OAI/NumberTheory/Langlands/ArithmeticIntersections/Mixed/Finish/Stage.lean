module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Viewpoint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Load
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Load
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Viewpoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI
import OAI.NumberTheory.Langlands.Medium

/-!
# Stage closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open Arith First

theorem diagram_of_return {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {B : Base}
    [B.Regular] [Full B.R]
    {k : ℕ} {m : o.Axes} {W : o.Width} {X : B.R.Bundle}
    {P : ScorePair (M.Slab (T.K k) m W) X.Cut}
    (h : M.Full) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hr : M.Return B k m W (m.r (T.K k))⁻¹ X P) :
    ∃ E : Reed (T.K k) X.Cut, E.Full 1 W.w ∧
      (M.reed (T.K k) m W).Sync E P ∧
      DiagramOn B (Hub.ofReed X E) (.Iic (T.K k)) W.w := by
  obtain ⟨E,hf,hs⟩ := hr.admits.exists_sync (h.toSlots.valid hm hw)
  have t := (load_reed h hm hw hr.neutral (hr.resonant k) hf hs).2
  have e : P.ratio * m.r (T.K k) = 1 := by
    rw [hr.ratio, inv_mul_cancel₀ (m.r_pos hm _).ne']
  rw [e] at hf t
  have bot : ⊥ ≤ T.K k := bot_le
  exact ⟨E, hf, hs, t.toRooted, viewpoint.render B t.works bot,
    fun hi => viewpoint.render B (t.child hi) bot⟩

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
