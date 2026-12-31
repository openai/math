module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Offer
public import OAI.NumberTheory.Langlands.Base.PalettesBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationAPI
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Foundation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Resonate

/-!
# Load a hub from a paired reed
Projection carries resonance and synchronization to every child.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open First OrdFrame Arith

variable {o : OrdFrame} {T : PlaceTower}
  {M : Machine o T} {B : Base} [B.Regular] [Full B.R]
  {k : ℕ} {m : o.Axes} {W : o.Width}

omit [B.Regular] in
private theorem supplied (h : M.Offer B) : M.Supplied B := by
  intro n m W hm hw
  obtain ⟨X, P, hp⟩ := h.scalar n m W hm hw 1 one_pos
  exact ⟨X, P, hp.neutral, hp.admits, hp.resonant _⟩

variable [WidthTheory]

theorem offer_full (h : M.Offer B) : M.Full :=
  (WidthTheory.upgrade h.medium h.primed (supplied h)).1

variable [ResonanceTheory] [HaveCanSpec] [GroupingSpec B.R]

theorem Hub.foundation_of_sync {x : Hub B.R}
    {P : ScorePair (M.Slab (T.K k) m W) x.X.Cut}
    (fullM : M.Full) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hn : x.X.Neutral)
    (hr : P.Resonant (M.ar k) _ (B.pal (T.K k)) x.X)
    (hc : x.Covers (T.K k))
    (hf : (x.reed (T.K k)).Full (P.ratio * m.r (T.K k)) W.w)
    (hs : (M.reed (T.K k) m W).Sync (x.reed (T.K k)) P) :
    x.Foundation B.pal (.Iic (T.K k)) (P.ratio * m.r (T.K k)) W.w := by
  have h := (WidthTheory.works fullM hm hw hn hr hc hf hs).1
  apply foundation h (B.palGood.mono (Set.subset_univ _) (show (⊥ : GField) ≤ _ from bot_le))
  intro w i hi hw'
  obtain ⟨U, rfl⟩ : ∃ U : o.Width, U.w = w := ⟨_, width_w hw'.le⟩
  have hD : (M.reed (T.K k) m W).Valid _ _ := fullM.toSlots.valid hm hw
  have hp := M.epic_rad (F := T.K k) (m := m) hi
  have hq := x.projG_epic i
  have hk : P.cut (M.gen.map (rad (T.K k) m W U i)).ker (x.projG i).ker := by
    rw [M.rad_ker hi, ker_projG h.toValid hi.nn]
    exact hs.index hD hf.toValid hi.nn
  have hn' := child_neutral h.toValid hi.nn
  have hD' : (M.reed (T.K k) m U).Valid _ _ := fullM.toSlots.valid hm hw'
  obtain ⟨P', eq, res, full, sync⟩ := resonate hr (M.flat k)
    (fun _ => HaveCanSpec.good _) hn hn' hp hq
    ⟨_, rfl⟩ ⟨_, x.proj_epic i, rfl⟩ hk
    hs hD hf hD' hi.nn (fullM.toSlots.steps hi) (x.reed_child _ _)
  rw [← eq]
  exact WidthTheory.works fullM hm hw' hn' res (hc.child i) full sync

/-- Load a full active hub at multiplier one. -/
theorem load {X : B.R.Bundle} {P : ScorePair (M.Slab (T.K k) m W) X.Cut}
    (h : M.Offer B) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hr : M.Return B k m W (m.r (T.K k))⁻¹ X P) :
    ∃ E : Reed (T.K k) X.Cut, E.Full 1 W.w ∧
      (M.reed (T.K k) m W).Sync E P ∧
      (Hub.ofReed X E).Foundation B.pal (.Iic (T.K k)) 1 W.w := by
  have fullM := offer_full h
  obtain ⟨E, hf, hs⟩ := hr.admits.exists_sync (fullM.toSlots.valid hm hw)
  have e : P.ratio * m.r (T.K k) = 1 := by
    rw [hr.ratio, inv_mul_cancel₀ (m.r_pos hm _).ne']
  rw [← e]
  refine ⟨E, hf, hs, Hub.foundation_of_sync fullM hm hw hr.neutral
    (hr.resonant k) (Hub.covers_ofReed X E) ?_ ?_⟩ <;>
      rwa [Hub.reed_ofReed]

theorem offer_foundation (h : M.Offer B) (k : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ x : Hub B.R, x.Foundation B.pal (.Iic (T.K k)) 1 w := by
  obtain ⟨W, rfl⟩ : ∃ W : o.Width, W.w = w := ⟨_, width_w hw.le⟩
  have hm : 0 < o.stdAxes.ρ := one_pos
  obtain ⟨X, P, hp⟩ := h.scalar k o.stdAxes W hm hw _
    (inv_pos.mpr (o.stdAxes.r_pos hm (T.K k)))
  obtain ⟨E, _, _, hf⟩ := load h hm hw hp
  exact ⟨_, hf⟩

theorem offer_neutrals (h : M.Offer B) (r : ℝ) (hr : 0 < r) :
    ∃ X : B.R.Bundle, X.Neutral ∧ X.rank = r := by
  obtain ⟨x, hx⟩ := offer_foundation h 0 hr
  exact ⟨x.X, hx.works.neutral, hx.works.rank.trans (one_mul _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
