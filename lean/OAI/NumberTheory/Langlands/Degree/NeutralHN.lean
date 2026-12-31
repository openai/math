module

public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Slope bounds after adding neutral degree
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {D E : Degree L} {a b : ℝ} {f : Score L}

lemma le_hn_level {u : L} (h : ∀ v ≤ u, D.net a v ≤ D.net a u) : u ≤ D.hn.ge a := by
  have h₀ := h _ bot_le
  rw [net_bot] at h₀
  have H : D.IsOpt a (u ⊔ D.hn.ge a) := by
    apply (D.net_le_profit ..).antisymm
    have hs := D.net_supermod a u (D.hn.ge a)
    rw [net_hn_ge] at hs
    rw [← (EReal.addLECancellable_coe (D.net a u).toReal).add_le_add_iff_left,
      EReal.coe_toReal (D.net_ne_top a u) ((by simp : (⊥:EReal) < 0).trans_le h₀).ne']
    rw [add_comm _ (D.net a (_ ⊓ _))] at hs
    exact hs.trans (add_le_add (h _ inf_le_left) le_rfl)
  exact le_sup_left.trans H.le_hn_ge

omit [CutOK L] in
lemma Neutral.add_total (h : D.Neutral) (E : Degree L) :
    (D + E).total = E.total := by
  apply EReal.coe_eq_coe_iff.mp
  rw [coe_total, coe_total, add_apply, h.2, zero_add]

lemma Neutral.add_hn (h : D.Neutral) (hE : E.hn.InRange a b) :
    (D + E).hn.InRange a b := by
  have hm (u) : (D + E) u ≤ E u := by
    simpa using add_le_add (h.1 u) (le_refl (E u))
  rw [Score.InRange, hn_le_constant_iff, constant_le_hn_iff] at hE ⊢
  rw [h.add_total]
  exact ⟨fun u => (hm u).trans (hE.1 u), fun u => (hm u).trans (hE.2 u)⟩

lemma Neutral.tilt_range (h : D.Neutral) (hf : f.InRange a b) :
    (D + f.degree).hn.InRange a b :=
  h.add_hn (by rwa [Score.hn_degree hf.bounded.l2.l1])

lemma Neutral.tilt_bounded (h : D.Neutral) (hf : f.Bounded) :
    (D + f.degree).hn.Bounded :=
  let ⟨_,_,hr⟩ := hf
  (h.tilt_range hr).bounded

lemma Neutral.tilt_mean (h : D.Neutral) (hf : f.L1) :
    (D + f.degree).hn.mean = f.mean := by rw [mean_hn, h.add_total, Score.degree_total hf]

end OAI.NumberTheory.Langlands.Degree
