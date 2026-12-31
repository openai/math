module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Offer
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Book
import OAI.ArithmeticGeometry.Langlands.Viaduct.Joint.Pair
import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Stamp
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Fairness is the test criterion

A probability gives all offers nonpositive integral iff it meets the (reversed) test
criterion. Just subtract price and normalize pins.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open NumberTheory.Langlands

open _root_.MeasureTheory
open scoped Ac

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W}
  {Ω : Type} [TopologicalSpace Ω]
variable [H.Complete] [L.Complete]
variable {J : Joint H L Ω} {j : B.Emb L}
variable [MeasurableSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  {m : Measure Ω} [IsProbabilityMeasure m]

lemma fair_pool_iff : Fair (pool J j) m ↔ J.swap.Test j m := by
  constructor
  · intro h X F t hf thin x
    rcases (show ⊥ ≤ x from bot_le).eq_or_lt with e | hx
    · subst x
      simp [Joint.pair]
    have k : 0 < rk x := by simpa using rk_strictMono hx
    have thin' : Thin j (F.addConst (-t)) 0 := by
      intro y
      rw [addConst_ind hf.l2.l1, WireSys.Emb.rk_app]
      linarith [thin y]
    let o : Offer J j := ⟨X, x, (rk x)⁻¹, F.addConst (-t), (inv_pos.mpr k).le,
      inv_mul_cancel₀ k.ne', hf.addConst _, thin'⟩
    have eq (ω) : o.bid ω = (rk x)⁻¹ * (J.swap.pair ω F (.ind x) + -t * rk x) := by
      rw [Offer.bid, o.unpin]
      change _ * J.swap.pair ω (F.addConst (-t)) (.ind x) = _
      rw [Joint.pair, Joint.pair, RankHom.mapScore_addConst, RankHom.mapScore_ind,
        addConst_ind (hf.l2.l1.mapScore _), WireSys.Emb.rankHom_apply, WireSys.Emb.rk_app]
    have b := h o.bid ⟨o, rfl⟩
    simp only [eq] at b
    rw [integral_const_mul, integral_add (J.swap.integrable_pair hf.l2
      (Score.bounded_ind x).l2) (integrable_const _), integral_const,
      probReal_univ, one_smul] at b
    linarith [nonpos_of_mul_nonpos_right b (inv_pos.mpr k)]
  · rintro h p ⟨o, rfl⟩
    simp only [Offer.bid, o.unpin, integral_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos o.nn (by simpa using h o.bd o.thin o.x)

lemma high_bid {ω} (h : ¬ J.swap.Test j (Measure.dirac ω)) :
    ∃ p ∈ pool J j, 0 < p ω := by
  by_contra! hn
  apply h
  rw [← fair_pool_iff]
  rintro _ ⟨o, rfl⟩
  rw [integral_dirac' o.bid ω o.cont.stronglyMeasurable]
  exact hn o.bid ⟨o, rfl⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
