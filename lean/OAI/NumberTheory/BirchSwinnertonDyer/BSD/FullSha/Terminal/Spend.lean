module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Round
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat BSD.P2 BSD.P2.H

namespace BSD.FullSha.Terminal

variable {A : Arith} {V : A.C} {ι : Type*} [Fintype ι]

def spend (R : Region A ι) (Q : ι → SimpleScore (Cut V)) (L η z : ℝ) :
    SimpleScore (Cut V) :=
  ((R.hn (fun i => (Q i).scale z)).scale z⁻¹).round (-L) 0 η

variable (R : Region A ι) (Q : ι → SimpleScore (Cut V)) {L η z : ℝ}

theorem const_le_spend :
    SimpleScore.const (-L) ≤ spend R Q L η z :=
  Score.const_le_round _

theorem spend_le_zero (hL : 0 ≤ L) :
    spend R Q L η z ≤ 0 :=
  Score.round_le_const _ (neg_nonpos.mpr hL) le_rfl

theorem level_spend_neg (hL : 0 ≤ L) {s : ℝ} (hs : s < 0) :
    (spend R Q L η z).level (-s) = ⊥ :=
  Score.level_round_high _ (by linarith) (by linarith)

theorem level_spend_high {s : ℝ} (hs : L ≤ s) :
    (spend R Q L η z).level (-s) = ⊤ :=
  Score.level_round_low _ (neg_le_neg hs)

theorem level_spend_min (s : ℝ) :
    (spend R Q L η z).level (-min s L) = (spend R Q L η z).level (-s) := by
  rcases le_total s L with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs, level_spend_high R Q le_rfl, level_spend_high R Q hs]

section

variable [Neutral V]

theorem lower_hn_rescale (hw : ∑ i, R.weight i = 1)
    (hrat : ∀ i, (Q i).Rational) (hlo : ∀ i, SimpleScore.const (-L) ≤ Q i) (hz : 0 < z) :
    Score.const (-L) ≤ (R.hn (fun i => (Q i).scale z)).scale z⁻¹ := by
  have h (i) := SimpleScore.scale_mono z (hlo i)
  simp only [SimpleScore.scale_const hz.le] at h
  have k := R.const_le_hn (fun i => (hrat i).scale z) h
  rw [← Finset.sum_mul, hw, one_mul] at k
  simpa only [Score.scale_const (inv_nonneg.mpr hz.le), inv_mul_cancel_left₀ hz.ne']
    using Score.scale_mono z⁻¹ k

theorem upper_hn_rescale (hrat : ∀ i, (Q i).Rational) (hhi : ∀ i, Q i ≤ 0) :
    (R.hn (fun i => (Q i).scale z)).scale z⁻¹ ≤ Score.const 0 := by
  rw [← Score.zero_eq, ← Score.zero_scale (L := Cut V) z⁻¹]
  apply Score.scale_mono
  rw [Score.zero_eq]
  have h (i) : (Q i).scale z ≤ SimpleScore.const 0 := by
    rw [← SimpleScore.zero_eq, ← SimpleScore.zero_scale (L := Cut V) z]
    exact SimpleScore.scale_mono z (hhi i)
  simpa only [mul_zero, Finset.sum_const_zero] using R.hn_le_const (fun i => (hrat i).scale z) h

theorem d₁_spend_le (hw : ∑ i, R.weight i = 1)
    (hrat : ∀ i, (Q i).Rational) (hlo : ∀ i, SimpleScore.const (-L) ≤ Q i)
    (hhi : ∀ i, Q i ≤ 0) (hη : 0 < η) (hz : 0 < z) :
    (spend R Q L η z).toScore.d₁ ((R.hn (fun i => (Q i).scale z)).scale z⁻¹) ≤
      η * mass V := by
  let g := (R.hn (fun i => (Q i).scale z)).scale z⁻¹
  have hl : Score.const (-L) ≤ g := lower_hn_rescale R Q hw hrat hlo hz
  have hu : g ≤ Score.const 0 := upper_hn_rescale R Q hrat hhi
  have hf := (spend R Q L η z).bounded_toScore.l1
  have hg : g.L1 := Score.Bounded.l1 ⟨_, _, hl, hu⟩
  rw [Score.d₁_of_le hf hg (Score.round_le g hl)]
  have h := Score.trace_mono hg (hf.shift η) (g.le_round_shift hη hu)
  rw [Score.trace_shift hf, size_cut_top] at h
  exact sub_le_iff_le_add'.mpr h

theorem spend_threshold (hw : ∑ i, R.weight i = 1)
    (hrat : ∀ i, (Q i).Rational) (hlo : ∀ i, SimpleScore.const (-L) ≤ Q i)
    (hhi : ∀ i, Q i ≤ 0) (hη : 0 < η) (hz : 0 < z) (s : ℝ) :
    ∃ t, z * s ≤ t ∧ t ≤ z * (s + η) ∧
      (spend R Q L η z).level s = (R.hn (fun i => (Q i).scale z)).level t := by
  let g := (R.hn (fun i => (Q i).scale z)).scale z⁻¹
  suffices ∃ u, s ≤ u ∧ u ≤ s + η ∧ (spend R Q L η z).level s = g.level u by
    obtain ⟨u, hu, hu', e⟩ := this
    refine ⟨z * u, by gcongr, by gcongr, e.trans ?_⟩
    unfold g
    rw [Score.level_scale _ (inv_pos.mpr hz), div_inv_eq_mul, mul_comm]
  rw [spend, Score.level_round_eq _ hη]
  split_ifs with hs hs'
  · have h := lower_hn_rescale R Q hw hrat hlo hz s
    rw [Score.level_const, _root_.ite_eq_left hs] at h
    exact ⟨s, le_rfl, by linarith, (top_unique h).symm⟩
  · exact ⟨_, Score.Round.le_least hη hs', (Score.Round.least_lt hη).le, rfl⟩
  · have h := upper_hn_rescale (z := z) R Q hrat hhi s
    rw [Score.level_const, _root_.ite_eq_right hs'] at h
    exact ⟨s, le_rfl, by linarith, (bot_unique h).symm⟩

end

end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
