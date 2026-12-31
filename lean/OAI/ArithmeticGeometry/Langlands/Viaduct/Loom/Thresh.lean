module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Anchor
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.PairLayer
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith

/-! # P5 Bridge: choosing a threshold for an edge -/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open MeasureTheory Set

private def uni : Measure ℝ :=
  volume.restrict (Ioc 0 1)

private theorem prob_uni : IsProbabilityMeasure uni := by
  constructor
  simp [uni]

attribute [local instance] prob_uni

private def Avg (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Integrable f uni ∧ (∫ t, f t ∂uni) = x

namespace Avg

variable {f g : ℝ → ℝ} {x y : ℝ}

private theorem const (c : ℝ) : Avg (fun _ => c) c :=
  ⟨integrable_const _, by simp⟩

private theorem add (hf : Avg f x) (hg : Avg g y) :
    Avg (fun t => f t + g t) (x + y) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem sub (hf : Avg f x) (hg : Avg g y) :
    Avg (fun t => f t - g t) (x - y) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private theorem mul (hf : Avg f x) (c : ℝ) :
    Avg (fun t => c * f t) (c * x) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private theorem pick (hf : Avg f x) : ∃ t, f t ≤ x :=
  hf.2 ▸ exists_le_integral hf.1

private theorem le (hf : Avg f x) (hg : Avg g y) (h : ∀ t, f t ≤ g t) : x ≤ y :=
  hf.2 ▸ hg.2 ▸ integral_mono hf.1 hg.1 h

end Avg

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

private theorem layer {F : Score L} (hb : F.InRange 0 1) (x : L) :
    Avg (fun t => rk (x ⊓ F.ge t)) (F.pair (.ind x)) := by
  have eq : (fun t => rk (x ⊓ F.ge t) - if t ≤ 0 then rk x else 0) =
      (Ioc 0 1).indicator (fun t => rk (x ⊓ F.ge t)) := by
    funext t
    rcases le_or_gt t 0 with h | h
    · simp [h, hb.ge_eq_top h, indicator_of_notMem, h.not_gt]
    rcases le_or_gt t 1 with h' | h'
    · rw [indicator_of_mem (show t ∈ Ioc 0 1 from ⟨h, h'⟩), ite_eq_right h.not_ge, sub_zero]
    · simp [h.not_ge, hb.ge_eq_bot h', indicator_of_notMem, h'.not_ge]
  have hh := Score.pair_ind_by_layer hb.l2.l1 x
  dsimp only at hh
  rw [eq, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc] at hh
  exact ⟨hh.1, hh.2.symm⟩

private theorem layer_ink {F : Score L} (hb : F.InRange 0 1) (v a : L) (k : ℝ) :
    Avg (fun t => ink v k (F.ge t ⊓ a)) (k * F.pair (.ind (v ⊓ a))) := by
  have eq (t) : ink v k (F.ge t ⊓ a) = k * rk (v ⊓ a ⊓ F.ge t) := by
    rw [ink, inf_comm (F.ge t), inf_assoc]
  simp only [eq]
  exact (layer hb (v ⊓ a)).mul _

private theorem chain {F : Score L} (hb : F.InRange 0 1) {v a : L} {k : ℝ}
    (hk : 0 ≤ k) (ha : ink v k a ≤ rk a)
    (hthin : ∀ t, ink v k (F.ge t) ≤ rk (F.ge t)) (t : ℝ) :
    k * F.pair (.ind (v ⊓ a)) + (ink v k (F.ge t ⊓ a) - rk a) ≤
      F.pair (.ind (F.ge t)) := by
  refine ((layer_ink hb v a k).add (.const _)).le (layer hb (F.ge t)) ?_
  intro t'
  have ht (x) : ink v k (F.ge x ⊓ a) ≤ rk (F.ge x) :=
    (ink_mono _ hk inf_le_left).trans (hthin x)
  have hu (x) : ink v k (F.ge x ⊓ a) ≤ rk a := (ink_mono _ hk inf_le_right).trans ha
  rcases le_total t t' with h|h
  · rw [inf_eq_right.mpr (F.ge_antitone h)]
    linarith only [ht t', hu t]
  · rw [inf_eq_left.mpr (F.ge_antitone h)]
    linarith only [ht t, hu t']

private theorem simultaneous {f g : ℝ → ℝ} {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : Avg f x) (hg : Avg g y) (hf₀ : ∀ t, 0 ≤ f t) (hg₀ : ∀ t, 0 ≤ g t)
    (hx : x ≤ 2 * a) (hy : y ≤ 3 * b) :
    ∃ t, f t ≤ 5 * a ∧ g t ≤ 5 * b := by
  obtain ⟨t, ht⟩ := ((hf.mul b).add (hg.mul a)).pick
  have hs := ht.trans (add_le_add (mul_le_mul_of_nonneg_left hx hb.le)
                                    (mul_le_mul_of_nonneg_left hy ha.le))
  refine ⟨t, le_of_mul_le_mul_left ?_ hb, le_of_mul_le_mul_left ?_ ha⟩
  · linarith only [hs, mul_nonneg ha.le (hg₀ t)]
  · linarith only [hs, mul_nonneg hb.le (hf₀ t)]

/-- Choosing a threshold for the low rectangle score, already viewed
in the high lattice as F. Here a and v are the high row cut and column
pin (scaled by k); d and s are the low column rank and row pin mass.

The first two errors are controlled in the mean by layer cake, so
choose threshold by a weighted average. The last error is bounded using
thresholds forming a chain. -/
theorem cut_edge {F : Score L} {v a : L} {k d e s i j : ℝ}
    (hk : 0 ≤ k) (hs₀ : 0 ≤ s) (hs : s ≤ 1) (hd₀ : 0 ≤ d)
    (hi : 0 < i) (hj : 0 < j)
    (ha : rk a ≤ e + i) (hd : d ≤ e + j)
    (hb : F.InRange 0 1) (hm : F.mean = s * d)
    (hc : s * (e - j) ≤ k * F.pair (.ind v))
    (hx : e - i - j ≤ k * F.pair (.ind (v ⊓ a)))
    (hcap : ink v k a ≤ rk a)
    (hthin : ∀ t, ink v k (F.ge t) ≤ rk (F.ge t)) :
    ∃ t : ℝ,
      let z := F.ge t
      rk z - ink v k z ≤ 5 * j ∧
      slack v k z a ≤ 5 * (i + j) ∧
      rk z + d - 2 * F.pair (.ind z) ≤ 8 * (i + j) := by
  have av : Avg (fun t => rk (F.ge t)) (s * d) := by
    simpa only [Score.pair_ind_top, hm, top_inf_eq] using layer hb ⊤
  have av₁ := av.sub ((layer hb v).mul k)
  have av₂ := (av.add (.const (rk a))).sub ((layer_ink hb v a k).mul 2)
  have bd₁ : s * d - k * F.pair (.ind v) ≤ 2 * j := by
    linarith only [hc, mul_le_mul_of_nonneg_left hd hs₀,
      mul_le_mul_of_nonneg_right hs hj.le]
  have bd₂ : s * d + rk a - 2 * (k * F.pair (.ind (v ⊓ a))) ≤ 3 * (i + j) := by
    linarith only [hx, mul_le_mul_of_nonneg_right hs hd₀, hd, ha]
  obtain ⟨t, ht₁, ht₂⟩ := simultaneous hj (add_pos hi hj) av₁ av₂
    (fun t => sub_nonneg.mpr (hthin t))
    (fun t => slack_nonneg hk (hthin t) hcap) bd₁ bd₂
  refine ⟨t, ht₁, ht₂, ?_⟩
  linarith only [chain hb hk hcap hthin t, ht₂, hx, ha, hd]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
