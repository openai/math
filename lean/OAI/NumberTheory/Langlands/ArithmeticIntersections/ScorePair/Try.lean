module

public import OAI.NumberTheory.Langlands.Search.Trial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Peel
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Trial inequalities with a generic charge
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Langlands.Search

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

@[expose] public def fee (x : Score L) (v : L) : ℝ := x.pair (.ind v)

public theorem fee_top (x : Score L) : fee x ⊤ = x.mean := by
  have : Score.ind (⊤ : L) = .constant 1 := by
    ext t
    simp only [Score.ge_ind, Score.ge_constant]
    split_ifs <;> first | rfl | linarith
  rw [fee, this, Score.pair_constant, mul_one]

public theorem fee_le {x : Score L} (hx : x.Bounded) :
    ∃ a, ∀ v, fee x v ≤ a * rk v := by
  have hxL := hx.l2.l1
  obtain ⟨_,a,hx⟩ := hx
  refine ⟨a, fun v => ?_⟩
  have h := x.realizes_fst (.ind v)
  have k := x.realizes_snd (.ind v)
  have he := k.event_gt 0
  have he' := k.cut_gt 0
  rw [Score.gt_ind] at he'; norm_num at he'
  -- rewrite v carefully
  let g := x.pairGrid (.ind v)
  have hcut := g.realizes_ind he
  rw [← he', fee, h.pair hcut, g.rk_cut he]
  have hi := h.integrable_mul_right hcut hxL (Score.bounded_ind _)
  have hj := (integrable_const (μ := g.law) a).indicator he.meas
  refine le_trans (integral_mono_ae hi hj ?_) ?_
  · filter_upwards [(h.inRange_iff _ _).mp hx] with ω hω
    simp only [Set.indicator]
    split
    · simpa using hω.2
    · simp
  · rw [integral_indicator he.meas, setIntegral_const, smul_eq_mul, mul_comm]

public theorem fee_call {x : Score L} (hx : x.Bounded) (v : L) :
    fee x v ≤ (x ⊔ 0).mean := by
  have h := x.realizes_fst (.ind v)
  have k := x.realizes_snd (.ind v)
  have he := k.event_gt 0
  have he' := k.cut_gt 0
  rw [Score.gt_ind] at he'; norm_num at he'
  let g := x.pairGrid (.ind v)
  have hcut := g.realizes_ind he
  rw [← he', fee, h.pair hcut, (h.sup g.realizes_zero).mean]
  refine integral_mono (h.integrable_mul_right hcut hx.l2.l1 (Score.bounded_ind _))
    ((h.integrable hx.l2.l1).sup (integrable_const (0 : ℝ))) ?_
  intro
  simp only [Set.indicator]
  split <;> simp

public theorem mean_sub {x : Score L} (hx : x.Bounded) :
    x.mean - (x ⊓ 0).mean = (x ⊔ 0).mean := by
  have h := x.realizes
  have h0 := x.grid.realizes_zero
  rw [h.mean, (h.inf h0).mean, (h.sup h0).mean]
  have hi := h.integrable hx.l2.l1
  have hlo : Integrable (fun x => min x 0) x.grid.law := hi.inf (integrable_const (0 : ℝ))
  rw [← integral_sub hi hlo]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change t - min t 0 = max t 0
  linarith [min_add_max t 0]

variable {x p : Score L} {d : L → EReal}

public theorem majorant (hd : Tame d) (hx : x.Bounded) (hp : p.Bounded)
    (T : Trial d (fee x) p) (v) :
    d v + fee x v ≤ fee p v := by
  obtain ⟨a, ha⟩ := hd.cap
  obtain ⟨b, hb⟩ := fee_le hx
  obtain ⟨_, c, _, hc⟩ := hp
  let t := max (a+b) c
  have ht : p ≤ .constant t := hc.trans (Score.constant_mono (le_max_right ..))
  have high u : d u + fee x u ≤ ↑(t * rk u) := by
    refine (add_le_add (ha u) (EReal.coe_le_coe_iff.mpr (hb u))).trans ?_
    rw [← EReal.coe_add, ← add_mul]
    exact EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) (rk_nonneg _))
  simpa only [inf_eq_left.mpr ht, fee] using T.high t high v

public theorem yield_witness (t : ℝ) (T : Trial d (fee x) p)
    (ht : (t : EReal) ≤ d ⊤ + x.mean) :
    ∃ v, (↑(t - (p ⊓ 0).mean) : EReal) ≤ d v + fee x v := by
  obtain ⟨v, _, hv⟩ := T 0 ⊤
  refine ⟨v, ?_⟩
  rw [← (EReal.addLECancellable_coe ((p ⊓ 0).mean)).add_le_add_iff_right,
    ← EReal.coe_add, sub_add_cancel]
  rw [fee_top x, zero_mul, sub_zero, ← Score.zero_def, ← fee, fee_top (p ⊓ 0)] at hv
  exact ht.trans hv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair
