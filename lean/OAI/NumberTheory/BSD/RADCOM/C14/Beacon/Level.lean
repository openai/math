module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple

/-!
# Selecting a level from movement of flags

One-sided linear growth (from below up to the level), at the same
level as separation. A variational proof on the real line; no
covering lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Level

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Set Filter Topology

universe u
variable {X : Type u} [Flags X]

lemma upper_len (x : X) {c : ℝ} (hc : 0 ≤ c) :
    UpperSemicontinuous fun t => c * len (cut x t) := by
  intro t b hb
  have h : ContinuousWithinAt (fun s => c * len (cut x s)) (Iic t) t :=
    continuousWithinAt_const.mul (continuous_len.continuousAt.comp_continuousWithinAt (cut_left x t))
  filter_upwards [eventually_nhdsWithin_iff.mp (h.eventually (gt_mem_nhds hb))] with s hs
  rcases le_total s t with h|h
  · exact hs h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (len_mono (antitone_cut x h)) hc) hb

lemma int_le {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hi : Integrable f) (h : ∀ t ∈ Icc a b, f t ≤ C) :
    (∫ t in a..b, f t) ≤ (b-a) * C := by
  simpa using intervalIntegral.integral_mono_on hab hi.intervalIntegrable intervalIntegrable_const h

variable [CutTheory X]

lemma int_gap {a b : ℝ} (hab : a ≤ b) {x y : X}
    (hx : InCap a b x) (hy : InCap a b y) :
    (∫ t in a..b, gap (cut x t) (cut y t)) = gap x y := by
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_eq_integral_of_forall_compl_eq_zero, integral_gap_cut]
  intro t ht
  by_cases h : t ≤ a
  · rw [hx.cut_top h, hy.cut_top h, gap_self]
  · have h' : b < t := lt_of_not_ge (fun h' => ht ⟨lt_of_not_ge h, h'⟩)
    rw [hx.cut_bot h', hy.cut_bot h', gap_self]

/-- Thin from the left at level s with constant C. -/
def Thin (x : X) (s C : ℝ) : Prop :=
  ∀ r, 0 ≤ r → len (cut x (s-r)) - len (cut x s) ≤ C*r

lemma select (hr : rate X = 1) {x y : X}
    (hx : InCap (-1) 1 x) (hy : InCap (-1) 1 y) {c : ℝ}
    (hc : 0 < c) (hgap : 3*c < gap x y) :
    ∃ s ∈ Icc (-1) 1, c ≤ gap (cut x s) (cut y s) ∧ Thin x s c⁻¹ := by
  let f t := gap (cut x t) (cut y t)
  have hi : Integrable f := integrable_gap_cut ..
  let F (t : ℝ) := (∫ r in (-1:ℝ)..t, f r) - c*t + c * len (cut x t)
  have hu : UpperSemicontinuous F :=
    ((hi.continuous_primitive (-1)).sub (continuous_const.mul continuous_id)).upperSemicontinuous.add
      (upper_len x hc.le)
  have ne : (-1:ℝ) ≤ 1 := by norm_num
  obtain ⟨s, ⟨hs, hs'⟩, hmax⟩ :=
    (hu.upperSemicontinuousOn _).exists_isMaxOn (nonempty_Icc.mpr ne) isCompact_Icc
  have start : F (-1) < F 1 := by
    unfold F f
    rw [intervalIntegral.integral_same, int_gap ne hx hy, hx.cut_top le_rfl,
      len_top, total_obj, hr]
    linarith [mul_nonneg hc.le (len_nonneg (cut x 1))]
  have hs0 : -1 < s := lt_of_le_of_ne hs (fun he =>
    (start.trans_le (hmax (right_mem_Icc.mpr ne))).ne (congrArg F he))
  have test (t u : ℝ) (ht : -1 ≤ t) (ht' : t ≤ s) (h : ∀ z ∈ Icc t s, f z ≤ u) :
      c * (len (cut x t) - len (cut x s)) + c * (s-t) ≤ (s-t)*u := by
    have h0 := hmax (show t ∈ Icc (-1) 1 from ⟨ht, ht'.trans hs'⟩)
    unfold F at h0
    refine le_trans ?_ (int_le ht' hi h)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
      hi.intervalIntegrable hi.intervalIntegrable] at h0
    simp only [mem_ofPred_eq] at h0
    linarith only [h0]
  refine ⟨s, ⟨hs, hs'⟩, ?_, ?_⟩
  · obtain ⟨t, ht, ht'⟩ := exists_between (show max (-1) (s-c) < s by
      exact max_lt hs0 (by linarith))
    obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
    have h := test t (len (cut x t) - len (cut x s) + f s) ht₁.le ht'.le
      (fun z hz => (gap_mono (antitone_cut x hz.1) (antitone_cut y hz.2)).trans
        (by rw [← gap_of_ge (antitone_cut x ht'.le)]; exact gap_triangle ..))
    have hh := mul_le_mul_of_nonneg_right (show s-t ≤ c by linarith)
      (sub_nonneg.mpr (len_mono (antitone_cut x ht'.le)))
    change c ≤ f s
    exact le_of_mul_le_mul_left (by linarith only [h, hh]) (sub_pos.mpr ht')
  · intro r hr0
    let t := max (-1) (s-r)
    have ht : t ≤ s := max_le hs (sub_le_self _ hr0)
    have he : cut x (s-r) = cut x t := by
      unfold t
      rcases le_total (-1) (s-r) with h|h
      · rw [max_eq_right h]
      · rw [max_eq_left h, hx.cut_top h, hx.cut_top le_rfl]
    have h := test t 1 (le_max_left ..) ht (fun z _ =>
      (gap_mono le_top bot_le).trans (by rw [gap_of_ge bot_le, len_top, len_bot, total_obj, hr]; simp))
    rw [he, le_inv_mul_iff₀ hc]
    linarith only [h, mul_nonneg hc.le (sub_nonneg.mpr ht), show s-r ≤ t from le_max_right ..]

variable {x : X} {s C : ℝ}

lemma Thin.soft (h : Thin x s C) {D : ℝ} (hD : 0 < D) :
    d1 (ind (cut x s) : X) (clip (dil D (shift x (D⁻¹-s))) 0 1) ≤ C * D⁻¹ := by
  let z := clip (dil D (shift x (D⁻¹-s))) 0 1
  have h₁ : ind (cut x s) ≤ z := by
    rw [le_iff_cut]
    intro t
    rw [cut_ind, cut_clip, cut_dil hD, cut_shift]
    split_ifs with ht ht'
    · exact le_rfl
    · apply antitone_cut
      rw [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_right ht' (inv_pos.mpr hD).le]
    · exact le_rfl
  have h₂ : z ≤ ind (cut x (s-D⁻¹)) := by
    rw [le_iff_cut]
    intro t
    rw [cut_ind, cut_clip, cut_dil hD, cut_shift]
    split_ifs with ht ht'
    · exact le_rfl
    · apply antitone_cut
      linarith [div_nonneg (le_of_not_ge ht) hD.le]
    · exact le_rfl
  rw [d1_of_le h₁]
  refine (sub_le_sub (len_mono h₂) le_rfl).trans ?_
  rw [len_ind, len_ind]
  exact h _ (by positivity)

lemma Thin.bound {y : X} (h : Thin x s C) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    len (cut y (s-a)) ≤ len (cut x s) + C*(a+r) + gap y x / r := by
  have hi := integrable_gap_cut y x
  have hb : gap (cut y (s-a)) (cut x (s-(a+r))) ≤ gap y x / r := by
    rw [le_div_iff₀ hr, mul_comm]
    have hab : s-(a+r) ≤ s-a := by linarith
    have test := intervalIntegral.integral_mono_on hab intervalIntegrable_const hi.intervalIntegrable
      (fun t ht => gap_mono (antitone_cut y ht.2) (antitone_cut x ht.1))
    rw [intervalIntegral.integral_const, show s-a-(s-(a+r)) = r by ring, smul_eq_mul,
      intervalIntegral.integral_of_le hab] at test
    rw [← integral_gap_cut]
    exact test.trans (setIntegral_le_integral hi (.of_forall fun _ => gap_nonneg ..))
  rw [gap_eq_sup] at hb
  refine (len_mono (le_sup_left (b := cut x (s-(a+r))))).trans ?_
  linarith [h (a+r) (by positivity)]

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Level
