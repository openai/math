module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailBasic
public import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Scalar estimates before tail asymptotics
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {N : Profile G → ℝ → ℝ → ℝ} {f : Profile G} {d e : ℝ}

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma Wide.left (h : Wide N f d e) : 0 < d := h.1
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma Wide.right (h : Wide N f d e) : 0 < e := h.2.1
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
lemma Wide.lt (h : Wide N f d e) : N f d e < d * e := h.2.2

namespace Market
variable (m : Market N)
include m

lemma wide_mono {d' e' : ℝ} (h : Wide N f d e) (hd : d ≤ d') (he : e ≤ e') :
    Wide N f d' e' := by
  refine ⟨h.left.trans_le hd, h.right.trans_le he, ?_⟩
  have h1 := m.lip_left f hd e
  have h2 := m.lip_right f he d'
  rw [max_eq_left h.right.le] at h1
  rw [max_eq_left (h.left.le.trans hd)] at h2
  linarith [h.lt]

lemma wide_dual (h : Wide N f d e) : Wide N f.dual e d :=
  ⟨h.right, h.left, by rw [m.dual, mul_comm]; exact h.lt⟩

lemma wide_small (h : Wide N f d e) :
    ∃ b < d, ∃ c < e, Wide N f b c := by
  -- Monotonicity and strict gap
  obtain ⟨b, hb, hbd⟩ := exists_between ((div_lt_iff₀ h.right).mpr h.lt)
  have hb' := (div_nonneg (m.nonneg ..) h.right.le).trans_lt hb
  obtain ⟨c, hc, hce⟩ := exists_between ((div_lt_iff₀' hb').mpr
    ((div_lt_iff₀ h.right).mp hb))
  refine ⟨b, hbd, c, hce, hb', (div_nonneg (m.nonneg ..) hb'.le).trans_lt hc, ?_⟩
  exact ((m.mono_left f hbd.le c).trans (m.mono_right f hce.le d)).trans_lt
    ((div_lt_iff₀' hb').mp hc)

lemma excess_nonneg (hf : f.Jordan) (hd : f.moment ≤ d) (he : f.mass ≤ e) :
    0 ≤ excess N f d e := by
  have h := m.lower hf d e
  rw [max_eq_left (f.moment_nonneg.trans hd), max_eq_left (f.mass_nonneg.trans he),
    max_eq_left (sub_nonneg.mpr hd), max_eq_left (sub_nonneg.mpr he)] at h
  unfold excess
  linarith

lemma wide_left (hf : f.Jordan) (h : Wide N f d e) : f.moment < d := by
  by_contra! h'
  have H := m.lower hf d e
  rw [max_eq_left h.left.le, max_eq_left h.right.le, max_eq_right (sub_nonpos.mpr h'),
    zero_mul, sub_zero] at H
  exact h.lt.not_ge H

lemma wide_right (hf : f.Jordan) (h : Wide N f d e) : f.mass < e := by
  simpa [Profile.moment_dual] using m.wide_left hf.dual (m.wide_dual h)

lemma excess_dual (f : Profile G) (d e : ℝ) :
    excess N f.dual e d = excess N f d e := by
  rw [excess, excess, m.dual, Profile.mass_dual, Profile.moment_dual]
  ring

lemma slope_cmp (hf : f.Jordan) (e : ℝ) {a b d d' : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbd : b ≤ d) (hd : d < d') :
    (N f d' e - N f d e) / (d' - d) ≤ (N f b e - N f a e) / (b - a) := by
  have h1 := ha.trans hab.le
  have h2 := h1.trans hbd
  have h3 := h2.trans hd.le
  rcases hbd.eq_or_lt with rfl | hbd
  · exact (m.concave_left hf e).slope_anti_adjacent ha h3 hab hd
  exact ((m.concave_left hf e).slope_anti_adjacent h1 h3 hbd hd).trans
    ((m.concave_left hf e).slope_anti_adjacent ha h2 hab hbd)

lemma slope_lb (hf : f.Jordan) (he : f.mass ≤ e) {d' : ℝ}
    (hd : 0 ≤ d) (hd' : d < d') :
    f.mass ≤ (N f d' e - N f d e) / (d' - d) := by
  by_contra! h
  let c := (N f d' e - N f d e) / (d' - d)
  have hc : 0 < f.mass - c := sub_pos.mpr h
  obtain ⟨b, hb⟩ := exists_gt (max (max d' f.moment)
    ((N f d' e - c*d' - f.moment*(e-f.mass)) / (f.mass - c)))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ hc] at hb
  have lb := m.excess_nonneg hf hb.1.2.le he
  rw [excess] at lb
  have ub : N f b e - N f d' e ≤ c * (b - d') :=
    (div_le_iff₀ (sub_pos.mpr hb.1.1)).mp (m.slope_cmp hf e hd hd' le_rfl hb.1.1)
  linarith [hb.2]

lemma excess_left (hf : f.Jordan) (he : f.mass ≤ e) {d' : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ d') :
    excess N f d e ≤ excess N f d' e := by
  rcases hd'.eq_or_lt with rfl | hd'
  · exact le_rfl
  unfold excess
  linarith [(le_div_iff₀ (sub_pos.mpr hd')).mp (m.slope_lb hf he hd hd')]

lemma excess_right (hf : f.Jordan) (hd : f.moment ≤ d) {e' : ℝ}
    (he : 0 ≤ e) (he' : e ≤ e') :
    excess N f d e ≤ excess N f d e' := by
  rw [← m.excess_dual, ← m.excess_dual f d e']
  exact m.excess_left hf.dual (by rwa [Profile.mass_dual]) he he'

lemma eventually_lt_line (hf : f.Jordan) (he : 0 ≤ e) {s : ℝ} (hs : f.mass < s) :
    ∀ᶠ d in atTop, N f d e < s * d := by
  obtain ⟨t, ht, hts⟩ := exists_between hs
  obtain ⟨C, hg⟩ := m.growth hf _ (sub_pos.mpr ht)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop C,
    eventually_gt_atTop ((f.moment*e + (t - f.mass)*e) / (s - t))]
    with d hd hC h
  have hg := (abs_le.mp (hg d e hd he (by linarith))).2
  linarith [min_le_right (d*e) (d*f.mass + e*f.moment),
    (div_lt_iff₀ (sub_pos.mpr hts)).mp h]

lemma eventually_wide (hf : f.Jordan) (hd : f.moment < d) :
    ∀ᶠ e in atTop, Wide N f d e := by
  have hd' := f.moment_nonneg.trans_lt hd
  rw [← Profile.mass_dual] at hd
  filter_upwards [eventually_gt_atTop 0, m.eventually_lt_line hf.dual hd'.le hd]
    with e he h
  rw [m.dual] at h
  exact ⟨hd', he, h⟩

lemma slope_base (hf : f.Jordan) (e : ℝ) {a d d' : ℝ}
    (ha : 0 < a) (hd : a ≤ d) (hd' : d ≤ d') :
    N f d' e - N f d e ≤ (N f a e / a) * (d' - d) := by
  rcases hd'.eq_or_lt with rfl | hd'
  · simp
  rw [← div_le_iff₀ (sub_pos.mpr hd')]
  apply (m.slope_cmp hf e le_rfl ha hd hd').trans
  rw [sub_zero]
  gcongr
  exact sub_le_self _ (m.nonneg ..)

lemma eventually_inc (hf : f.Jordan) (he : 0 ≤ e) {x s : ℝ} (hx : 0 ≤ x) (hs : f.mass < s) :
    ∀ᶠ d in atTop, N f d e - N f (d-x) e ≤ s * x := by
  obtain ⟨a, ha, h⟩ := ((eventually_gt_atTop 0).and (m.eventually_lt_line hf he hs)).exists
  filter_upwards [eventually_ge_atTop (a+x)] with d hd
  have hi := m.slope_base hf e ha (show a ≤ d - x by linarith) (sub_le_self d hx)
  rw [sub_sub_cancel] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mpr h.le) hx)

lemma eventually_inc_right (hf : f.Jordan) (hd : 0 ≤ d) {y t : ℝ} (hy : 0 ≤ y)
    (ht : f.moment < t) :
    ∀ᶠ e in atTop, N f d e - N f d (e-y) ≤ t * y := by
  rw [← Profile.mass_dual] at ht
  simpa only [m.dual] using m.eventually_inc hf.dual hd hy ht

end Market

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
