module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Scalar

/-!
# Intercept and second-order asymptotics
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {N : Profile G → ℝ → ℝ → ℝ} {f : Profile G} {d e : ℝ}

lemma intercept_le {c : ℝ≥0∞}
    (h : ∀ d, f.moment < d → ∀ e, f.mass < e → ENNReal.ofReal (excess N f d e) ≤ c) :
    intercept N f ≤ c := by
  simpa only [intercept, iSup_le_iff] using h

lemma le_intercept (N : Profile G → ℝ → ℝ → ℝ)
    (hd : f.moment < d) (he : f.mass < e) :
    ENNReal.ofReal (excess N f d e) ≤ intercept N f :=
  le_iSup_of_le d (le_iSup_of_le hd (le_iSup_of_le e (le_iSup_of_le he le_rfl)))

lemma wide_of_intercept (hd : f.moment < d) (he : f.mass < e)
    (h : intercept N f < ENNReal.ofReal ((d - f.moment) * (e - f.mass))) :
    Wide N f d e := by
  refine ⟨f.moment_nonneg.trans_lt hd, f.mass_nonneg.trans_lt he, ?_⟩
  have := (show Monotone ENNReal.ofReal from fun _ _ => ENNReal.ofReal_le_ofReal).reflect_lt
    ((le_intercept N hd he).trans_lt h)
  unfold excess at this
  linarith

namespace Market
variable (m : Market N)
include m

lemma intercept_dual (f : Profile G) : intercept N f.dual = intercept N f := by
  apply le_antisymm
  · apply intercept_le
    rw [Profile.mass_dual, Profile.moment_dual]
    intro e he d hd
    rw [m.excess_dual]
    exact le_intercept N hd he
  · apply intercept_le
    intro d hd e he
    rw [← m.excess_dual]
    exact le_intercept N (by rwa [Profile.moment_dual]) (by rwa [Profile.mass_dual])

lemma intercept_zero : intercept N 0 = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply intercept_le
  simp [excess, m.zero]

omit m in
private lemma scale_intercept {g : Profile G} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : g.mass = b * f.mass) (hn : g.moment = a * f.moment)
    (h : ∀ d e, N g (a * d) (b * e) = (a*b) * N f d e) :
    intercept N g = ENNReal.ofReal (a*b) * intercept N f := by
  have hh (d e : ℝ) :
      ENNReal.ofReal (excess N g (a*d) (b*e)) =
        ENNReal.ofReal (a*b) * ENNReal.ofReal (excess N f d e) := by
    rw [excess, h, hm, hn, excess, ← ENNReal.ofReal_mul (mul_pos ha hb).le]
    congr 1
    ring
  apply le_antisymm
  · apply intercept_le
    rw [hm, hn]
    intro d hd e he
    have hd' := (lt_div_iff₀' ha).mpr hd
    have he' := (lt_div_iff₀' hb).mpr he
    have := hh (d/a) (e/b)
    rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] at this
    rw [this]
    exact mul_le_mul_right (le_intercept N hd' he') _
  · simp only [intercept, ENNReal.mul_iSup, iSup_le_iff]
    intro d hd e he
    rw [← hh]
    apply le_intercept N
    · rw [hn]; exact mul_lt_mul_of_pos_left hd ha
    · rw [hm]; exact mul_lt_mul_of_pos_left he hb

lemma intercept_zoom (f : Profile G) (z : TimeGroup G) :
    intercept N (f.zoom z) = ENNReal.ofReal ((scale z)⁻¹) * intercept N f := by
  rw [← one_mul ((scale z)⁻¹)]
  apply scale_intercept one_pos (inv_pos.mpr (scale_pos _))
  · rw [Profile.mass_zoom, inv_mul_eq_div]
  · rw [Profile.moment_zoom, one_mul]
  · intro d e
    simp only [one_mul, inv_mul_eq_div, m.zoom]

lemma intercept_smul (f : Profile G) (c : ℝ≥0) :
    intercept N (c • f) = (c : ℝ≥0∞)^2 * intercept N f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [m.intercept_zero]
  have hc' : 0 < (c : ℝ) := by positivity
  rw [sq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc'.le]
  apply scale_intercept hc' hc'
  · rw [Profile.mass_smul]
  · rw [Profile.moment_smul]
  · intro d e
    rw [m.smul, sq]

lemma tendsto_intercept_left (t : Tail N) (hf : f.Jordan) (hd : f.moment < d) :
    Tendsto (fun e => ENNReal.ofReal (excess N f d e)) atTop (𝓝 (intercept N f)) := by
  apply tendsto_order.2
  refine ⟨?_, fun x hx => (eventually_gt_atTop _).mono fun _ he =>
    (le_intercept N hd he).trans_lt hx⟩
  intro x hx
  have hx' := (hx.trans_le le_top).ne
  simp only [intercept, lt_iSup_iff, ENNReal.lt_ofReal_iff_toReal_lt hx'] at hx
  obtain ⟨b, hb, e, he, h⟩ := hx
  obtain ⟨b', hb'⟩ := exists_gt (max d b)
  rw [max_lt_iff] at hb'
  filter_upwards [eventually_ge_atTop e,
    (t.limit hf hd hb'.1).eventually (gt_mem_nhds (sub_pos.mpr h))]
    with e' he' h'
  have h₁ := m.excess_right hf hb.le (f.mass_nonneg.trans he.le) he'
  have h₂ := m.excess_left hf (he.le.trans he') (f.moment_nonneg.trans hb.le) hb'.2.le
  rw [ENNReal.lt_ofReal_iff_toReal_lt hx']
  linarith

lemma tendsto_intercept_right (t : Tail N) (hf : f.Jordan) (he : f.mass < e) :
    Tendsto (fun d => ENNReal.ofReal (excess N f d e)) atTop (𝓝 (intercept N f)) := by
  rw [← Profile.moment_dual] at he
  simpa only [m.excess_dual, m.intercept_dual] using m.tendsto_intercept_left t hf.dual he

lemma tendsto_affine (t : Tail N) (hf : f.Jordan) (he : f.mass < e) :
    Tendsto (fun d => ENNReal.ofReal (N f d e - d * f.mass)) atTop
      (𝓝 (ENNReal.ofReal ((e - f.mass) * f.moment) + intercept N f)) := by
  apply ((m.tendsto_intercept_right t hf he).const_add _).congr'
  filter_upwards [eventually_ge_atTop f.moment] with d hd
  rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr he.le) f.moment_nonneg)
    (m.excess_nonneg hf hd he.le)]
  unfold excess
  congr 1
  ring

lemma tendsto_excess (t : Tail N) (hf : f.Jordan) (hd : f.moment < d) (he : f.mass < e)
    {α : Type*} {l : Filter α} {u v : α → ℝ}
    (h : ∀ᶠ i in l, d ≤ u i ∧ e ≤ v i)
    (ht : Tendsto (fun i => max (u i) (v i)) l atTop) :
    Tendsto (fun i => ENNReal.ofReal (excess N f (u i) (v i))) l (𝓝 (intercept N f)) := by
  apply tendsto_order.2
  refine ⟨?_, fun x hx => h.mono fun _ hi =>
    (le_intercept N (hd.trans_le hi.1) (he.trans_le hi.2)).trans_lt hx⟩
  intro x hx
  filter_upwards [h, ht.eventually ((m.tendsto_intercept_left t hf hd).eventually
    (lt_mem_nhds hx)), ht.eventually ((m.tendsto_intercept_right t hf he).eventually
      (lt_mem_nhds hx))] with i hi h₁ h₂
  rcases le_total (u i) (v i) with hi' | hi'
  · rw [max_eq_right hi'] at h₁
    exact h₁.trans_le (ENNReal.ofReal_le_ofReal (m.excess_left hf (he.le.trans hi.2)
      (f.moment_nonneg.trans hd.le) hi.1))
  · rw [max_eq_left hi'] at h₂
    exact h₂.trans_le (ENNReal.ofReal_le_ofReal (m.excess_right hf (hd.le.trans hi.1)
      (f.mass_nonneg.trans he.le) hi.2))

lemma second_eq (f : Profile G) (d e : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    f.moment*f.mass + (N (t • f) d e - t*(d*f.mass + e*f.moment)) / (t : ℝ)^2 =
      excess N f (d/t) (e/t) := by
  have ht' : 0 < (t : ℝ) := by positivity
  have he := m.smul f t (d/t) (e/t)
  rw [mul_div_cancel₀ _ ht'.ne', mul_div_cancel₀ _ ht'.ne'] at he
  rw [he, excess]
  generalize N f (d/t) (e/t) = x
  field_simp
  ring

end Market

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
