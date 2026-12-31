module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Tilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Aperture

/-!
# Tiny widening price in the sharpened middle pattern

Outside end strips shrinking to the boundary of a fixed band, replacing
the tent by the sharp depth does not widen the joint support; even in
those strips it widens only in a slender aperture.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

open Set MeasureTheory

namespace Job

variable (r : Job) (g : Show) (s : ℕ) (u : Rise)

/-- Ideal middle pattern depth. -/
def ideal (q : Plane) :=
  r.tilt g s q (tent u r.a r.b q.re)

@[fun_prop] lemma ideal_continuous : Continuous (r.ideal g s u) := by
  unfold ideal tilt; fun_prop

def band : Set Plane := {q | q.re ∈ Ioo r.a r.b}

/-- Joint support relative to short seam end. -/
def cap (f : Plane → ℝ) (q : Plane) :=
  max (r.roofLine g s q) (f q)

def thin : Set Plane :=
  {q | r.cap g s (r.ideal g s (rise s)) q < r.cap g s (r.sharp g s) q}

/-- End-strip width in horizontal coordinate. -/
def edge : ℝ := min (r.b / steep s) (r.b - r.a)

def flux : ℝ :=
  r.width g * (r.a⁻¹ - (r.a + r.edge s)⁻¹ + ((r.b - r.edge s)⁻¹ - r.b⁻¹))

namespace Valid
variable {r}

lemma ideal_out (h : r.Valid) {q} (hq : q ∉ r.band) :
    r.ideal g s u q ≤ r.roofLine g s q := by
  rw [ideal, tent_of_out u hq]
  exact h.tilt_low ..

lemma sharp_out (h : r.Valid) {q} (hq : q ∉ r.band) :
    r.sharp g s q ≤ r.roofLine g s q := by
  rw [sharp, ite_eq_right (by exact hq)]
  exact h.roof_nn ..

lemma ideal_le (h : r.Valid) :
    r.cap g s (r.ideal g s u) ≤ r.cap g s (r.sharp g s) := by
  intro q
  by_cases hq : q ∈ r.band
  · rw [cap, cap, sharp, ite_eq_left (by exact hq), ← tilt_mark]
    exact max_le_max le_rfl ((h.tilt_inc ..).monotone
      (tent_le _ _ _ (h.a_pos.trans hq.1).le))
  · rw [cap, max_eq_left (h.ideal_out g s u hq)]
    exact le_max_left ..

lemma sharp_bound (h : r.Valid) (q : Plane) :
    r.cap g s (r.sharp g s) q - r.roofLine g s q ≤ g.e * r.T * r.b := by
  have hn := mul_nonneg (h.eT g).le h.b_pos.le
  rw [sub_le_iff_le_add, cap]
  refine max_le (le_add_of_nonneg_left hn) ?_
  by_cases hq : q ∈ r.band
  · rw [sharp, ite_eq_left (by exact hq), ← tilt_mark, ← sub_le_iff_le_add]
    apply (sub_le_sub_left (h.tilt_low ..) _).trans
    rw [tilt_diff, sub_zero]
    exact mul_le_mul_of_nonneg_left hq.2.le (h.eT g).le
  · exact (h.sharp_out _ _ hq).trans (le_add_of_nonneg_left hn)

lemma thin_spec (h : r.Valid) {q} (hq : q ∈ r.thin g s) :
    r.Span g s q q.re ∧
      (q.re ∈ Icc r.a (r.a + r.edge s) ∨ q.re ∈ Icc (r.b - r.edge s) r.b) := by
  simp only [thin, cap, mem_ofPred_eq] at hq
  have hlt := (lt_max_iff.mp hq).resolve_left (not_lt_of_ge (le_max_left ..))
  obtain ⟨ht, hj⟩ := max_lt_iff.mp hlt
  have hb : q ∈ r.band := by
    by_contra hn
    exact ht.not_ge (h.sharp_out _ _ hn)
  rw [sharp, ite_eq_left (by exact hb), ← tilt_mark] at ht hj
  refine ⟨h.span ht.le, ?_⟩
  have hh := (h.tilt_inc ..).lt_iff_lt.mp hj
  have hor : steep s * (q.re - r.a) < q.re ∨ steep s * (r.b - q.re) < q.re := by
    simp only [tent, rise_val, max_lt_iff, min_lt_iff, lt_self_iff_false, false_or] at hh
    exact hh.1
  rcases hor with ht|ht
  · refine Or.inl ⟨hb.1.le, ?_⟩
    rw [add_comm, ← sub_le_iff_le_add]
    refine le_min ?_ (sub_le_sub_right hb.2.le _)
    rw [le_div_iff₀ (steep_pos _), mul_comm]
    exact (ht.trans hb.2).le
  · refine Or.inr ⟨?_, hb.2.le⟩
    rw [sub_le_comm]
    refine le_min ?_ (sub_le_sub_left hb.1.le _)
    rw [le_div_iff₀ (steep_pos _), mul_comm]
    exact (ht.trans hb.2).le

lemma edge_pos (h : r.Valid) : 0 < r.edge s :=
  lt_min (div_pos h.b_pos (steep_pos _)) (sub_pos.mpr h.lt)

lemma sub_edge_pos (h : r.Valid) : 0 < r.b - r.edge s := by
  have : r.edge s ≤ r.b - r.a := min_le_right ..
  linarith [h.a_pos]

lemma flux_zero (h : r.Valid) :
    Tendsto (r.flux g) atTop (𝓝 0) := by
  have he : Tendsto (r.edge) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := r.b)).div_atTop steep_top).min
      (tendsto_const_nhds (x := r.b - r.a))
    rwa [min_eq_left (sub_pos.mpr h.lt).le] at this
  have ha := (he.const_add r.a).inv₀ (by rw [add_zero]; exact h.a_pos.ne')
  have hb := (he.const_sub r.b).inv₀ (by rw [sub_zero]; exact h.b_pos.ne')
  unfold flux
  simpa using ((ha.const_sub r.a⁻¹).add (hb.sub_const r.b⁻¹)).const_mul (r.width g)

lemma mass_thin (h : r.Valid) :
    0 ≤ r.flux g s / scale s ∧
      Λ Plane (r.thin g s) ≤ ENNReal.ofReal (r.flux g s / scale s) := by
  have h1 := le_add_of_nonneg_right (a := r.a) (h.edge_pos s).le
  have h2 := sub_le_self r.b (h.edge_pos s).le
  let S (x y : ℝ) := {q | r.Span g s q q.re ∧ q.re ∈ Icc x y}
  have hc : r.thin g s ⊆ S r.a (r.a + r.edge s) ∪ S (r.b - r.edge s) r.b :=
    fun _ hq => and_or_left.mp (h.thin_spec g s hq)
  have hp := add_nonneg (h.minus_pos g s).le (h.plus_pos g s).le
  have hm (x y) (hx : 0 < x) (hy : x ≤ y) :
      Λ Plane (S x y) ≤ ENNReal.ofReal ((r.minus g s + r.plus g s)/2 * (x⁻¹ - y⁻¹)) :=
    aperture_box hp hx hy fun _ hq => ⟨hq.2, hq.1.2⟩
  have ha := mul_nonneg (div_nonneg hp two_pos.le) (sub_nonneg.mpr (inv_anti₀ h.a_pos h1))
  have hb := mul_nonneg (div_nonneg hp two_pos.le) (sub_nonneg.mpr (inv_anti₀ (h.sub_edge_pos _) h2))
  rw [flux, ← div_mul_eq_mul_div, ← aperture_width, mul_add, ENNReal.ofReal_add ha hb]
  exact ⟨add_nonneg ha hb, (measure_mono hc).trans ((measure_union_le ..).trans
    (add_le_add (hm _ _ h.a_pos h1) (hm _ _ (h.sub_edge_pos _) h2)))⟩

lemma integral_diff_le (h : r.Valid) {μ : Measure Plane} (hμ : μ ≤ Λ Plane) :
    ∫ q, r.cap g s (r.sharp g s) q - r.cap g s (r.ideal g s (rise s)) q ∂μ ≤
      g.e * r.T * r.b * (r.flux g s / scale s) := by
  have hn := mul_nonneg (h.eT g).le h.b_pos.le
  have hb := h.mass_thin g s
  have hn' := mul_nonneg hn hb.1
  by_cases hi : Integrable (fun q =>
      r.cap g s (r.sharp g s) q - r.cap g s (r.ideal g s (rise s)) q) μ
  swap
  · rw [integral_undef hi]
    exact hn'
  rw [← ENNReal.ofReal_le_ofReal_iff hn',
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun q =>
      sub_nonneg.mpr (h.ideal_le ..)),
    ENNReal.ofReal_mul hn]
  apply le_trans _ (mul_le_mul' le_rfl ((hμ _).trans hb.2))
  apply le_trans _ (lintegral_indicator_const_le ..)
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ r.thin g s
  · rw [indicator_of_mem hq]
    refine ENNReal.ofReal_le_ofReal ?_
    apply le_trans _ (h.sharp_bound g s q)
    exact sub_le_sub_left (le_max_left ..) _
  · rw [indicator_of_notMem hq, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr (le_of_not_gt hq)

end Valid
end Job


end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
