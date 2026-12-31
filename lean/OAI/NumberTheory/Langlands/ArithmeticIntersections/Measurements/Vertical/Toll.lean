module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaBand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wedge

/-!
# Integrals on vertical bands

`toll l u h` is the integral of the positive part of price h in the band.
Will use it only when finite (band misses zero or intercept negative).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Assembly _root_.MeasureTheory Filter Topology Set

/-- Open vertical band in frequency space. -/
def zone (l u : ℝ) : Set Plane := {z | z.im ∈ Ioo l u}

lemma open_zone (l u) : IsOpen (zone l u) :=
  isOpen_Ioo.preimage Complex.continuous_im

lemma meas_zone (l u) : MeasurableSet (zone l u) := (open_zone l u).measurableSet

def toll (l u : ℝ) (h : Price) : ℝ := ∫ z in zone l u, (eval h z)⁺ ∂(Λ Plane)

variable {l u : ℝ} {h : Price}

lemma toll_nonneg (l u) (h) : 0 ≤ toll l u h :=
  integral_nonneg (fun _ => posPart_nonneg _)

lemma out_zone (hout : 0 < l ∨ u < 0) : 0 ∉ closure (zone l u) := by
  have hs : zone l u ⊆ Complex.im ⁻¹' Icc l u := fun _ h => Ioo_subset_Icc_self h
  intro h
  have : l ≤ 0 ∧ 0 ≤ u :=
    closure_minimal hs (isClosed_Icc.preimage Complex.continuous_im) h
  rcases hout with h|h
  · exact h.not_ge this.1
  · exact h.not_ge this.2

lemma im_zone (z) (hz : z ∈ zone l u) : |z.im| ≤ max (-l) u :=
  abs_le.mpr ⟨(neg_le.mpr (le_max_left ..)).trans hz.1.le,hz.2.le.trans (le_max_right ..)⟩

lemma zone_const (hout : 0 < l ∨ u < 0) (b : ℝ) :
    Integrable (fun _ => b) ((Λ Plane).restrict (zone l u)) :=
  integrableOn_const (Λ_lt_top (out_zone hout)).ne

lemma zone_eval (hout : 0 < l ∨ u < 0) (h) :
    Integrable (eval h) ((Λ Plane).restrict (zone l u)) :=
  (Λ_integrableOn_inner_band _ (out_zone hout) _ im_zone h.1).add (zone_const hout h.2)

lemma zone_pos (hgap : (0 < l ∨ u < 0) ∨ h.2 < 0) :
    Integrable (fun z => (eval h z)⁺) ((Λ Plane).restrict (zone l u)) := by
  rcases hgap with hout|hh
  · exact (zone_eval hout h).pos_part
  · exact Λ_integrableOn_affine_pos_band _ _ im_zone _ hh

lemma ofReal_toll (hgap : (0 < l ∨ u < 0) ∨ h.2 < 0) :
    ENNReal.ofReal (toll l u h) =
      ∫⁻ z in zone l u, ENNReal.ofReal (eval h z) ∂(Λ Plane) := by
  rw [toll,ofReal_integral_eq_lintegral_ofReal (zone_pos hgap)
    (.of_forall fun _ => posPart_nonneg _)]
  simp [posPart_def]

lemma toll_pair (hout : 0 < l ∨ u < 0) (h) :
    toll l u h + toll l u (-h) = ∫ z in zone l u, |eval h z| ∂(Λ Plane) := by
  rw [toll,toll,← integral_add (zone_pos (h := h) (.inl hout)) (zone_pos (h := -h) (.inl hout))]
  simp [posPart_add_negPart]


/-- Fixed slope, low intercept: arbitrarily small. -/
lemma toll_low (l u h) : Tendsto (fun B => toll l u (h - vert 0 B)) atTop (𝓝 0) := by
  have hneg (b : ℝ) (hb : h.2 < b) : (h - vert 0 b).2 < 0 := sub_neg.mpr hb
  nth_rw 2 [show (0:ℝ) = ∫ _z in zone l u, (0:ℝ) ∂(Λ Plane) by simp]
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ (zone_pos (.inr (hneg _ (lt_add_one _)))) ?_
  · exact (eventually_gt_atTop h.2).mono fun _ hb =>
      (zone_pos (.inr (hneg _ hb))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (h.2 + 1)] with b hb
    filter_upwards with z
    simp only [Real.norm_eq_abs,abs_of_nonneg (posPart_nonneg _),eval_sub,eval_vert]
    simp only [posPart_def]
    gcongr
  · filter_upwards with z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (eval h z)] with b hb
    symm
    simpa using hb


/-- Negative intercept, thin center band: arbitrarily small. -/
lemma toll_thin (hh : h.2 < 0) : Tendsto (fun a => toll (-a) a h) (𝓝 0) (𝓝 0) := by
  simp_rw [toll,← integral_indicator (meas_zone _ _)]
  nth_rw 2 [show (0:ℝ) = ∫ _z : Plane, (0:ℝ) ∂(Λ Plane) by simp]
  have hi (a) : Integrable ((zone (-a) a).indicator (fun z => (eval h z)⁺)) (Λ Plane) :=
    (integrable_indicator_iff (meas_zone ..)).mpr (zone_pos (.inr hh))
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun a => (hi a).aestronglyMeasurable) ?_ (hi 1) ?_
  · filter_upwards [ge_mem_nhds (show (0:ℝ)<1 from zero_lt_one)] with a ha
    filter_upwards with z
    by_cases hz : z ∈ zone (-a) a
    · have hs : z ∈ zone (-1) 1 :=
        ⟨(neg_le_neg ha).trans_lt hz.1,hz.2.trans_le ha⟩
      rw [indicator_of_mem hz,indicator_of_mem hs,
        Real.norm_eq_abs,abs_of_nonneg (posPart_nonneg _)]
    · rw [indicator_of_notMem hz,norm_zero]
      exact indicator_nonneg (fun _ _ => posPart_nonneg _) _
  · filter_upwards [strip_ae 0] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ge_mem_nhds (abs_pos.mpr hz)] with a ha
    symm
    have hza : z ∉ zone (-a) a := fun h => ha.not_gt (abs_lt.mpr h)
    exact indicator_of_notMem hza (fun z => (eval h z)⁺)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
