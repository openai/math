module

public import OAI.NumberTheory.BSD.Prob.Law.Limits

/-!
# Convergence to Dirac laws
-/

public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.BSD.Law

lemma scale_shift (m : Law) (t a : ℝ) :
    (m.shift t).scale a = (m.scale a).shift (a*t) := by
  apply μ_injective
  rw [μ_scale, μ_shift, μ_shift, μ_scale,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_add]

lemma scale_dirac (t a : ℝ) :
    (dirac t).scale a = dirac (a*t) := by
  apply ext_call
  intro s
  simp [scale, call_of, μ_dirac]

lemma call_near_zero (m : Law) (s : ℝ) :
    |m.call s - m.mass * (1 : Law).call s| ≤ m.absMean := by
  have z : (m.scale 0).call s = m.mass * (1 : Law).call s := by
    simp [scale, call_of, mass]
  simpa only [call_scale _ zero_lt_one, div_one, z, sub_zero, abs_one, one_mul] using
    m.call_scale_lip 1 0 s

variable {ι : Type*} {l : Filter ι} {f : ι → Law}

lemma tendsto_one_iff :
    Tendsto f l (𝓝 1) ↔
      Tendsto (fun i => (f i).mass) l (𝓝 1) ∧
      Tendsto (fun i => (f i).absMean) l (𝓝 0) := by
  constructor
  · exact fun h => ⟨by simpa using h.law_mass, by simpa using h.law_absMean⟩
  rintro ⟨hm, h⟩
  rw [tendsto_iff, mass_one, mean_one]
  refine ⟨hm, squeeze_zero_norm (fun i => abs_mean_le (f i)) h, fun s => ?_⟩
  have e : Tendsto (fun i => (f i).call s - (f i).mass * (1 : Law).call s) l (𝓝 0) :=
    squeeze_zero_norm (fun i => (f i).call_near_zero s) h
  simpa only [sub_add_cancel, zero_add, one_mul] using e.add (hm.mul_const ((1 : Law).call s))

lemma tendsto_dirac_iff {t : ℝ} :
    Tendsto f l (𝓝 (dirac t)) ↔
      Tendsto (fun i => (f i).mass) l (𝓝 1) ∧
      Tendsto (fun i => ((f i).shift (-t)).absMean) l (𝓝 0) := by
  have e : Tendsto f l (𝓝 (dirac t)) ↔
      Tendsto (fun i => (f i).shift (-t)) l (𝓝 1) := by
    constructor
    · intro h
      have a := (continuous_shift.tendsto (dirac t, -t)).comp
        (h.prodMk_nhds tendsto_const_nhds)
      simpa only [Function.comp_def, shift, ← dirac_add, add_neg_cancel, dirac_zero] using a
    · intro h
      have a := (continuous_shift.tendsto (1, t)).comp
        (h.prodMk_nhds tendsto_const_nhds)
      simpa only [Function.comp_def, shift, mul_assoc, ← dirac_add, neg_add_cancel,
        dirac_zero, one_mul, mul_one] using a
  simp only [e, tendsto_one_iff, mass_shift]

end OAI.NumberTheory.BSD.Law
