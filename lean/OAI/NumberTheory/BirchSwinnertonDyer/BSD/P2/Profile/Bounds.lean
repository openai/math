module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyUpper
import OAI.NumberTheory.BirchSwinnertonDyer.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

open Common Real MeasureTheory Set Filter
open scoped Matrix.Norms.Frobenius Topology

variable {p q : Profile} {F : Level} {A : ℝ}

lemma AtLevel.norm_fourier_le (hp : p.AtLevel F) (r : Irr F.G) (y : ℝ) :
    ‖p.fourier F r y‖ ≤ √r.d * ∫ z, |p.bal z| := by
  let := Fintype.ofFinite F.G
  have h := (p.integrable_balDown F).abs
  have he : ∫ z, |p.bal z| = ∫ z, |p.balDown F z| := by
    rw [← integral_res F h.aestronglyMeasurable]
    simp only [hp.balDown_resTime]
  rw [he, TimeType.integral_eq_sum h]
  rw [← Nat.card_eq_fintype_card]
  exact P1.norm_fourier_center_le r _ y

lemma HasVariation.mul_norm_fourier_le (hp : p.HasVariation A) (F : Level)
    (r : Irr F.G) (y : ℝ) : |y| * ‖p.fourier F r y‖ ≤ √r.d * A :=
  P1.mul_norm_fourier_center_le r (p.integrable_balDown_slice F) (hp.balDown F) y

lemma AtLevel.fourier_congr_ae (hp : p.AtLevel F) (hq : q.AtLevel F)
    (he : p.toFun =ᵐ[volume] q.toFun) (r : Irr F.G) (y : ℝ) :
    p.fourier F r y = q.fourier F r y := by
  have h := (hp.sub hq).norm_fourier_le r y
  have he' : (fun z ↦ |(p-q).bal z|) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [he] with z hz
    simp [bal, hz]
  rw [integral_congr_ae he'] at h
  simpa [sub_eq_zero] using h

lemma isNull_sub_of_ae (he : p.toFun =ᵐ[volume] q.toFun) : (p-q).IsNull := by
  obtain ⟨F,hp,hq⟩ := p.common_level q
  exact (hp.isNull_sub_iff hq).mpr fun r y _ ↦ hp.fourier_congr_ae hq he r y

lemma energy_congr_ae (he : p.toFun =ᵐ[volume] q.toFun) : p.energy = q.energy :=
  (isNull_sub_of_ae he).energy_eq

/-- Fixed-level estimate, expressed at scale `d`. -/
theorem energy_le (F : Level) :
    ∃ C > 0, ∀ p : Profile, p.AtLevel F → ∀ d ∈ Ioc (0 : ℝ) 1, ∀ A,
      p.HasVariation A → (∫ z, |p.bal z|) ≤ A*d →
      p.energy ≤ C * A^2 * d * (1 + log (1/d)) := by
  obtain ⟨C,hC,h⟩ := P1.spectralEnergy_le
  let D := log |(NumberField.discr F : ℝ)|
  have hD : 0 ≤ D := log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hf := F.degree_pos
  refine ⟨C * (D + F.degree * 2), by positivity, fun p hp d hd A hv hm ↦ ?_⟩
  rw [hp.energy_eq_spectral]
  refine (h F _ d hd A (fun r y ↦ (hp.norm_fourier_le r y).trans
    (mul_le_mul_of_nonneg_left hm (sqrt_nonneg _))) (hv.mul_norm_fourier_le F)).trans ?_
  have hd' := hd.1
  have hx : 1 ≤ 1/d := (le_div_iff₀ hd').mpr (by simpa using hd.2)
  have hh : D + F.degree * log (2 + 1/d) ≤ (D + F.degree * 2) * (1 + log (1/d)) := by
    rw [add_mul, mul_assoc (F.degree : ℝ)]
    refine add_le_add (le_mul_of_one_le_right hD (by linarith [log_nonneg hx]))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (log_le_log (by positivity) (show 2 + 1/d ≤ 3 * (1/d) by linarith)).trans ?_
    rw [log_mul (by positivity) (by positivity)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num), log_nonneg hx]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by ring))

lemma HasVariation.integral_abs_bal_short {a d : ℝ} (hp : p.HasVariation A)
    (hd : 0 ≤ d) (hs : ∀ z, p z ≠ 0 → z.t ∈ Icc (a-d) (a+d)) :
    ∫ z, |p.bal z| ≤ (2*A)*d := by
  let s : Set TimeAxis := TimeType.t ⁻¹' Icc (a-d) (a+d)
  have hv : volume s = ENNReal.ofReal (2*d) := by
    rw [TimeType.measurePreserving_t.measure_preimage measurableSet_Icc.nullMeasurableSet,
      volume_Icc, show a+d - (a-d) = 2*d by ring]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)]
  · refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := A)
      (f := fun z ↦ |p.bal z|)
      (by rw [hv]; exact ENNReal.ofReal_lt_top)
      (fun z _ ↦ by simpa using hp.abs_bal_le z)).trans (le_of_eq ?_))
    rw [Measure.real, hv, ENNReal.toReal_ofReal (by positivity)]
    ring
  · intro z hz
    simp [bal, not_ne_iff.mp (mt (hs z) hz)]

/-- Fixed-level short-support estimate, BV version. -/
theorem energy_le_short (F : Level) :
    ∃ C > 0, ∀ p : Profile, p.AtLevel F → ∀ d ∈ Ioc (0 : ℝ) 1, ∀ a : ℝ,
      (∀ z, p z ≠ 0 → z.t ∈ Icc (a-d) (a+d)) → ∀ A, p.HasVariation A →
      p.energy ≤ C * A^2 * d * (1 + log (1/d)) := by
  obtain ⟨C,hC,h⟩ := energy_le F
  refine ⟨4*C, by positivity, fun p hp d hd a hs A hv ↦ ?_⟩
  exact (h p hp d hd (2*A) (hv.mono (by linarith [hv.nonneg]))
    (hv.integral_abs_bal_short hd.1.le hs)).trans (le_of_eq (by ring))

private lemma variation_deriv_short {a d : ℝ} (hd : 0 < d)
    {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc (a-d) (a+d))
    (hf : Differentiable ℝ f) (hb : ∀ t, |deriv f t| ≤ A/d) :
    VariationBound f univ (2*A) := by
  have hg (t : ℝ) (ht : t ∉ Icc (a-d) (a+d)) : deriv f t = 0 := by
    have he : f =ᶠ[𝓝 t] fun _ ↦ 0 :=
      (isClosed_Icc.isOpen_compl.eventually_mem ht).mono fun x hx ↦
        not_ne_iff.mp (mt (@hs x) hx)
    rw [he.deriv_eq, deriv_const]
  have hi : Integrable (deriv f) :=
    (IntegrableOn.of_bound measure_Icc_lt_top (measurable_deriv _).aestronglyMeasurable
      _ (Eventually.of_forall hb)).integrable_of_forall_notMem_eq_zero hg
  refine (VariationBound.of_integral_deriv (fun t ↦ (hf t).hasDerivAt) hi).mono ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ show ‖deriv f t‖ = 0 by rw [hg t ht, norm_zero])]
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := A/d)
    (f := fun t ↦ ‖deriv f t‖) measure_Icc_lt_top
    (fun t _ ↦ by simpa using hb t)).trans (le_of_eq ?_))
  rw [volume_real_Icc, max_eq_left (by linarith)]
  field_simp
  ring

lemma hasVariation_of_deriv_short {a d : ℝ} (hd : 0 < d)
    (hs : ∀ z, p z ≠ 0 → z.t ∈ Icc (a-d) (a+d))
    (hb : ∀ g, Differentiable ℝ (fun t ↦ p.bal ⟨t,g⟩) ∧
      ∀ t, |deriv (fun t ↦ p.bal ⟨t,g⟩) t| ≤ A/d) : p.HasVariation (2*A) :=
  fun g ↦ variation_deriv_short hd
    (fun t ht ↦ hs ⟨t,g⟩ (fun e ↦ ht (by simp [bal,e]))) (hb g).1 (hb g).2

/-- Fixed-level short-support estimate, derivative version. -/
theorem energy_le_deriv_short (F : Level) :
    ∃ C > 0, ∀ p : Profile, p.AtLevel F → ∀ d ∈ Ioc (0 : ℝ) 1, ∀ a : ℝ,
      (∀ z, p z ≠ 0 → z.t ∈ Icc (a-d) (a+d)) → ∀ A,
      (∀ g, Differentiable ℝ (fun t ↦ p.bal ⟨t,g⟩) ∧
        ∀ t, |deriv (fun t ↦ p.bal ⟨t,g⟩) t| ≤ A/d) →
      p.energy ≤ C * A^2 * d * (1 + log (1/d)) := by
  obtain ⟨C,hC,h⟩ := energy_le_short F
  exact ⟨4*C, by positivity, fun p hp d hd a hs A hb ↦
    (h p hp d hd a hs (2*A) (hasVariation_of_deriv_short hd.1 hs hb)).trans
      (le_of_eq (by ring))⟩

theorem energy_cell :
    ∃ C > 0, ∀ (F : Level) (p : Profile), p.AtLevel F → ∀ L ∈ Ioc (0 : ℝ) 1,
      ∀ (a : ℝ) (g₀ : F.G) (A : ℝ),
      (∀ z, p z ≠ 0 → F.res z.g = g₀ ∧ z.t ∈ Icc a (a+L)) →
      p.HasVariation A →
      p.energy ≤ C * A^2 * L / F.degree *
        (log |(NumberField.discr F : ℝ)| / F.degree + log (2 + 1/L)) := by
  obtain ⟨C,hC,h⟩ := P1.spectralEnergy_cell
  refine ⟨C,hC,fun F p hp L hL a g₀ A hs hv ↦ ?_⟩
  rw [hp.energy_eq_spectral]
  refine h F _ L hL a g₀ A (fun g x hx ↦ ?_) (hv.balDown F g₀)
  obtain ⟨g,rfl⟩ := F.surjective_res g
  exact hs ⟨x,g⟩ (fun e ↦ hx (by simp [hp.signalDown_res, bal, e]))

variable {ι : Type*} {l : Filter ι} {f : ι → Profile}

lemma energy_small (F : Level) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : Profile, p.AtLevel F → p.HasVariation A →
      (∫ z, |p.bal z|) ≤ δ → p.energy < ε := by
  obtain ⟨C,_,h⟩ := energy_le F
  let B := max A 1
  have h₁ : Tendsto (fun d : ℝ ↦ d - log d * d) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id'.mpr nhdsWithin_le_nhds).sub
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one))
  have h₂ := h₁.const_mul (C * B^2)
  rw [mul_zero] at h₂
  obtain ⟨d,he,hd⟩ := ((h₂.eventually (gt_mem_nhds hε)).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  refine ⟨_, mul_pos (show 0 < B by unfold B; positivity) hd.1, fun p hp hv hm ↦
    (h p hp d hd B (hv.mono (le_max_left ..)) hm).trans_lt ?_⟩
  rw [one_div, log_inv]
  exact (le_of_eq (by ring : _ = C * B^2 * (d - log d * d))).trans_lt he

lemma tendsto_energy_zero (hf : ∀ᶠ i in l, (f i).AtLevel F)
    (hv : ∀ᶠ i in l, (f i).HasVariation A)
    (hm : Tendsto (fun i ↦ ∫ z, |(f i).bal z|) l (𝓝 0)) :
    Tendsto (fun i ↦ (f i).energy) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha ↦ Eventually.of_forall fun i ↦
    ha.trans_le (f i).energy_nonneg, fun ε hε ↦ ?_⟩
  obtain ⟨δ,hδ,h⟩ := energy_small F A hε
  filter_upwards [hf,hv,hm.eventually (ge_mem_nhds hδ)] using fun i ↦ h (f i)

lemma tendsto_energy_of_sub (hp : p.BV) (hf : ∀ᶠ i in l, (f i).BV)
    (he : Tendsto (fun i ↦ (f i - p).energy) l (𝓝 0)) :
    Tendsto (fun i ↦ (f i).energy) l (𝓝 p.energy) := by
  have h := he.sqrt
  rw [sqrt_zero] at h
  have h' : Tendsto (fun i ↦ √((f i).energy)) l (𝓝 (√(p.energy))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.mono fun i hi ↦
        hi.abs_sqrt_energy_sub_le hp) h)
  simpa only [sq_sqrt (energy_nonneg _)] using h'.pow 2

lemma tendsto_energy (hp : p.BV) (hf : ∀ᶠ i in l, (f i).AtLevel F)
    (hv : ∀ᶠ i in l, (f i).HasVariation A)
    (hm : Tendsto (fun i ↦ ∫ z, |(f i).bal z - p.bal z|) l (𝓝 0)) :
    Tendsto (fun i ↦ (f i).energy) l (𝓝 p.energy) := by
  obtain ⟨A',hv'⟩ := hp.exists_hasVariation
  obtain ⟨F',hf'⟩ := p.level
  exact tendsto_energy_of_sub hp (hv.mono fun _ hi ↦ hi.bv) (tendsto_energy_zero
    (F := F ⊔ F') (hf.mono fun _ hi ↦ (hi.mono le_sup_left).sub (hf'.mono le_sup_right))
    (hv.mono fun _ hi ↦ hi.sub hv') (by simpa using hm))

lemma tendsto_cross_of_sub {g : ι → Profile}
    (hp : p.BV) (hq : q.BV) (hf : ∀ᶠ i in l, (f i).BV) (hg : ∀ᶠ i in l, (g i).BV)
    (he : Tendsto (fun i ↦ (f i - p).energy) l (𝓝 0))
    (he' : Tendsto (fun i ↦ (g i - q).energy) l (𝓝 0)) :
    Tendsto (fun i ↦ (f i).cross (g i)) l (𝓝 (p.cross q)) := by
  unfold cross
  refine ((tendsto_energy_of_sub (hp.add hq)
    (hf.mp (hg.mono fun _ hj hi ↦ hi.add hj)) ?_).sub
    (tendsto_energy_of_sub hp hf he)).sub (tendsto_energy_of_sub hq hg he')
  have h := (he.add he').const_mul 2
  rw [add_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ energy_nonneg _) ?_ h
  filter_upwards [hf,hg] with i hi hj
  rw [add_sub_add_comm]
  exact (hi.sub hp).energy_add_le (hj.sub hq)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
