module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.ShoalEnergy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Roll

/-!
# The critical-line series
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {d : ℝ} {m : ℂ → ℝ} {h : Shoal m d} {p : ℕ} {a C : ℝ}

lemma Current.haar (b : Current h a C) : Bank h μ (crest m) C := by
  refine ⟨b.nonneg, fun _ => crest_zero, fun hp n s hs => ?_⟩
  apply pays_phase (continuous_finsetSum _ (fun z _ => continuous_crest m z))
  exact fun Y => (b.night Y).pay hp n s hs

lemma Current.line (b : Current h a C) (hp : p ≠ 0) (n : ℕ) :
    ∀ᶠ s : Finset ℝ in atTop,
      Pays μ p (fun ω => Z m ω - ∑ t ∈ s, lineTerm m t ω) (wallet d C p n) := by
  filter_upwards [eventually_ge_atTop ((h.through n).image Complex.im)] with s hs
  have P := b.haar.tail_of hp n (s.image (fun t : ℝ => t * Complex.I)) (by
    intro z hz hz' ω
    apply _root_.ite_eq_right
    intro e
    exact hz' (Finset.mem_image.mpr ⟨z.im, hs (Finset.mem_image_of_mem _ hz),
      Complex.ext (by simp [e]) (by simp)⟩))
  simpa only [← h.Z_cast, Finset.sum_image axis_injective.injOn, crest_lineTerm] using P

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Pays.re {α : Type} [MeasurableSpace α] {ν : Measure α} {f : α → ℂ}
    (h : Pays ν p f C) : Pays ν p (fun x => (f x).re) C :=
  h.mono (Complex.continuous_re.comp_aestronglyMeasurable h.meas)
    (.of_forall (fun _ => Complex.abs_re_le_norm _))

lemma Shoal.phases (h : Shoal m d) : Phases m := by
  obtain ⟨C,b⟩ := h.current zero_lt_one
  refine ⟨h.Z_measurable, Z_odd m, ?_, ?_⟩
  · intro q _ hq
    obtain ⟨p,hp⟩ := ENNReal.exists_nat_gt hq
    have hne : p ≠ 0 := by rintro rfl; simp at hp
    simpa only [← h.Z_cast, Complex.ofReal_re] using
      (b.haar.total hne).re.mem.mono_exponent hp.le
  · intro q _ hq
    obtain ⟨p,hp⟩ := ENNReal.exists_nat_gt hq
    have hne : p ≠ 0 := by rintro rfl; simp at hp
    refine tendsto_order.mpr ⟨by simp, fun ε hε => ?_⟩
    obtain ⟨n,hn⟩ := ((ENNReal.tendsto_ofReal (wallet_tends d C p)).eventually
      (gt_mem_nhds (show ENNReal.ofReal 0 < ε by simpa))).exists
    filter_upwards [b.line hne n] with s hs
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp.le).trans_lt (hs.le.trans_lt hn)

lemma Shoal.perfect (h : Shoal m d) : ReadsAt ⊤ (fun y => Z m (phase y)) (Z m) := by
  refine ⟨h.Z_measurable.comp continuous_phase.measurable, h.Z_measurable, ?_⟩
  intro p hp ε hε
  obtain ⟨C,b⟩ := h.current zero_lt_one
  obtain ⟨n,hn⟩ := ((wallet_tends d C p).eventually (ge_mem_nhds hε)).exists
  refine ⟨fun ω => (∑ z ∈ h.through n, crest m z ω).re,
    Complex.continuous_re.comp (continuous_finsetSum _ (fun z _ => continuous_crest m z)), ?_, ?_⟩
  · simpa only [← h.Z_cast, Complex.sub_re, Complex.ofReal_re] using
      (b.haar.tail hp n _ (by rfl)).re.weaken hn
  · refine .of_forall (fun Y => ?_)
    simpa only [← h.Z_cast, Complex.sub_re, Complex.ofReal_re] using
      ((b.night Y).tail hp n _ (by rfl)).re.weaken hn

lemma Shoal.day_night (h : Shoal m d) (z : ℂ) :
    Tendsto (fun y => slice m z y - crest m z (phase y)) atTop (𝓝 0) := by
  by_cases hz : m z = 0
  · simp [slice_zero hz, crest_zero hz]
  rcases (h.left z hz).eq_or_lt with e|e
  · simp [crest_phase, e]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [crest_phase, _root_.ite_eq_right e.ne, sub_zero, slice, norm_mul, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
  simpa [Function.comp_def] using Filter.Tendsto.const_mul ‖(m z : ℂ) / z‖
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg e))

lemma Shoal.fading (h : Shoal m d) (hp : p ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y in atTop, Pays (tile Y) p (fun y => h.ocean y - Z m (phase y)) ε := by
  obtain ⟨C,b⟩ := h.current zero_lt_one
  have hd : 0 < ε/3 := by positivity
  obtain ⟨n, hn⟩ := ((wallet_tends d C p).eventually (ge_mem_nhds hd)).exists
  let s := h.through n
  let f y := ∑ z ∈ s, (slice m z y - crest m z (phase y))
  have cf : Continuous f := continuous_finsetSum _ (fun z _ =>
    (continuous_slice m z).sub ((continuous_crest m z).comp continuous_phase))
  have tf : Tendsto f atTop (𝓝 0) := by
    simpa [f] using tendsto_finsetSum s (fun z _ => h.day_night z)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (tf.norm.eventually
    (ge_mem_nhds (by simpa : ‖(0:ℂ)‖ < ε/3)))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop A] with Y hy ha
  have pay : Pays (tile Y) p f (ε/3) :=
    pays_bound hp cf.aestronglyMeasurable
      ((tile_mem Y).mono (fun y k => hA y (ha.trans k.1.le)))
  have day := (b.day hy).tail hp n s (by rfl)
  have night := (b.night Y).tail hp n s (by rfl)
  refine (((day.add pay).add night.neg).re.weaken (by linarith)).congr
    (.of_forall fun y => ?_)
  simp only [← h.ocean_cast, ← h.Z_cast, f, Finset.sum_sub_distrib, Complex.add_re,
    Complex.neg_re, Complex.sub_re, Complex.ofReal_re]
  ring

lemma Shoal.fast (h : Shoal m d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ) (n : ℕ),
    Pays (tile Y) 2 (fun y => Z m (phase y) - ∑ z ∈ h.through n, crest m z (phase y))
      (C * (((n:ℝ)+1)^d * Real.exp (-(n:ℝ) / 2))) := by
  obtain ⟨C,b⟩ := h.current zero_lt_one
  refine ⟨C*2^(d+1), mul_nonneg b.nonneg (by positivity), fun Y n => ?_⟩
  simpa only [← h.Z_cast, wallet_two] using
    (b.night Y).tail (p := 2) (by decide) n (h.through n) (by rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
