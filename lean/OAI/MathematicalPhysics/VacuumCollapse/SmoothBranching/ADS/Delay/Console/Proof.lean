module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console.Disk
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-! # Optical delay, conclusion

Relate the sourced Green integral to the horizon expectation, using
a polar change of variables in the oscillator representation.
Then assemble the optical theorem for all rays. The bridge is
`chart_delay`: compare `Chart.spectral_formula` with `Chart.green`,
using `Chart.density_lob` for the value of the source. The polar
formula provides exactly the radial integrability needed to apply
the Green identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped RealArith

open WGeo Inc Spin Chord
open Matrix MeasureTheory
open scoped ComplexConjugate Real Topology

open Set Filter
open Complex (I)

/-! ## Change of variables -/

section Measure

lemma mp_real : MeasurePreserving asReal := by
  have h₂ := Complex.volume_preserving_equiv_pi
  let e := (finSumFinEquiv (m := 2) (n := 2)).trans (Equiv.swap (1 : Fin 4) 2)
  have h := (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ))
  have hc := (h.comp (h₂.prod h₂)).comp (volume_preserving_piFinTwo (fun _ => ℂ))
  convert! hc using 1
  funext v i
  fin_cases i <;> rfl

lemma mp_mat {M : CM 2} (hd : ‖M.det‖ = 1) : MeasurePreserving (M *ᵥ ·) := by
  let L := (Matrix.toLin' M).restrictScalars ℝ
  have h : L.det = 1 := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq, hd, one_pow]
  change MeasurePreserving L volume volume
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (h ▸ one_ne_zero), h]
  simp

lemma mp_cols (d e : CV 2) (hd : ‖br d e‖ = 1) :
    MeasurePreserving (fun p : ℂ × ℂ => p.1 • d + p.2 • e) := by
  let M := Matrix.of (arr2 d e)
  have hm : ‖Mᵀ.det‖ = 1 := by
    rw [det_transpose, det_fin_two]
    rw [br_eq] at hd
    exact hd
  have h := (mp_mat hm).comp (volume_preserving_piFinTwo (fun _ => ℂ)).symm
  convert! h using 1
  funext p i
  rw [Function.comp_apply, mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm p.2]
  rfl

lemma Takes.comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → ℝ} {m : ℝ}
    (hf : Takes μ f m) {g : Y → X} (hg : MeasurePreserving g ν μ) :
    Takes ν (f ∘ g) m :=
  ⟨hg.integrable_comp_of_integrable hf.1, by
   rw [← hf.2, ← hg.map_eq, integral_map hg.measurable.aemeasurable]
   · rfl
   · rw [hg.map_eq]; exact hf.1.aestronglyMeasurable⟩

lemma scale_c {f : ℂ → ℝ} (hf : Integrable f) {u : ℂ} (hu : u ≠ 0) :
    Takes volume (fun ζ => ‖u‖^2 * f (u * ζ)) (∫ v, f v) := by
  let L := LinearMap.toContinuousLinearMap (Algebra.lmul ℝ ℂ u)
  have hd : |L.det| = ‖u‖^2 := by
    change |LinearMap.det (Algebra.lmul ℝ ℂ u)| = _
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_of_nonneg]
    positivity
  have hd' (x : ℂ) (_ : x ∈ (univ : Set ℂ)) :
      HasFDerivWithinAt L L univ x := L.hasFDerivAt.hasFDerivWithinAt
  have hj : InjOn L univ := fun _ _ _ _ h => mul_left_cancel₀ hu h
  have hm : L '' univ = univ :=
    eq_univ_of_forall (fun z => ⟨_, trivial, mul_div_cancel₀ z hu⟩)
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    .univ hd' hj f).mp hf.integrableOn
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume .univ hd' hj f
  rw [hm, hd, setIntegral_univ, setIntegral_univ] at he
  rw [hd, integrableOn_univ] at hi
  exact ⟨hi, he.symm⟩

/-- Blow up the second complex variable: v = uζ. -/
lemma triangle_change {f : ℂ × ℂ → ℝ} (hm : Measurable f) {m} (hf : Takes volume f m) :
    Takes (volume.prod volume) (fun p => ‖p.1‖^2 * f (p.1, p.1 * p.2)) m := by
  let g (p : ℂ × ℂ) := ‖p.1‖^2 * f (p.1, p.1 * p.2)
  have hg : Measurable g := by unfold g; fun_prop
  have hi : Integrable f (volume.prod volume) := hf.1
  have hn : ∀ᵐ u : ℂ, u ≠ 0 := by simp [ae_iff]
  have ha : ∀ᵐ u, Takes volume (fun ζ => g (u, ζ)) (∫ v, f (u, v)) := by
    filter_upwards [hi.prod_right_ae, hn] with u hu hu0
    exact scale_c hu hu0
  have hb : Integrable g (volume.prod volume) := by
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    refine ⟨ha.mono (fun _ h => h.1), hi.norm.integral_prod_left.congr ?_⟩
    filter_upwards [hi.prod_right_ae, hn] with u hu hu0
    simp only [g, norm_mul, norm_pow, norm_norm]
    exact (scale_c hu.norm hu0).2.symm
  refine ⟨hb, ?_⟩
  rw [integral_prod _ hb, ← hf.2, Measure.volume_eq_prod, integral_prod _ hi]
  exact integral_congr_ae (ha.mono fun _ h => h.2)

end Measure

/-! ## Triangular polar formula -/

section Polar

def upper : Set (ℂ × ℂ) := {p | ‖p.2‖ < ‖p.1‖}

lemma upper_meas : MeasurableSet upper := measurableSet_lt (by fun_prop) (by fun_prop)

def turn (p : ℂ × ℂ) := (conj p.2, conj p.1)

lemma turn_mp : MeasurePreserving turn :=
  let h := Complex.conjLIE.measurePreserving
  (h.prod h).comp Measure.measurePreserving_swap

lemma turn_mem (p : ℂ × ℂ) : turn p ∈ upper ↔ ‖p.1‖ < ‖p.2‖ := by simp [upper, turn]

def fold (f : ℂ × ℂ → ℝ) := upper.indicator (fun p => f p + f (turn p))

lemma fold_meas {f} (hm : Measurable f) : Measurable (fold f) :=
  (hm.add (hm.comp turn_mp.measurable)).indicator upper_meas

variable {f : ℂ × ℂ → ℝ} {m : ℝ}

lemma takes_fold (hf : Takes volume f m) (hz : ∀ p, ‖p.1‖ = ‖p.2‖ → f p = 0) :
    Takes volume (fold f) m := by
  let a := upper.indicator f
  let b := upperᶜ.indicator f
  have ha : Integrable a := hf.1.indicator upper_meas
  have hb : Integrable b := hf.1.indicator upper_meas.compl
  have ht := Takes.comp ⟨hb,rfl⟩ turn_mp
  have he : fold f = fun p => a p + (b ∘ turn) p := by
    funext p
    dsimp only [fold, a, b, Function.comp]
    rcases lt_trichotomy ‖p.1‖ ‖p.2‖ with h|h|h
    · have hu : p ∉ upper := not_lt.mpr h.le
      have hp : turn p ∉ upperᶜ := not_not.mpr ((turn_mem _).mpr h)
      rw [indicator_of_notMem hu, indicator_of_notMem hu, indicator_of_notMem hp, add_zero]
    · have hu : p ∉ upper := not_lt.mpr h.le
      have hp : turn p ∈ upperᶜ := (turn_mem _).not.mpr (not_lt.mpr h.ge)
      rw [indicator_of_notMem hu, indicator_of_notMem hu, indicator_of_mem hp,
        hz _ (by simp [turn,h]), add_zero]
    · have hu : p ∈ upper := h
      have hp : turn p ∈ upperᶜ := (turn_mem _).not.mpr (not_lt.mpr h.le)
      rw [indicator_of_mem hu, indicator_of_mem hu, indicator_of_mem hp]
  rw [he]
  refine ⟨ha.add ht.1, ?_⟩
  rw [integral_add ha ht.1, ht.2, ← hf.2]
  unfold a b
  rw [integral_indicator upper_meas, integral_indicator upper_meas.compl,
    integral_add_compl upper_meas hf.1]

lemma disk_polar {F : ℂ → ℝ}
    (h : Takes volume (fun ζ => if ‖ζ‖ < 1 then F ζ else 0) m) :
    Takes (volume.restrict (Ioo 0 1)) (fun r => r * av fun θ => F (polar r θ)) m := by
  have hs : Takes (volume.restrict (Ioi 0)) ((Iio 1).indicator
      (fun r => r * av fun θ => F (polar r θ))) m := by
    rw [← h.2]
    refine (radial h.1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    simp only [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    by_cases hx : r < 1
    · rw [indicator_of_mem (show r ∈ Iio 1 from hx)]
      simp only [ite_eq_left hx, polar, Complex.real_smul, smul_eq_mul, av]
    · rw [indicator_of_notMem (show r ∉ Iio 1 from hx)]
      simp only [ite_eq_right hx, integral_zero, smul_zero]
  obtain ⟨hi,he⟩ := hs
  rw [← IntegrableOn, integrableOn_indicator_iff measurableSet_Iio, inter_comm,
    Ioi_inter_Iio] at hi
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio] at he
  exact ⟨hi,he⟩

/-- Fundamental region `‖p.2‖ < ‖p.1‖`; complex ratio `ζ`.
Here `f` vanishes at equality. `G ζ` gives the radial input of
the integral in each complex line, after pairing with the reflected line. -/
lemma polar_triangle (hm : Measurable f) (hf : Takes volume f m)
    (hz : ∀ p, ‖p.1‖ = ‖p.2‖ → f p = 0) (G : ℂ → ℝ → ℝ)
    (hG : ∀ ζ, ζ ≠ 0 → ‖ζ‖ < 1 → ∀ t : ℝ, 0 < t → ∀ θ,
      let u := t * cis θ
      t^2 * (f (u,u*ζ) + f (turn (u,u*ζ))) = G ζ (t^2)) :
    Takes (volume.restrict (Ioo 0 1)) (fun r => r * av fun θ =>
      π * ∫ s in Ioi 0, G (polar r θ) s) m := by
  obtain ⟨hi,he⟩ := triangle_change (fold_meas hm) (takes_fold hf hz)
  rw [integral_prod_symm _ hi] at he
  refine disk_polar (F := fun ζ => π * ∫ s in Ioi 0, G ζ s)
    (Takes.congr ⟨hi.integral_prod_right, he⟩ ?_)
  have hn : ∀ᵐ ζ : ℂ, ζ ≠ 0 := by simp [ae_iff]
  filter_upwards [hi.prod_left_ae, hn] with ζ hζ hζ0
  by_cases h : ‖ζ‖ < 1
  · rw [ite_eq_left h]
    refine radial_point hζ (G ζ) (fun t ht θ => ?_)
    have hn : ‖t * cis θ‖ = t := by
      rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hu : (t * cis θ, t * cis θ * ζ) ∈ upper := by
      change ‖_ * ζ‖ < _
      rw [norm_mul, hn]
      exact mul_lt_of_lt_one_right ht h
    rw [hn, fold, indicator_of_mem hu]
    exact hG ζ hζ0 h t ht θ
  · have hu (u : ℂ) : (u, u*ζ) ∉ upper := by
      change ¬ ‖u*ζ‖ < ‖u‖
      rw [norm_mul, not_lt]
      exact le_mul_of_one_le_right (norm_nonneg _) (not_lt.mp h)
    simp only [fold, indicator_of_notMem (hu _), mul_zero, integral_zero, ite_eq_right h]

end Polar

/-! ## The symbol at the horizon -/

lemma symbol_eq_zero (Z W : Tw) (he : ‖crossX Z W‖^2 = ‖crossY Z W‖^2) :
    symbol Z W = 0 := by
  have h := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  simp [symbol, h, Pack.Bessel.f]

lemma symbol_ratio {Z W : Tw} {r s : ℝ} (hr : r ∈ Ioo 0 1) (hs : 0 < s)
    (hx : ‖crossX Z W‖^2 = r^2 * s) (hy : ‖crossY Z W‖^2 = s) :
    symbol Z W = s * kernel r := by
  have h₀ := hr.1
  have hY : 0 < ‖crossY Z W‖ :=
    (norm_nonneg _).lt_of_ne (fun h => by rw [← h] at hy; rarith [hy, hs])
  have h : ‖crossX Z W‖ = r * ‖crossY Z W‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [mul_pow, hx, hy])
  have hX : 0 < ‖crossX Z W‖ := h.symm ▸ mul_pos h₀ hY
  rw [symbol, ite_eq_left ⟨norm_pos_iff.mp hX, norm_pos_iff.mp hY⟩, Pack.Bessel.f, hx, hy, h,
    Real.log_mul h₀.ne' hY.ne', add_sub_cancel_right, abs_of_neg (Real.log_neg h₀ hr.2),
    abs_of_neg, kernel, height]
  · ring
  · exact sub_neg.mpr (mul_lt_of_lt_one_left hs (sub_pos.mp (high hr)))

def emitter (y : CV 2) : Tw := (asReal y, 0)

lemma emitter_X (ξ : V 4) (y : CV 2) :
    ‖crossX (0,ξ) (emitter y)‖^2 =
      (N y ⬝ᵥ N (asSpin ξ) + E y * E (asSpin ξ)) / 8 := by
  rw [emitter, crossX, asSpin_zero, dotProduct_zero, asSpin_asReal, zero_sub,
    norm_div, norm_neg, Complex.norm_ofNat, dot_hopf]
  ring

lemma emitter_Y (ξ : V 4) (y : CV 2) :
    ‖crossY (0,ξ) (emitter y)‖ = ‖crossX (0,ξ) (emitter (star y))‖ := by
  rw [emitter, emitter, crossY, crossX, asSpin_zero, dotProduct_zero,
    asSpin_asReal, dotProduct_zero, asSpin_asReal, star_dotProduct, star_star,
    norm_div, norm_div, zero_sub, zero_sub, norm_neg, norm_neg, norm_star, dotProduct_comm]

lemma emitter_star [SymbolAPI] (Z : Tw) (y : CV 2) :
    symbol Z (emitter (star y)) = symbol Z (emitter y) := by
  have h : rtFlip (emitter y) = emitter (star y) := by
    apply Prod.ext <;> apply asSpin_injective <;>
      simp only [rtFlip, emitter, asSpin_flip, asSpin_asReal, asSpin_zero, star_zero]
  rw [← h, symbol_comm, symbol_flip, symbol_comm]

lemma grazing {ξ : V 4} (h : alt (asSpin ξ) = 0) (x : V 4) :
    symbol (0,ξ) (x,0) = 0 := by
  rw [← asReal_asSpin x, ← emitter]
  apply symbol_eq_zero
  rw [emitter_Y, emitter_X, emitter_X, N_star, E_star, sub_dotProduct,
    smul_dotProduct, ← alt, h, smul_zero, sub_zero]

namespace Chart

variable {H : S3} (g : Chart H)

def point (p : ℂ × ℂ) := p.1 • g.v + p.2 • star g.v

lemma point_turn (p : ℂ × ℂ) : g.point (turn p) = star (g.point p) := by
  rw [point, turn, point, star_add, star_smul, star_smul, star_star, add_comm]
  rfl

lemma point_line (u ζ : ℂ) : g.point (u,u*ζ) = u • g.ψ ζ := by
  rw [point, ψ, smul_add, smul_smul]

lemma br_point (p : ℂ × ℂ) : ‖br g.v (g.point p)‖ = ‖p.2‖ := by
  have h := br_lin g.v (star g.v) 1 0 p.1 p.2
  rw [g.br_v, one_smul, zero_smul, add_zero, zero_mul, one_mul, sub_zero] at h
  rw [point, h, norm_mul, norm_neg, Complex.norm_I, mul_one]

/-- Incident pure-momentum twistor. -/
def Focus (ξ : V 4) := N (asSpin ξ) = (-4 : ℝ) • ((g.z 0)⁻¹ • N g.v)

variable {g} {ξ : V 4} (h : g.Focus ξ)
include h

lemma x_point (p : ℂ × ℂ) :
    ‖crossX (0,ξ) (emitter (g.point p))‖^2 = ‖p.2‖^2 / g.z 0 := by
  have hz := g.zpos 0
  have hv : E g.v = g.z 0 := by rw [z, ψ_zero]
  have he : E (asSpin ξ) = 4 := by
    rw [← rad_N, h, rad_smul, rad_smul, rad_N, hv, abs_of_pos (inv_pos.mpr hz),
      inv_mul_cancel₀ hz.ne']
    norm_num
  rw [emitter_X, he, h, dotProduct_smul, dotProduct_smul, dotProduct_comm, hopf_dist,
    g.br_point, hv, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma y_point (p : ℂ × ℂ) :
    ‖crossY (0,ξ) (emitter (g.point p))‖^2 = ‖p.1‖^2 / g.z 0 := by
  rw [emitter_Y, ← point_turn, x_point h, turn, Complex.norm_conj]

lemma symbol_point {ζ u : ℂ} (hζ : ‖ζ‖ ∈ Ioo 0 1) (hu : 0 < ‖u‖) :
    symbol (0,ξ) (emitter (g.point (u,u*ζ))) = (‖u‖^2 / g.z 0) * kernel ‖ζ‖ := by
  refine symbol_ratio hζ (div_pos (by positivity) (g.zpos _)) ?_ (y_point h _)
  rw [x_point h, norm_mul]
  ring

end Chart

/-! ## Horizon integral in polar coordinates -/

lemma amp {b : GravOsc} (hb : Grav.State b) (d : CV 2) (t θ : ℝ) :
    ‖b (asReal ((t * cis θ) • d))‖ = ‖b (line d t)‖ := by
  change ‖b (line d (t * cis θ))‖ = _
  rw [chiral_line hb, norm_mul, norm_pow, norm_cis, one_pow, one_mul]

namespace Chart

variable {H : S3} (g : Chart H)

def signalWeight (b : GravOsc) (ξ : V 4) (p : ℂ × ℂ) := weight b ξ (asReal (g.point p))

def spectral (b : GravOsc) (ζ : ℂ) (s : ℝ) :=
  (kernel ‖ζ‖ / g.z 0) * (s^2 *
    (‖b (line (g.ψ ζ) (√s))‖^2 + ‖b (line (star (g.ψ ζ)) (√s))‖^2))

lemma integral_spectral (b : GravOsc) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    (∫ s in Ioi 0, g.spectral b (polar r θ) s) =
      (kernel r / g.z 0) * fluence b (g.ψ (polar r θ)) := by
  have hn : ‖polar r θ‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr).mp (norm_polar ..)
  simp only [spectral, hn, integral_const_mul, fluence]

variable {g} {ξ : V 4} (h : g.Focus ξ)
include h

lemma signal_zero (b : GravOsc) (p : ℂ × ℂ) (hp : ‖p.1‖ = ‖p.2‖) :
    g.signalWeight b ξ p = 0 := by
  rw [signalWeight, weight, ← emitter, symbol_eq_zero, mul_zero]
  rw [x_point h, y_point h, hp]

variable [SymbolAPI] {b : GravOsc} (hb : Grav.State b)
include hb

lemma signal_line (ζ : ℂ) (hζ : ζ ≠ 0) (h₁ : ‖ζ‖ < 1) (t : ℝ) (ht : 0 < t) (θ : ℝ) :
    let u := t * cis θ
    t^2 * (g.signalWeight b ξ (u,u*ζ) + g.signalWeight b ξ (turn (u,u*ζ))) =
      g.spectral b ζ (t^2) := by
  have hn : ‖t * cis θ‖ = t := by
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  dsimp only
  rw [signalWeight, signalWeight, weight, weight, ← emitter, ← emitter, point_turn, emitter_star,
    symbol_point h ⟨norm_pos_iff.mpr hζ,h₁⟩ (by rwa [hn]), hn, point_line, amp hb,
    star_smul, Complex.star_def, map_mul, Complex.conj_ofReal, conj_cis, amp hb,
    spectral, Real.sqrt_sq ht.le]
  ring

lemma spectral_formula :
    Takes (volume.restrict (Ioo 0 1))
      (fun r => r * av fun θ => π * ∫ s in Ioi 0, g.spectral b (polar r θ) s)
      (expect (0,ξ) b b).re := by
  have hm : MeasurePreserving (asReal ∘ g.point) :=
    mp_real.comp (mp_cols g.v (star g.v) (by rw [g.br_v, norm_neg, Complex.norm_I]))
  obtain ⟨hi,he⟩ := horizon_re hb.rapid ξ
  have hp (f : Tw → Tw → ℝ) (hf : Measurable (Function.uncurry f)) :
      Measurable (fun z : V 4 => f (0,ξ) (z,0)) :=
    hf.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hs : Measurable (weight b ξ) :=
    (hb.rapid.continuous.measurable.norm.pow_const (2:ℕ)).mul (hp symbol measurable_symbol)
  have ht : Takes volume (weight b ξ) (expect (0,ξ) b b).re := ⟨hi,he.symm⟩
  exact polar_triangle (f := g.signalWeight b ξ) (hs.comp hm.measurable)
    (ht.comp hm) (signal_zero h b) (g.spectral b) (signal_line h hb)

end Chart

/-! ## Delay from the sourced profile -/

def toll (a : GravOsc) (Z : Tw) := 64*π^3 * (expect Z a a).re

section Sourced

variable [SymbolAPI] [OscAPI] [SchAPI] [TT.Theory]
  {H : S3} {t : ℝ} {a : GravOsc} (ha : Grav.State a)
  {G G' : Rep} {u} (hu : Second a G G' t (pole H) u)
include ha hu

lemma chart_delay (g : Chart H) {ξ : V 4} (h : g.Focus ξ) :
    g.w 0 ⬝ᵥ u (g.w 0) = toll (rotate H t a) (0,ξ) := by
  have hz := g.zpos 0
  have ht := (Chart.spectral_formula h (state_rotate H t ha)).smul (128*π^4 * g.z 0)
  have hg := g.green hu.toProfile (ht.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [smul_eq_mul, ← mul_assoc, Chart.sourceAvg, av, av, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    rw [g.integral_spectral _ hr.1.le, g.density_lob ha hu hr θ]
    field_simp))
  rw [smul_eq_mul] at hg
  apply mul_left_cancel₀ (show 2*π * g.z 0 ≠ 0 by positivity)
  rw [mul_assoc, hg, toll]
  ring

lemma upper_delay {Z : Tw} {w : V 3} (hw : w ⬝ᵥ w = 1)
    (hm : 0 ≤ mu (pole H) w) (hp : OnRay Z t (pole H, w)) :
    w ⬝ᵥ u w = toll a Z := by
  rw [toll, ← expect_wind H t Z ha.rapid]
  rcases hm.eq_or_lt with he | hpos
  · obtain ⟨n,rfl⟩ := dir_onto H w
    obtain ⟨ξ,hZ,hξ⟩ := pure H t hp
    have hg : alt (asSpin ξ) = 0 := by
      rw [alt, hξ, dotProduct_smul, ← mu_dir H, ← he, smul_zero]
    rw [hu.boundary _ hw he.symm, dotProduct_zero, hZ,
      (horizon_re (state_rotate H t ha).rapid ξ).2]
    simp only [weight, grazing hg, mul_zero, integral_zero]
  · obtain ⟨g,rfl⟩ := Chart.find H hw hpos
    rw [Chart.w, Chart.vec_zero, ← map_smul] at hp
    obtain ⟨ξ,hZ,hξ⟩ := pure H t hp
    rw [hZ]
    exact chart_delay ha hu g hξ

end Sourced

/-! ## Both chords, all rays -/

lemma mirror_k (H : S3) (d : CV 2) :
    rMirror (pole H, k H d) = (pole H, k H (star d)) := by
  have e : S3.mirror (pole H) = pole H := Subtype.ext (pole_neg _)
  rw [rMirror, e, neg_mulVec, k_mirror]

lemma mirror_mu (H : S3) (d : CV 2) :
    mu (pole H) (k H (star d)) = -mu (pole H) (k H d) := by
  rw [k, k, mu_dir, mu_dir, N_star, dotProduct_sub, dotProduct_smul, e3_dot,
    smul_eq_mul, alt]
  ring

section Deliver

variable [SymbolAPI] [OscAPI] [SchAPI] [TT.Theory] [RaysAPI] [Chord.Theory]
  {a : GravOsc} {g h : Rep} (hI : Input a g h) {Z : Tw} {t : ℝ}
include hI

lemma deliver {q : S3} (hq : S3.z q = 0) {w : V 3} (hw : w ⬝ᵥ w = 1)
    (hp : OnRay Z t (q,w)) : Delivers g h t (q,w) (toll a Z) := by
  obtain ⟨H,rfl⟩ := pole_onto hq
  obtain ⟨_,h₁,hs⟩ := Chord.Theory.profiles hI t hq
  obtain ⟨u,hu⟩ := hs (first_zero h₁)
  rcases le_total 0 (mu (pole H) w) with hm|hm
  · rw [← upper_delay hI.state hu hw hm hp]
    exact (hu.chord w hw hm).1
  obtain ⟨n,rfl⟩ := dir_onto H w
  obtain ⟨d,rfl⟩ := onto_N n
  rw [dir_dot] at hw
  have hd : E d = 1 := by rw [← rad_N, rad, hw, Real.sqrt_one]
  have hu' := k_unit H ((E_star d).trans hd)
  have hm' : 0 ≤ mu (pole H) (k H (star d)) := by rw [mirror_mu]; exact neg_nonneg.mpr hm
  rw [← k] at hp
  have hp' := hp.mirror
  rw [mirror_k] at hp'
  have hc := (hu.chord _ hu' hm').2
  rw [mirror_k, star_star, upper_delay hI.state hu hu' hm' hp', toll, expect_flip] at hc
  exact hc

end Deliver

lemma neg_height (q : S3) : S3.z (-q) = -S3.z q := reQ_neg _

lemma hits_wall [Ray.FlowTheory] (t : ℝ) {p : Ray.Point} (hp : p.2 ≠ 0) :
    ∃ s, S3.z (Ray.flow Ray.empty .pos t s p).1 = 0 := by
  let f (s : ℝ) := S3.z (Ray.flow Ray.empty .pos t s p).1
  have hf : Continuous f := by
    have h : Continuous (fun s => Ray.pack (Ray.flow Ray.empty .pos t s p)) :=
      continuous_iff_continuousAt.mpr fun s => (Ray.empty_good.flow_deriv .pos t s hp).continuousAt
    exact (continuous_apply _).comp h.fst
  have hm : f (t+π) = -f t := by
    unfold f
    rw [Ray.flow_empty_pi _ _ hp, Ray.empty_good.flow_self _ _ hp, neg_height]
  rcases le_total (f t) 0 with h|h
  · exact intermediate_value_univ t (t+π) hf ⟨h, by rwa [hm, neg_nonneg]⟩
  · exact intermediate_value_univ (t+π) t hf ⟨by rwa [hm, neg_nonpos], h⟩

section All

variable [SymbolAPI] [OscAPI] [SchAPI] [TT.Theory] [RaysAPI] [Chord.Theory]
  [Ray.FlowTheory] [Ray.TaylorTheory]
  {a : GravOsc} {g h : Rep} (hI : Input a g h) {Z : Tw} {t : ℝ} {p : Ray.Point}
include hI

lemma half_pair (hp : OnRay Z t p) (hq : S3.z p.1 = 0) (hw : p.2 ⬝ᵥ p.2 = 1) :
    Ray.delay1 (doubled g) t p = 0 ∧
    Ray.delay2 (doubled g) (doubled h) t p = 2 * toll a Z := by
  have hq' : S3.z (-p.1) = 0 := by rw [neg_height, hq, neg_zero]
  have hp' := hp.flow (t+π)
  rw [Ray.flow_empty_pi _ _ hp.ne] at hp'
  obtain ⟨y,hy,hy'⟩ := deliver hI hq hw hp
  obtain ⟨z,hz,hz'⟩ := deliver hI hq' hw hp'
  obtain ⟨h₁,h₂⟩ := Ray.TaylorTheory.chord (Chord.Theory.coeff hI.fst)
    (Chord.Theory.coeff hI.snd) hp.ne hy hz
  refine ⟨h₁, h₂.trans ?_⟩
  rw [two_mul]
  exact congrArg₂ _ hy' hz'

lemma on_wall (hp : OnRay Z t p) (hq : S3.z p.1 = 0) :
    Ray.delay1 (doubled g) t p = 0 ∧
    Ray.delay2 (doubled g) (doubled h) t p = 2 * toll a Z := by
  have hr := rad_pos_iff.mpr hp.ne
  let c := √((rad p.2)⁻¹)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hs := sq_pos_of_pos hc
  have hw : (c^2 • p.2) ⬝ᵥ (c^2 • p.2) = 1 := by
    unfold c
    rw [Real.sq_sqrt (by positivity), smul_dotProduct, dotProduct_smul,
      ← rad_sq, smul_eq_mul, smul_eq_mul]
    field_simp
  obtain ⟨h₁,h₂⟩ := half_pair hI (hp.smul hc.ne') hq hw
  have he : toll a (c • Z) = c^2 * toll a Z := by
    rw [toll, toll, expect_hom, ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_left_comm]
  rw [Ray.delay1_hom _ _ hp.ne hs] at h₁
  rw [Ray.delay2_hom (Chord.Theory.coeff hI.fst) _ _ hp.ne hs, he, mul_left_comm 2] at h₂
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hs.ne', mul_left_cancel₀ hs.ne' h₂⟩

lemma muted : Ray.Muted (doubled g) := by
  intro s p hp
  obtain ⟨Z,hZ⟩ := exists_onRay s hp
  obtain ⟨b,hb⟩ := hits_wall s hp
  rw [← Ray.delay1_shift (Chord.Theory.coeff hI.fst) s b hp]
  exact (on_wall hI (hZ.flow b) hb).1

lemma full (hp : OnRay Z t p) :
    Ray.delay2 (doubled g) (doubled h) t p = 2 * toll a Z := by
  obtain ⟨b,hb⟩ := hits_wall t hp.ne
  rw [← Ray.delay2_shift (Chord.Theory.coeff hI.fst) (Chord.Theory.coeff hI.snd)
    (muted hI) t b hp.ne]
  exact (on_wall hI (hp.flow b) hb).2

end All

/-! ## Assembly -/

@[instance_reducible] def optical : OptNorm := ⟨64*π^3, by positivity⟩

attribute [local instance] optical

theorem provide [SymbolAPI] [OscAPI] [SchAPI] [TT.Theory] [RaysAPI] [Chord.Theory]
    [Ray.FlowTheory] [Ray.TaylorTheory] : @API optical where
  coeff := Chord.Theory.coeff
  delay1 hI t _ hp := muted hI t _ hp
  delay2 hI _ _ _ hp := by
    rw [full hI hp, mul_assoc]
    rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Delay.Console.optical SmoothBranching.ADS.Delay.Console.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console
