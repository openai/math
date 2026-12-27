module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Decomposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Jensen.Poisson

open Potential

/-- Integral against a density has its positive contributions at least
as large as its negative contributions. -/
def Nonloss (u : ℝ → EReal) (j : ℝ → ℝ≥0∞) : Prop :=
  (∫⁻ y, j y * (-(u y)).toENNReal) ≤ ∫⁻ y, j y * (u y).toENNReal

/-- Reverse Fatou with allowance for an error in the majorant that
tends to zero in L¹, as needed to undo the constant perturbation
in applying the Poisson estimate at large real points. -/
lemma nonloss_limit {f : ℕ → ℝ → EReal} {k : ℕ → ℝ → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hk : ∀ n, Measurable (k n))
    (h : ∀ n, Nonloss (f n) (k n))
    {u : ℝ → EReal} (hu : ∀ y, limsup (fun n ↦ f n y) atTop ≤ u y)
    {j : ℝ → ℝ≥0∞} (hj : ∀ y, j y ∈ Ioo 0 ∞)
    (hj' : ∀ y, Tendsto (fun n ↦ k n y) atTop (𝓝 (j y)))
    {M : ℝ → ℝ≥0∞} (hm : Measurable M) (hi : (∫⁻ y, M y) < ∞)
    {e : ℕ → ℝ → ℝ≥0∞} (he : Tendsto (fun n ↦ ∫⁻ y, e n y) atTop (𝓝 0))
    (hle : ∀ n y, k n y * (f n y).toENNReal ≤ M y + e n y) :
    Nonloss u j := by
  let N n y := k n y * (-f n y).toENNReal
  let P n y := min (k n y * (f n y).toENNReal) (M y)
  have hn n : Measurable (N n) := (hk n).mul (hf n).neg.ereal_toENNReal
  have hp n : Measurable (P n) := ((hk n).mul (hf n).ereal_toENNReal).min hm
  unfold Nonloss
  calc
    _ ≤ ∫⁻ y, liminf (fun n ↦ N n y) atTop := by
      refine lintegral_mono fun y ↦ ?_
      refine le_trans (mul_le_mul' (hj' y).liminf_eq.ge ?_)
        (ENNReal.le_liminf_mul (v := fun n ↦ (-f n y).toENNReal))
      have a : Antitone fun x : EReal ↦ (-x).toENNReal :=
        fun _ _ h ↦ EReal.toENNReal_le_toENNReal (by simpa)
      exact (a (hu y)).trans_eq (a.map_limsup_of_continuousAt _
        (EReal.continuous_toENNReal.comp continuous_neg).continuousAt)
    _ ≤ limsup (fun n ↦ ∫⁻ y, N n y) atTop :=
      (lintegral_liminf_le hn).trans liminf_le_limsup
    _ ≤ limsup (fun n ↦ ∫⁻ y, P n y) atTop := by
      rw [← ENNReal.limsup_add_of_right_tendsto_zero he (fun n ↦ ∫⁻ y, P n y)]
      refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
      rw [Pi.add_apply, ← lintegral_add_left (hp n)]
      refine le_trans (h n) (lintegral_mono fun y ↦ ?_)
      dsimp only [P]
      rcases min_choice (k n y * (f n y).toENNReal) (M y) with eq|eq <;> rw [eq]
      · exact le_self_add
      · exact hle n y
    _ ≤ ∫⁻ y, limsup (fun n ↦ P n y) atTop :=
      limsup_lintegral_le M hp (fun _ ↦ Eventually.of_forall fun _ ↦ min_le_right ..) hi.ne
    _ ≤ _ := lintegral_mono fun y ↦ by
      refine (limsup_le_limsup (Eventually.of_forall fun n ↦ min_le_left _ _)).trans ?_
      refine (ENNReal.limsup_mul_le' (u := fun n ↦ k n y) (v := fun n ↦ (f n y).toENNReal)
        (.inl (by rw [(hj' y).limsup_eq]; exact (hj y).1.ne'))
        (.inl (by rw [(hj' y).limsup_eq]; exact (hj y).2.ne))).trans ?_
      have a : Monotone EReal.toENNReal := fun _ _ ↦ EReal.toENNReal_le_toENNReal
      exact mul_le_mul' (hj' y).limsup_eq.le (le_trans
        (a.map_limsup_of_continuousAt _ EReal.continuous_toENNReal.continuousAt).ge (a (hu y)))

/-- Kernel for a point `r` to the right of the line in question,
with normalization so as to tend to 1 on that line as `r` tends
to infinity. -/
def K (r y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + (y/r)^2)⁻¹)

lemma measurable_K (r : ℝ) : Measurable (K r) := by unfold K; fun_prop

lemma K_mem (r y : ℝ) : K r y ∈ Ioo 0 ∞ :=
  ⟨by unfold K; positivity, ENNReal.ofReal_lt_top⟩

lemma K_le_one (r y : ℝ) : K r y ≤ 1 := by
  unfold K
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_one.le
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

lemma tendsto_K (y : ℝ) : Tendsto (fun r ↦ K r y) atTop (𝓝 1) := by
  have t : Tendsto (fun r ↦ y/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [K] using ENNReal.tendsto_ofReal (((t.pow 2).const_add 1).inv₀ (by norm_num))

private def θ (r y : ℝ) := π - 2 * arctan (y/r)

variable {r : ℝ}

private lemma θ_deriv (r y : ℝ) :
    HasDerivAt (θ r) (-(2/r * (1 + (y/r)^2)⁻¹)) y := by
  refine ((((hasDerivAt_arctan _).comp y ((hasDerivAt_id' y).div_const r)).const_mul _)
    |>.const_sub _).congr_deriv ?_
  ring

private lemma θ_range (hr : 0 < r) : θ r '' univ = Ioo 0 (2*π) := by
  rw [image_univ]
  ext t
  constructor
  · rintro ⟨y,rfl⟩
    unfold θ
    constructor
    · linarith [arctan_lt_pi_div_two (y/r)]
    · linarith [neg_pi_div_two_lt_arctan (y/r)]
  · rintro ⟨h, h'⟩
    refine ⟨tan ((π-t)/2) * r, ?_⟩
    rw [θ, mul_div_cancel_right₀ _ hr.ne', arctan_tan (by linarith) (by linarith)]
    ring

private lemma lintegral_mul_K (hr : 0 < r) (s : ℝ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, K r y * g (circleMap 0 s (θ r y))) =
      ENNReal.ofReal (π*r) * ∫⁻ w, g w ∂circ 0 s := by
  have ha : StrictAnti (θ r) := by
    intro a b h
    unfold θ
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (arctan_strictMono ((div_lt_div_iff_of_pos_right hr).mpr h)) (by norm_num)) _
  rw [circ, lintegral_smul_measure, lintegral_map hg (continuous_circleMap ..).measurable,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← θ_range hr,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun y _ ↦ (θ_deriv r y).hasDerivWithinAt) ha.injective.injOn, setLIntegral_univ]
  rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    abs_neg, abs_of_pos (by positivity), K]
  congr 2
  field_simp

lemma lintegral_K (hr : 0 < r) : (∫⁻ y, K r y) = ENNReal.ofReal (π*r) := by
  simpa using lintegral_mul_K hr 0 (g := fun _ ↦ 1) measurable_const

private def map (x r : ℝ) (z : ℂ) : ℂ :=
  x + r * ((1 + z) / (1 - z))

private lemma map_re (x : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    x ≤ (map x r z).re := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  suffices 0 ≤ ((1 + z)/(1 - z)).re by
    simpa [map] using mul_nonneg hr.le this
  rw [Complex.div_re, ← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have h : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [Complex.normSq_apply] at h
  simp; nlinarith

private lemma map_an (x r : ℝ) {z : ℂ} (hz : 1 - z ≠ 0) :
    AnalyticAt ℂ (map x r) z :=
  analyticAt_const.add (analyticAt_const.mul
    ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hz))

open Complex (I) in
private lemma map_circle (x : ℝ) (hr : 0 < r) (y : ℝ) :
    let z := circleMap 0 1 (θ r y)
    1 - z ≠ 0 ∧ map x r z = ⟨x, y⟩ := by
  intro z
  let a := arctan (y/r)
  let e := Complex.exp (a*I)
  have h : z * e = -Complex.exp (-(a : ℂ)*I) := by
    dsimp only [z, e]
    rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_add,
      show (θ r y : ℂ)*I + a*I = π*I + (-(a : ℂ))*I by
        unfold θ a; push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  let c := √(1 + (y/r)^2)
  have h₀ : (1 - z) * e = 2 * (c : ℂ)⁻¹ := by
    rw [sub_mul, h, one_mul]
    simp only [e, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_cos, cos_arctan, one_div, Complex.ofReal_inv]
    dsimp only [c]; ring
  have h₁ : (1 + z) * e = 2 * (y/r) * (c : ℂ)⁻¹ * I := by
    rw [add_mul, h, one_mul]
    simp only [e, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_sin, sin_arctan, Complex.ofReal_div, Complex.ofReal_div]
    dsimp only [c]; ring
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold c; positivity)
  constructor
  · refine left_ne_zero_of_mul (b := e) ?_
    rw [h₀]; exact mul_ne_zero (by norm_num) (inv_ne_zero hc)
  · rw [map, ← mul_div_mul_right _ _ (show e ≠ 0 from Complex.exp_ne_zero _),
      h₀, h₁, show (⟨x,y⟩ : ℂ) = x + y*I by apply Complex.ext <;> simp]
    field_simp

private lemma of_circ {s : ℝ} {v : ℂ → EReal} (hv : Measurable v)
    (h : LeMean 0 v (circ 0 s)) (hr : 0 < r) :
    Nonloss (fun y ↦ v (circleMap 0 s (θ r y))) (K r) := by
  unfold Nonloss
  rw [lintegral_mul_K hr s (g := fun z ↦ (-v z).toENNReal) hv.neg.ereal_toENNReal,
    lintegral_mul_K hr s hv.ereal_toENNReal]
  apply mul_le_mul_right
  have h' := h.le
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h.integrable, sub_nonneg] at h'
  refine le_trans (le_trans ?_ ((ENNReal.toReal_le_toReal
    h.integrable.neg.lintegral_lt_top.ne h.integrable.lintegral_lt_top.ne).mp h')) ?_
  · refine lintegral_mono_ae (h.ae.mono fun w hw ↦ ?_)
    rw [EReal.toENNReal_of_ne_top (show -v w ≠ ⊤ by simpa using hw.2)]
    simp
  · exact lintegral_mono_ae (h.ae.mono fun _ hw ↦ (EReal.toENNReal_of_ne_top hw.1).ge)

/-- Poisson inequality from a base point of value zero; the function
is a subharmonic function composed with an analytic map, and is
assumed bounded above on the closed half-plane.

Apply submean with the Cayley map for circles inside the unit disk,
changing variable from the angle to the coordinate `y` on the
vertical line (via the Cayley map on the *unit* circle). Pass to
the limit in the resulting kernel integrals by reverse Fatou. -/
lemma inequality (hr : 0 < r) {x : ℝ}
    {u : ℂ → EReal} (hu : Subharmonic u)
    {φ : ℂ → ℂ} (hm : Measurable φ) (ha : AnalyticOnNhd ℂ φ {z | x ≤ z.re})
    (hc : u (φ (x+r)) = 0)
    {C : ℝ≥0∞} (hC : C < ∞) (hb : ∀ z : ℂ, x ≤ z.re → (u (φ z)).toENNReal ≤ C) :
    Nonloss (fun y ↦ u (φ ⟨x,y⟩)) (K r) := by
  let g := φ ∘ map x r
  let v := u ∘ g
  have hv : Measurable v := hu.measurable.comp (hm.comp (by unfold map; fun_prop))
  have hg : AnalyticOnNhd ℂ g (ball 0 1) := by
    intro z hz
    refine (ha _ (map_re x hr hz)).comp (map_an x r (sub_ne_zero.mpr ?_))
    rintro rfl
    simp at hz
  have he : v 0 = 0 := by simpa [v, g, map]
  have he' : u (g 0) ≠ ⊥ := by change v 0 ≠ _; simp [he]
  have hsh := (hu.proper ⟨_,he'⟩).sh_comp isOpen_ball hg (fun _ _ ↦ trivial)
  obtain ⟨s, _, hs, hs'⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  refine nonloss_limit (f := fun n y ↦ v (circleMap 0 (s n) (θ r y))) ?_
    (fun _ ↦ measurable_K r) ?_ ?_ (K_mem r) (fun _ ↦ tendsto_const_nhds)
    ((measurable_K r).mul_const C) ?_ (e := fun _ _ ↦ 0) (by simp) ?_
  · exact fun n ↦ hv.comp ((continuous_circleMap ..).measurable.comp
      (continuous_iff_continuousAt.mpr fun y ↦ (θ_deriv r y).continuousAt).measurable)
  · intro n
    apply of_circ hv _ hr
    have h : LeMean (v 0).toReal v (circ 0 (s n)) :=
      hsh.leMean_circ he' (hs n).1 (closedBall_subset_ball (hs n).2)
    simpa only [he, EReal.toReal_zero] using h
  · intro y
    have ht : Tendsto (fun n ↦ circleMap 0 (s n) (θ r y)) atTop
        (𝓝 (circleMap 0 1 (θ r y))) :=
      ((show Continuous (fun s ↦ circleMap 0 s (θ r y)) by
        simp only [circleMap_zero]; fun_prop).tendsto _).comp hs'
    have ht' := (map_an x r (map_circle x hr y).1).continuousAt.tendsto.comp ht
    rw [(map_circle x hr y).2] at ht'
    exact (limsup_le_iff).mpr fun b h ↦
      ((ha _ (show x ≤ x by rfl)).continuousAt.tendsto.comp ht').eventually (hu.usc _ b h)
  · rw [lintegral_mul_const _ (measurable_K r), lintegral_K hr]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC
  · intro n y
    rw [add_zero]
    apply mul_le_mul_right
    refine hb _ (map_re x hr ?_)
    simpa [norm_circleMap_zero, abs_of_pos (hs n).1] using (hs n).2

end BSD.P3.Jensen.Poisson

end
end OAI.NumberTheory.BirchSwinnertonDyer
