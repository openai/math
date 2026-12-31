module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound.Kernel

/-!
# Estimates on the torus for the core

* Marginals to Parseval, Bernstein and level estimates.
* The direct endpoint estimate from our sampled estimate.
* The corresponding box RMS estimate from a bumper argument with
  the sampled estimate.
* Positive spectral pair convolutions, and the level of a mixture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

open Micro Ultra RM
open scoped Real FastInstances FastInstances.Normed

open MeasureTheory

/-! ## Parseval -/

section
variable {I : Type} {n : ℕ}

/-- A finite expansion indexed freely. -/
def Expansion {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset I) (p : I → Λ n) (g : I → E) (f : V n → E) :=
  ∀ X, f X = ∑ i ∈ s, osc (p i) X • g i

namespace Expansion

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Finset I} {p : I → Λ n} {g : I → E} {f : V n → E}

theorem continuous (hf : Expansion s p g f) : Continuous f :=
  (funext hf).symm ▸ continuous_series s p g

theorem per (hf : Expansion s p g f) : TPer f :=
  (funext hf).symm ▸ per_series s p g

theorem group (hf : Expansion s p g f) {t : Finset (Λ n)} (ht : ∀ i ∈ s, p i ∈ t) :
    Expansion t id (fun j => ∑ i ∈ strand s p j, g i) f := by
  intro X
  rw [hf, ← sum_strand ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(mem_strand.mp hi).2, id_eq]

theorem grouped (hf : Expansion s p g f) :
    Expansion (image s p) id (fun j => ∑ i ∈ strand s p j, g i) f :=
  hf.group (fun _ => to_image p)

theorem slice {p : I → Λ 4} {f : V 4 → E} (hf : Expansion s p g f) (t : ℝ) :
    Expansion s (fun i => space (p i)) (fun i => cis (freq (p i) 0 * t) • g i)
      (fun x => f (vecT t x)) := by
  intro x
  beta_reduce
  rw [hf]
  exact Finset.sum_congr rfl fun i _ => by rw [osc_vecT, mul_comm, mul_smul]

end

theorem parseval {s : Finset (Λ n)} {g : Λ n → ℂ} {f : V n → ℂ}
    (hf : Expansion s id g f) :
    lpNorm f 2 tvol = rss s (fun j => ‖g j‖) := by
  have h (j) : analyze f j = if j ∈ s then g j else 0 := by
    rw [funext hf]
    exact analyze_series ..
  rw [← rss_analyze_eq (memLp_tvol hf.continuous _) (s := s)
    (fun j hj => by rw [h, ite_eq_right hj])]
  unfold rss
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by beta_reduce; rw [h, ite_eq_left hj])

end Expansion

theorem norm_strand {J E : Type} [NormedAddCommGroup E]
    (s : Finset I) (p : I → J) (g : I → E) (j : J) :
    ‖∑ i ∈ strand s p j, g i‖ ≤ loads s p (fun i => ‖g i‖) j := by
  simpa [loads, total] using norm_sum_le (strand s p j) g

namespace Expansion

variable {D : Type} [Fintype D] {s : Finset I} {p : I → Λ n}
    {g : I → D → ℂ} {f : V n → D → ℂ}

theorem coord (hf : Expansion s p g f) (d : D) :
    Expansion s p (fun i => g i d) (fun X => f X d) := by
  intro X
  simp [hf X, Finset.sum_apply]

theorem lp_le_sum (hf : Continuous f) :
    lpNorm f 2 tvol ≤ ∑ d, lpNorm (fun X => f X d) 2 tvol := by
  have hm (d) : MemLp (fun X => f X d) 2 tvol :=
    memLp_tvol ((continuous_apply d).comp hf) _
  calc
    _ ≤ lpNorm (fun X => ∑ d, ‖f X d‖) 2 tvol := by
      apply Front.Tcook.lp_mono
      · exact memLp_finsetSum _ (f := fun d X => ‖f X d‖) fun d _ => (hm d).norm
      exact fun X => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun d =>
        (Finset.single_le_sum (f := fun d => ‖f X d‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ d)).trans (le_abs_self _)
    _ ≤ ∑ d, lpNorm (fun X => ‖f X d‖) 2 tvol := by
      rw [← Finset.sum_fn]
      exact lpNorm_sum_le (fun d _ => (hm d).norm) (by norm_num)
    _ = _ := Finset.sum_congr rfl fun d _ => lpNorm_norm (hm d).aestronglyMeasurable _

theorem parseval_le {s : Finset (Λ n)} {g : Λ n → D → ℂ} (hf : Expansion s id g f) :
    lpNorm f 2 tvol ≤ Fintype.card D * rss s (fun j => ‖g j‖) := by
  refine (lp_le_sum hf.continuous).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (f := fun d => lpNorm (fun X => f X d) 2 tvol)
    (g := fun _ => rss s (fun j => ‖g j‖)) fun d _ =>
      ((hf.coord d).parseval).le.trans
        (rss_mono (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (g j) d))

theorem bernstein (hf : Expansion s p g f) (X : V n) :
    ‖f X‖ ≤ √(image s p).card * lpNorm f 2 tvol := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).mpr fun d => ?_
  let w j := (∑ i ∈ strand s p j, g i) d
  have h : Expansion (image s p) id w (fun X => f X d) := hf.grouped.coord d
  calc
    _ ≤ ∑ j ∈ image s p, 1 * ‖w j‖ := by
      rw [show f X d = _ from h X]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, norm_osc]
    _ ≤ rss _ _ * rss _ _ := sum_mul_le_rss _ _ _
    _ ≤ _ := by
      rw [← h.parseval, show rss (image s p) (fun _ => 1) = √(image s p).card by simp [rss]]
      exact mul_le_mul_of_nonneg_left
        (Front.Tcook.lp_mono (memLp_tvol hf.continuous _) (fun _ => norm_le_pi_norm _ _))
        (Real.sqrt_nonneg _)

end Expansion

end

section
variable [Request] [Design] [Scene]
  {I : Type} {n : ℕ} {s : Hy (Finset I)} {p : Hy (I → Λ n)} {A : Hy ℝ}

omit [Request] [Design] [Scene] in
theorem lp_poly {D : Type} [Fintype D] {s : Hy (Finset (Λ n))}
    {g : Hy (Λ n → D → ℂ)} {f : Hy (V n → D → ℂ)}
    (hf : Ev (Expansion s id g f)) :
    lpNorm f 2 tvol ≲ rss s (fun j => ‖g j‖) := by
  have h : Ev (0 ≤ lpNorm f 2 tvol ∧
      lpNorm f 2 tvol ≤ Fintype.card D * rss s (fun j => ‖g j‖)) :=
    hf.mono fun hf => ⟨lpNorm_nonneg, hf.parseval_le⟩
  ugrow [h]

theorem Marg.grouped {J E : Type} [NormedAddCommGroup E] {p : Hy (I → J)}
    {g : Hy (I → E)} (hm : Marg s p (fun i => ‖g i‖) A) :
    Energy (image s p) (fun j => ‖∑ i ∈ strand s p j, g i‖) A := by
  refine hm.energy_image.dom fun j _ => ?_
  have h : Ev (‖∑ i ∈ strand s p j, g i‖ ≤ loads s p (fun i => ‖g i‖) j) :=
    .of_forall (norm_strand ..)
  ugrow [h]

theorem Marg.lp_complex {g : Hy (I → ℂ)} {f : Hy (V n → ℂ)}
    (hm : Marg s p (fun i => ‖g i‖) A) (hf : Ev (Expansion s p g f)) :
    lpNorm f 2 tvol ≲[faint] A := by
  have h := hf.mono (fun h => h.grouped.parseval)
  ugrow [h, hm.grouped.bound]

theorem Marg.lp_poly {D : Type} [Fintype D] {g : Hy (I → D → ℂ)} {f : Hy (V n → D → ℂ)}
    (hm : Marg s p (fun i => ‖g i‖) A) (hf : Ev (Expansion s p g f)) :
    lpNorm f 2 tvol ≲[faint] A := by
  ugrow [Sound.lp_poly (hf.mono Expansion.grouped), hm.grouped.bound]

variable {p : Hy (I → Λ 4)}

theorem Marg.cis {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : Hy (I → E)}
    (hm : Marg s (fun i => space (p i)) (fun i => ‖g i‖) A) (t : Hy ℝ) :
    Marg s (fun i => space (p i)) (fun i => ‖cis (freq (p i) 0 * t) • g i‖) A := by
  simpa only [norm_smul, norm_cis, one_mul] using hm

theorem Marg.slice_complex {g : Hy (I → ℂ)} {f : Hy (V 4 → ℂ)}
    (hm : Marg s (fun i => space (p i)) (fun i => ‖g i‖) A)
    (hf : Ev (Expansion s p g f)) (t : Hy ℝ) :
    lpNorm (fun x => f (vecT t x)) 2 tvol ≲[faint] A :=
  (hm.cis t).lp_complex (hf.mono fun h => h.slice t)

theorem Marg.slice {g : Hy (I → Display)} {f : Hy PaneView}
    (hm : Marg s (fun i => space (p i)) (fun i => ‖g i‖) A)
    (hf : Ev (Expansion s p g f)) (t : Hy ℝ) :
    lpNorm (fun x => f (vecT t x)) 2 tvol ≲[faint] A :=
  (hm.cis t).lp_poly (hf.mono fun h => h.slice t)

end

/-! ## Slice scores -/

def score {E : Type} [NormedAddCommGroup E] (f : V 4 → E) (t : ℝ) :=
  lpNorm (fun x => f (vecT t x)) 2 tvol

section
variable {E : Type} [NormedAddCommGroup E] {f : V 4 → E}

theorem score_nonneg (f : V 4 → E) (t) : 0 ≤ score f t := lpNorm_nonneg

theorem slice_ct (hf : Continuous f) (t : ℝ) :
    Continuous fun x => f (vecT t x) :=
  (hf.comp vecT_continuous).comp (continuous_const.prodMk continuous_id)

theorem score_ct (hf : Continuous f) : Continuous (score f) := by
  have h : Continuous (Function.uncurry fun t x => ‖f (vecT t x)‖ ^ 2) :=
    (hf.comp vecT_continuous).norm.pow 2
  have h' : Continuous (fun t => ∫ x, ‖f (vecT t x)‖ ^ 2 ∂tvol) :=
    continuous_parametric_integral_of_continuous h isCompact_Icc
  exact h'.sqrt.congr (fun t => (Front.Tcook.lp_two
    (slice_ct hf t).aestronglyMeasurable).symm)

theorem score_lp (hf : Continuous f) :
    lpNorm (score f) 2 clockVol = lpNorm f 2 tvol := by
  rw [Front.Tcook.lp_two (score_ct hf).aestronglyMeasurable]
  simp only [Real.norm_eq_abs, sq_abs, score]
  rw [← lp_slice_sq (memLp_tvol hf _) (fun t => (slice_ct hf t).aestronglyMeasurable),
    Real.sqrt_sq lpNorm_nonneg]

theorem score_shift (hf : TPer f) (t : ℝ) :
    score f (t + 1) = score f t := by
  have h (x) : vecT (t + 1) x = vecT t x + grid (vecT 1 0) := by
    funext i
    fin_cases i <;> simp [grid, vecT, arr4]
  simp_rw [score, h, hf.add_grid]

end

private theorem twoTimes_lp {g : ℝ → ℝ} (hg : Continuous g)
    (he : ∀ t, g (t + 1) = g t) :
    lpNorm g 2 twoTimes = √2 * lpNorm g 2 clockVol := by
  unfold twoTimes clockVol
  rw [Front.Tcook.lp_two hg.aestronglyMeasurable, Front.Tcook.lp_two hg.aestronglyMeasurable,
    ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le zero_le_one]
  have m : ∀ a b, IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a b :=
    (hg.norm.pow 2).intervalIntegrable
  have d := intervalIntegral.integral_comp_add_right (a := -1) (b := 0)
    (fun t => ‖g t‖ ^ 2) 1
  simp only [he, neg_add_cancel, zero_add] at d
  rw [← intervalIntegral.integral_add_adjacent_intervals (m _ 0) (m _ _), d, two_mul]

private theorem twoTimes_mem {g : ℝ → ℝ} (hg : Continuous g) : MemLp g 2 twoTimes := by
  unfold twoTimes
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable c ((ae_restrict_mem measurableSet_Icc).mono hc)

private theorem region_compare {X : Type} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} (hs : MeasurableSet s) (hle : s ⊆ t)
    {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : X → E} {g : X → F} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : AEStronglyMeasurable f (μ.restrict s))
    (hg : AEStronglyMeasurable g (μ.restrict t))
    (hf' : IntegrableOn (fun x => ‖f x‖ ^ 2) s μ)
    (hg' : IntegrableOn (fun x => ‖g x‖ ^ 2) t μ)
    (h : ∀ x ∈ s, a * ‖f x‖ ≤ b * ‖g x‖) :
    a * lpNorm f 2 (μ.restrict s) ≤ b * lpNorm g 2 (μ.restrict t) := by
  suffices h' : (a * lpNorm f 2 (μ.restrict s)) ^ 2 ≤ (b * lpNorm g 2 (μ.restrict t)) ^ 2 from
    le_of_sq_le_sq h' (mul_nonneg hb lpNorm_nonneg)
  rw [mul_pow, mul_pow, Front.Tcook.lp_two_sq hf, Front.Tcook.lp_two_sq hg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (s := s) hg' (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (fun _ hx => hle hx))) (sq_nonneg b))
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on (hf'.const_mul _) ((hg'.mono_set hle).const_mul _) hs ?_
  intro x hx
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg _)) (h x hx) _

open Metric

theorem ball_le {E : Type} [NormedAddCommGroup E] {f g : V 3 → E}
    (hf : Continuous f) (hg : Continuous g) (hp : TPer g) {x : V 3} {a r : ℝ}
    (ha : 0 ≤ a) (hr : r ≤ 1 / 2)
    (h : ∀ y ∈ closedBall x r, a * ‖f y‖ ≤ ‖g y‖) :
    a * lpNorm f 2 (volume.restrict (closedBall x r)) ≤ lpNorm g 2 tvol := by
  have e : lpNorm g 2 (volume.restrict (closedBall x (1 / 2))) = lpNorm g 2 tvol := by
    rw [Front.Tcook.lp_two hg.aestronglyMeasurable,
      Front.Tcook.lp_two hg.aestronglyMeasurable]
    exact congrArg _ ((hp.map (fun z => ‖z‖ ^ 2)).integral_closedBall x)
  rw [← one_mul (lpNorm g 2 tvol), ← e]
  apply region_compare measurableSet_closedBall (closedBall_subset_closedBall hr) ha
    zero_le_one hf.aestronglyMeasurable hg.aestronglyMeasurable
  · exact (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall ..)
  · exact (hg.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall ..)
  · simpa using h

theorem box_le {f : PaneView} (hf : Continuous f) (hp : TPer f)
    {k : ℝ} (hk : 20 ≤ k) (t : ℝ) (x : V 3) :
    boxRms k f t x ≤ k * √k * score f t := by
  have hk' : 0 < k := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [score, one_mul] using ball_le (slice_ct hf t) (slice_ct hf t) (TPer_slice hp t)
    (x := x) (r := 10 / k) zero_le_one ((div_le_iff₀ hk').mpr (by linarith))
    (by simp)

private theorem lp_cross {f g : V 4 → ℂ} (hf : Continuous f) (hg : Continuous g)
    {b : ℝ → ℝ} (hb : MemLp b 2 twoTimes) (hd : ∀ t x, ‖f (vecT t x)‖ ≤ b t) :
    ∃ t₀, lpNorm (fun X => f X * g X) 2 tvol ≤ score g t₀ * lpNorm b 2 twoTimes := by
  obtain ⟨t₀, -, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (score_ct hg).continuousOn
  have hc : Continuous (fun X => f X * g X) := hf.mul hg
  use t₀
  rw [← score_lp hc, ← one_mul (lpNorm _ 2 clockVol)]
  refine region_compare measurableSet_Icc (Set.Icc_subset_Icc (by norm_num) le_rfl)
    zero_le_one (score_nonneg _ _) (score_ct hc).aestronglyMeasurable hb.aestronglyMeasurable ?_ ?_ ?_
  · exact ((score_ct hc).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  · exact hb.integrable_norm_pow (by norm_num)
  intro t ht
  rw [one_mul, Real.norm_of_nonneg (score_nonneg _ _), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm ht) (norm_nonneg _))
  unfold score
  apply Front.Tcook.lp_mono_mul (norm_nonneg _) (memLp_tvol (slice_ct hg t) _)
  intro x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hd t x).trans (le_abs_self _)) (norm_nonneg _)

section
variable [Request] [Design] [Scene]

/-- Endpoint × slice. -/
theorem peak_product {A B : Hy ℝ} {f g : Hy (V 4 → ℂ)}
    (hf : Ev (Continuous f)) (hg : Ev (Continuous g))
    (he : Peak (fun t x => ‖f (vecT t x)‖) A)
    (hs : ∀ t : Hy ℝ, score g t ≲[faint] B) :
    lpNorm (fun X => f X * g X) 2 tvol ≲[faint] A * B := by
  obtain ⟨b, hb, hc⟩ := he
  have h : Ev (∃ t, 0 ≤ lpNorm (fun X => f X * g X) 2 tvol ∧
      lpNorm (fun X => f X * g X) 2 tvol ≤ score g t * lpNorm b 2 twoTimes) := by
    filter_upwards [hf, hg, hb] with _ hf hg hb
    obtain ⟨t, h⟩ := lp_cross hf hg hb.1 hb.2
    exact ⟨t, lpNorm_nonneg, h⟩
  obtain ⟨t, ht⟩ := ev_exists.mp h
  ugrow [ht, hs t, hc]

theorem peak_via_score {A : Hy ℝ} {u : Hy (ℝ → V 3 → ℝ)} {f : Hy PaneView}
    (hf : Ev (Continuous f)) (hp : Ev (TPer f)) (K : Hy ℝ)
    (h : Ev (∀ t x, u t x ≤ K * score f t)) (ha : K * lpNorm f 2 tvol ≲[faint] A) :
    Peak u A := by
  refine ⟨K • score f, ?_, ?_⟩
  · exact (hf.and h).mono fun a =>
      ⟨(twoTimes_mem (score_ct a.1)).const_smul K, a.2⟩
  · have e : Ev (lpNorm (K • score f) 2 twoTimes = |K| * (√2 * lpNorm f 2 tvol)) := by
      filter_upwards [hf, hp] with _ hf hp
      rw [lpNorm_const_smul, twoTimes_lp (score_ct hf) (score_shift hp), score_lp hf]
      rfl
    ugrow [e, ha]

end

/-! ## Level estimates from color -/

def factor (p : ℝ) := √(image (modes p) space).card

theorem color_point {H : Head} {p : ℝ} {f : PaneView} (hc : Color H p f) (t : ℝ) (x : V 3) :
    ‖f (vecT t x)‖ ≤ factor p * score f t := by
  obtain ⟨a, hf, -⟩ := hc
  have he : Expansion (modes p) id a f := hf
  exact (he.slice t).bernstein x

section
variable [Request] [Design] [Scene] {C : Hy Cell} {p A : Hy ℝ} {H : Hy Head} {f : Hy PaneView}

theorem factor_cost (hb : BasicScale C) (hp : High C p) :
    factor p ≲[faint] p * √p := by
  have h (x : Hy (Λ 3)) (hx : Ev (x ∈ image (modes p) space)) : ‖freq x‖ ≲ p := by
    have h' : Ev (‖freq x‖ ≤ 256 * p) := by
      filter_upwards [hx] with _ hx
      obtain ⟨j, hj, e⟩ := mem_image.mp hx
      rw [← e, ← freq_space]
      exact (space_norm_le _).trans ((norm_le_rad _).trans (modes_rad_bound hj))
    ugrow [h']
  have hc : Cube (image (modes p) space) p :=
    ⟨high_span hb hp, fun x y hx hy => by vgrow [h x hx, h y hy]⟩
  have : ↑(image (modes p) space).card ≲[faint] p ^ 3 := by simpa using hc.count.sum
  unfold factor
  ugrow [this, hp.fast]

theorem level_point (hb : BasicScale C) (hp : High C p) (hc : Ev (Color H p f))
    (hs : ∀ t : Hy ℝ, score f t ≲[faint] A * √p)
    (X : Hy (V 4)) : ‖f X‖ ≲[faint] A * p ^ 2 := by
  have h : Ev (‖f X‖ ≤ factor p * score f (X 0)) :=
    hc.mono fun hc => by simpa only [vecT_space] using color_point hc (X 0) (space X)
  ugrow [h, factor_cost hb hp, hs (X 0)]

theorem big_high (hb : BasicScale C) (hp : High C p) : Ev (20 ≤ p) := by
  ugrow [hp.fast, hb.fast]

/-- For a correction, slice and spacetime L² suffice. -/
theorem level_correction (hb : BasicScale C) (hp : High C p) (hc : Ev (Color H p f))
    (hs : ∀ t : Hy ℝ, score f t ≲[faint] A * √p)
    (hl : lpNorm f 2 tvol ≲[faint] A * √(C.P / p)) :
    Level C H p f true A := by
  have hf := hc.mono Color.continuous
  have he := hc.mono Color.per
  refine ⟨hc, hf, he, level_point hb hp hc hs, hs, fun _ => hl, ?_, ?_⟩
  · change Peak _ (A * p * √C.P)
    apply peak_via_score hf he (factor p) (hc.mono color_point)
    ugrow [factor_cost hb hp, hp.fast, hb.fast, hl]
  · intro k hk h
    apply peak_via_score hf he (k * √k)
    · filter_upwards [hf, he, big_high hb hk] with _ hf he hk
      exact box_le hf he hk
    · ugrow [hk.fast, hp.fast, hb.fast, hl, h]

end

/-! ## From sampling to peak estimates

Shoot near the supremum in each bin; use these values to construct
a majorant on the time interval.
-/

namespace Bin

def region (N i : ℕ) : Set ℝ :=
  Set.Icc (binCenter N i - (N : ℝ)⁻¹) (binCenter N i + (N : ℝ)⁻¹)

theorem center (N i : ℕ) : binCenter N i ∈ region N i :=
  ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩

variable {N i : ℕ} {t : ℝ}

theorem inside (hi : i < N) : region N i ⊆ Set.Icc (-1) 1 := by
  have h : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  have : 0 < (N : ℝ) := by linarith
  unfold region binCenter
  apply Set.Icc_subset_Icc <;> field_simp <;> linarith

theorem center_distance (ht : t ∈ region N i) : |t - binCenter N i| ≤ (N : ℝ)⁻¹ := by
  rw [abs_le]
  obtain ⟨h, h'⟩ := ht
  constructor <;> linarith

theorem cover (hn : 0 < (N : ℝ)) (ht : t ∈ Set.Icc (-1) 1) :
    ∃ i < N, t ∈ region N i := by
  obtain ⟨hl, ht⟩ := ht
  rcases ht.eq_or_lt with rfl|ht
  · obtain _|n := N
    · simp at hn
    refine ⟨n, Nat.lt_succ_self _, ?_⟩
    unfold region binCenter
    constructor <;> push_cast <;> field_simp <;> linarith
  · have h0 : 0 ≤ t + 1 := by linarith
    refine ⟨⌊(t + 1) * N / 2⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity)]
      nlinarith
    · have h := Nat.floor_le (show 0 ≤ (t + 1) * N / 2 by positivity)
      have h' := Nat.lt_floor_add_one ((t + 1) * N / 2)
      unfold region binCenter
      constructor <;> field_simp <;> linarith

theorem pick (f : ℝ → V 3 → ℝ) {M : ℝ} (hb : ∀ t x, f t x ≤ M) (N i : ℕ) :
    ∃ t x, t ∈ region N i ∧ ∀ u ∈ region N i, ∀ y, f u y ≤ 2 * |f t x| := by
  let s := {z | ∃ t x, t ∈ region N i ∧ f t x = z}
  have sn : s.Nonempty := ⟨_, _, 0, center N i, rfl⟩
  have sb : BddAbove s := ⟨M, by rintro z ⟨t, x, _, rfl⟩; exact hb t x⟩
  suffices h : ∃ z ∈ s, sSup s ≤ 2 * |z| by
    obtain ⟨_, ⟨t, x, ht, rfl⟩, h⟩ := h
    exact ⟨t, x, ht, fun u hu y => (le_csSup sb ⟨u, y, hu, rfl⟩).trans h⟩
  rcases le_or_gt (sSup s) 0 with h | h
  · exact ⟨_, sn.some_mem, h.trans (by positivity)⟩
  · obtain ⟨z, hz, hz'⟩ := exists_lt_of_lt_csSup sn (half_lt_self h)
    exact ⟨z, hz, by linarith [le_abs_self z]⟩

def tight (S : Shots) : Prop :=
  ∀ i ∈ S.ids, |S.t i| ≤ 1 ∧ |S.t i - binCenter S.N i| ≤ (S.N : ℝ)⁻¹

theorem construct {f : ℝ → V 3 → ℝ} (hb : ∃ M, ∀ t x, f t x ≤ M)
    (hn : 0 < (N : ℝ)) :
    ∃ (S : Shots) (g : ℝ → ℝ), S.N = N ∧ tight S ∧
      (MemLp g 2 twoTimes ∧ ∀ t x, f t x ≤ g t) ∧
      lpNorm g 2 twoTimes ^ 2 = (8 / N) * rss S.ids (fun i => f (S.t i) (S.x i)) ^ 2 := by
  obtain ⟨M, hb⟩ := hb
  choose t x ht hp using pick f hb N
  let a i := f (t i) (x i)
  let B i := (region N i).indicator (fun _ => (2 * a i)^2)
  have hB (i) : Integrable (B i) twoTimes := by
    unfold twoTimes
    exact (integrable_const _).indicator measurableSet_Icc
  have hpos i u : 0 ≤ B i u := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  let L u := ∑ i ∈ Finset.range N, B i u
  have hL : Integrable L twoTimes := integrable_finsetSum _ fun i _ => hB i
  let g := (Set.Icc (-1:ℝ) 1).piecewise (fun u => √(L u)) (fun _ => M)
  have ga : (fun u => √(L u)) =ᵐ[twoTimes] g :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hu => by
      simp only [g, Set.piecewise_eq_of_mem _ _ _ hu]
  have gm : AEStronglyMeasurable g twoTimes :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hL.1).congr ga
  have gs : (fun u => ‖g u‖ ^ 2) =ᵐ[twoTimes] L := by
    filter_upwards [ga] with u hu
    rw [← hu, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
    exact Finset.sum_nonneg fun _ _ => hpos _ _
  refine ⟨⟨N, t, x⟩, g, rfl, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    exact ⟨abs_le.mpr (inside (Finset.mem_range.mp hi) (ht i)), center_distance (ht i)⟩
  · apply (integrable_norm_rpow_iff gm (by norm_num) (by norm_num)).mp
    simpa using hL.congr gs.symm
  · intro u y
    unfold g
    by_cases hu : u ∈ Set.Icc (-1:ℝ) 1
    · rw [Set.piecewise_eq_of_mem _ _ _ hu]
      obtain ⟨i, hi, h⟩ := cover hn hu
      refine (hp i u h y).trans (Real.le_sqrt_of_sq_le ?_)
      calc
        _ = B i u := by simp only [B, a, Set.indicator_of_mem h, mul_pow, sq_abs]
        _ ≤ L u := Finset.single_le_sum (f := fun i => B i u)
          (fun i _ => hpos i u) (Finset.mem_range.mpr hi)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hu]
      exact hb u y
  · rw [Front.Tcook.lp_two_sq gm, integral_congr_ae gs, rss_sq, Finset.mul_sum]
    unfold L
    rw [integral_finsetSum _ (fun i _ => hB i)]
    refine Finset.sum_congr rfl fun i hi => ?_
    change _ = 8 / N * a i ^ 2
    unfold B twoTimes
    rw [integral_indicator (show MeasurableSet (region N i) from measurableSet_Icc),
      Measure.restrict_restrict_of_subset (inside (Finset.mem_range.mp hi)),
      setIntegral_const, smul_eq_mul]
    have hv : volume.real (region N i) = 2 / N := by
      unfold region
      rw [Real.volume_real_Icc, max_eq_left]
      · ring
      · linarith [inv_pos.mpr hn]
    rw [hv]
    ring

end Bin

section
variable [Request] [Design] [Scene] {C : Hy Cell}

/-- Sampled criterion for Peak. -/
theorem peak_shot {f : Hy (ℝ → V 3 → ℝ)} {A : Hy ℝ} (hc : BasicScale C)
    (hb : Ev (∃ M, ∀ t x, f t x ≤ M))
    (h : ∀ S : Hy Shots, Uniform C S →
      Energy S.ids (fun i => f (S.t i) (S.x i)) (√S.N * A)) : Peak f A := by
  let N : Hy ℕ := ⌈C.P⌉₊
  have n : Ev (C.P ≤ N ∧ (N : ℝ) < C.P + 1) :=
    hc.high.one_le.mono fun hp =>
      ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (zero_le_one.trans hp)⟩
  have hn : Ev (0 < (N : ℝ)) := by ugrow [n, hc.fast]
  obtain ⟨S, hs⟩ := ev_exists.mp ((hb.and hn).mono fun h => Bin.construct h.1 h.2)
  obtain ⟨g, hg⟩ := ev_exists.mp hs
  have e : Ev ((S.N : ℝ) = N) := hg.mono fun h => congrArg _ h.1
  have hS : Uniform C S := by
    refine ⟨?_, ?_, ?_, hg.mono fun h => h.2.1⟩ <;> ugrow [n, e, hc.fast]
  refine ⟨g, hg.mono (fun h => h.2.2.1), ?_⟩
  have eqn := hg.mono (fun h => h.2.2.2)
  ugrow [eqn, (h S hS).bound, e, hn]

omit [Request] [Design] [Scene] in
private theorem peak_input {E : Type} [NormedAddCommGroup E]
    {f : V 4 → E} (hf : Continuous f) (hp : TPer f) :
    ∃ M, ∀ t x, ‖f (vecT t x)‖ ≤ M :=
  (hp.exists_bound hf).imp fun _ h _ _ => h _

omit [Request] [Design] [Scene] in
theorem rss_swap {I J : Type} (s : Finset I) (t : Finset J) (f : I → J → ℝ) :
    rss s (fun i => rss t (f i)) = rss t (fun j => rss s (fun i => f i j)) := by
  conv_lhs => rw [rss]
  conv_rhs => rw [rss]
  simp_rw [rss_sq]
  rw [Finset.sum_comm]

theorem Energy.swap {I J : Type} {s : Hy (Finset I)} {t : Hy (Finset J)}
    {g : Hy (J → ℝ)} {A : Hy ℝ}
    (hg : Energy t g A) {f : Hy (I → J → ℝ)}
    (h : ∀ j : Hy J, Ev (j ∈ t) → Energy s (fun i => f i j) (g j)) :
    Energy s (fun i => rss t (f i)) A := by
  have h' : Energy t (fun j => rss s (fun i => f i j)) A :=
    hg.dom fun j hj => (h j hj).bound
  unfold Energy
  have e : Ev (rss s (fun i => rss t (f i)) = rss t (fun j => rss s (fun i => f i j))) :=
    .of_forall (rss_swap ..)
  ugrow [e, h'.bound]

theorem Energy.coords {I D : Type} [Fintype D] {s : Hy (Finset I)}
    {f : Hy (I → D → ℂ)} {A : Hy ℝ}
    (h : ∀ d : Hy D, Energy s (fun i => ‖f i d‖) A) :
    Energy s (fun i => ‖f i‖) A := by
  have e : Energy (Finset.univ (α := D)) (fun _ => A) A :=
    Energy.iff_sq.mpr (((Mass.finite_type _).pay (A ^ 2)
      (fun _ _ => by ugrow []) (by ugrow [])))
  refine (e.swap (f := fun i d => ‖f i d‖) (fun d _ => h d)).dom ?_
  intro i _
  have : Ev (‖f i‖ ≤ rss Finset.univ (fun d => ‖f i d‖)) := by
    apply Ev.of_forall
    intro
    exact (pi_norm_le_iff_of_nonneg (rss_nonneg ..)).mpr fun d =>
      le_rss (fun d => ‖f i d‖) (Finset.mem_univ d)
  ugrow [this]

variable {A : Hy Ledger} {s : Hy (Finset Note)} {k G : Hy ℝ}

theorem Band.endpoint (hs : Band C k A s)
    {f : Hy (V 4 → ℂ)} {g : Hy (Note → ℂ)} (hf : Ev (Expansion s Prod.fst g f))
    (hg : ∀ a : Hy Note, Ev (a ∈ s) → ‖g a‖ ≲[faint] A.b a * G) :
    Peak (fun t x => ‖f (vecT t x)‖) (√(k * A.p) * fee C A s * G) := by
  refine peak_shot hs.base (hf.mono fun h => peak_input h.continuous h.per) fun S hS => ?_
  refine ((hs.sample hS g hg).dom ?_).weaken (by ugrow [hs.width.fast, hs.high.fast])
  intro i _
  have : Ev (f (vecT (S.t i) (S.x i)) = ∑ a ∈ s, osc a.1 (S.X i) * g a) :=
    hf.mono fun h => h _
  vgrow [this]

/-- The sum restricted to a leaf. -/
def poly (s : Finset Note) (g : Note → Display) (X : V 4) : Display :=
  ∑ a ∈ s, osc a.1 X • g a

theorem band_poly (hs : Band C k A s) {S : Hy Shots} (hS : Uniform C S)
    (g : Hy (Note → Display)) (hg : ∀ a : Hy Note, Ev (a ∈ s) → ‖g a‖ ≲[faint] A.b a * G) :
    Energy S.ids (fun i => ‖poly s g (S.X i)‖)
      (√(S.N * (k * A.p)) * fee C A s * G) := by
  refine Energy.coords fun d => ?_
  simp only [poly, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply hs.sample hS (fun a => g a d)
  intro a ha
  have : Ev (‖g a d‖ ≤ ‖g a‖) := .of_forall (norm_le_pi_norm ..)
  ugrow [this, hg a ha]

end

/-! ## Local box RMS via a bumper

A short Dirichlet sum B is large near zero. We can measure energy
in a ball by multiplying by B centered there. The resulting spatial
coefficients are (up to phase) point evaluations of sub-band sums.
-/

namespace Bump

def modes (k : ℝ) : Finset (Λ 3) :=
  Finset.Icc 0 (fun _ => ⌊k / 10000⌋)

def bumper (k : ℝ) (x : V 3) :=
  ∑ j ∈ modes k, osc j x

variable {k : ℝ}

theorem width (hk : 0 < k) {j : Λ 3} (hj : j ∈ modes k) :
    ‖freq j‖ ≤ 2 * π * (k / 10000) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  obtain ⟨hj, hj'⟩ := Finset.mem_Icc.mp hj
  have h0 : 0 ≤ (j i : ℝ) := by exact_mod_cast (show 0 ≤ j i from hj i)
  rw [freq_apply, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Int.le_floor.mp (hj' i)) (by positivity)

theorem card (hk : 0 < k) :
    ((modes k).card : ℝ) = ((⌊k / 10000⌋ : ℤ) + 1 : ℝ)^3 := by
  have : 0 ≤ ⌊k / 10000⌋ + 1 := by positivity
  simp [modes, Pi.card_Icc, Int.card_Icc]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg this

private theorem phase (hk : 0 < k) (x : V 3) (hx : ‖x‖ ≤ 10 / k)
    (j) (hj : j ∈ modes k) : |freq j ⬝ᵥ x| ≤ π / 3 := by
  calc
    _ ≤ ∑ i, |freq j i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, 2 * π * (k / 10000) * (10 / k) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul ((norm_le_pi_norm _ i).trans (width hk hj))
        ((norm_le_pi_norm _ i).trans hx) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      norm_num
      field_simp
      linarith [Real.pi_pos]

theorem lower (hk : 0 < k) (x : V 3) (hx : ‖x‖ ≤ 10 / k) :
    (modes k).card / 2 ≤ ‖bumper k x‖ := by
  calc
    _ = ∑ _j ∈ modes k, (1:ℝ)/2 := by simp [div_eq_mul_inv]
    _ ≤ (bumper k x).re := by
      unfold bumper
      rw [Complex.re_sum]
      apply Finset.sum_le_sum
      intro j hj
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) (phase hk x hx j hj)
      rw [Real.cos_pi_div_three, Real.cos_abs] at h
      rw [osc, cis, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      exact h
    _ ≤ _ := Complex.re_le_norm _

def aim (i : Note × Λ 3) := zone i.1 + i.2

def targets (s : Finset Note) (k : ℝ) := image (s ×ˢ modes k) aim

def sub (s : Finset Note) (k : ℝ) (z : Λ 3) := s.filter fun a => z - zone a ∈ modes k

theorem sum_sub {E : Type} [AddCommMonoid E] (s : Finset Note) (k : ℝ) (z : Λ 3) (g : Note → E) :
    ∑ i ∈ strand (s ×ˢ modes k) aim z, g i.1 = ∑ a ∈ sub s k z, g a := by
  refine Finset.sum_nbij' Prod.fst (fun a => (a, z - zone a)) ?_ ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals simp only [mem_strand, Finset.mem_product, aim, sub, Finset.mem_filter]
  · rintro ⟨a, j⟩ ⟨⟨ha, hj⟩, rfl⟩
    simpa using And.intro ha hj
  · exact fun a ha => ⟨ha, by abel⟩
  · rintro ⟨a, j⟩ ⟨-, rfl⟩
    simp

theorem fee_rss (s : Finset Note) (k : ℝ) (C : Cell) (A : Ledger) :
    rss (targets s k) (fun z => fee C A (sub s k z)) ^ 2 =
      (modes k).card * fee C A s ^ 2 := by
  unfold fee targets
  rw [rss_sq, rss_sq]
  simp_rw [rss_sq, ← sum_sub]
  rw [sum_strand (fun _ => to_image aim), Finset.sum_product, Finset.mul_sum]
  simp

theorem expansion (s : Finset Note) (g : Note → Display) (k t : ℝ) (x : V 3) :
    Expansion (targets s k) id
      (fun z => osc z (-x) • poly (sub s k z) g (vecT t x))
      (fun y => bumper k (y - x) • poly s g (vecT t y)) := by
  intro y
  beta_reduce
  rw [poly, bumper, Finset.smul_sum]
  simp only [Finset.sum_smul, ← Finset.sum_product']
  rw [← sum_strand (fun _ => to_image aim)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [poly, ← sum_sub, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a, j⟩ h
  have e : zone a + j = z := (mem_strand.mp h).2
  subst z
  simp only [id_eq, osc_vecT, smul_smul]
  rw [← mul_assoc (osc (zone a + j) y), ← osc_at_add, ← sub_eq_add_neg,
    osc_add, show osc (space a.1) y = osc (zone a) (y-x) * osc (space a.1) x from by
      simp only [zone, ← osc_at_add, sub_add_cancel]]
  congr 1
  ring

def survey (s : Finset Note) (g : Note → Display) (k t : ℝ) (x : V 3) :=
  rss (targets s k) (fun z => ‖poly (sub s k z) g (vecT t x)‖)

theorem box (s : Finset Note) (g : Note → Display) (hk : 20 ≤ k) (t : ℝ) (x : V 3) :
    (modes k).card / 2 * boxRms k (poly s g) t x ≤
    k * √k * (Fintype.card DisplayIx * survey s g k t x) := by
  have h0 : 0 < k := by linarith
  have ex := expansion s g k t x
  have hf : Continuous (poly s g) := continuous_series ..
  unfold boxRms
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (ball_le (slice_ct hf t) ex.continuous ex.per (by positivity)
    ((div_le_iff₀ h0).mpr (by linarith)) ?_).trans ?_
  · intro y hy
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact lower h0 _ (by simpa only [mem_closedBall, dist_eq_norm] using hy)
  · simpa only [norm_smul, norm_osc, one_mul, survey] using ex.parseval_le

private theorem input (f : PaneView) (hf : Continuous f) (hp : TPer f) (hk : 20 ≤ k) :
    ∃ M, ∀ t x, boxRms k f t x ≤ M := by
  obtain ⟨M, hM⟩ := hp.exists_bound hf
  refine ⟨k * √k * lpNorm (fun _ : V 3 => M) 2 tvol, fun t x =>
    (box_le hf hp hk t x).trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
  · exact Front.Tcook.lp_mono (memLp_const _) fun y => (hM _).trans (le_abs_self _)
  · have : 0 ≤ k := by linarith
    positivity

section
variable [Request] [Design] [Scene] {C : Hy Cell} {s : Hy (Finset Note)} {A : Hy Ledger}
    {k G : Hy ℝ} (hs : Leaf C A s) (hk : High C k)

include hk in
theorem card_cost : ↑(modes k).card ≐ k ^ 3 := by
  have e : Ev (↑(modes k).card = ((⌊k / 10000⌋ : ℤ) + 1 : ℝ)^3 ∧
      (⌊k / 10000⌋ : ℤ) + 1 ≤ k / 10000 + (1:ℝ) ∧
      k / 10000 < (⌊k / 10000⌋ : ℤ) + (1:ℝ)) :=
    hk.one_le.mono fun h => ⟨card (zero_lt_one.trans_le h),
      by linarith [Int.floor_le (k/10000)], Int.lt_floor_add_one _⟩
  ugrow [e, hk.one_le]

variable (hb : k ≲[faint] A.p)

omit [Request] [Design] [Scene] in
theorem from_sub {z : Hy (Λ 3)} {a : Hy Note} (ha : Ev (a ∈ sub s k z)) :
    Ev (a ∈ s) :=
  ha.mono fun h => (Finset.mem_filter.mp h).1

include hs hk hb

theorem band (z : Hy (Λ 3)) : Band C k A (sub s k z) := by
  refine ⟨hs.subset (.of_forall fun h => (Finset.mem_filter.mp h).1), hk, hb, ?_⟩
  have h (a : Hy Note) (ha : Ev (a ∈ sub s k z)) :
      ‖freq z - freq (zone a)‖ ≲ k := by
    have : Ev (‖freq z - freq (zone a)‖ ≤ 2 * π * (k / 10000)) := by
      filter_upwards [hk.one_le, ha] with _ hk ha
      rw [← freq_sub]
      exact width (zero_lt_one.trans_le hk) (Finset.mem_filter.mp ha).2
    ugrow [this]
  intro a b ha hb
  have : Ev (freq (zone a) - freq (zone b) =
      (freq z - freq (zone b)) - (freq z - freq (zone a))) :=
    by apply Ev.of_forall; intro; abel
  vgrow [this, h a ha, h b hb]

variable (g : Hy (Note → Display)) (hg : ∀ a : Hy Note, Ev (a ∈ s) →
    ‖g a‖ ≲[faint] A.b a * G)
include hg

theorem sample_box {S : Hy Shots} (hS : Uniform C S) :
    Energy S.ids (fun i => boxRms k (poly s g) (S.t i) (S.x i))
      (√S.N * √(k * A.p) * fee C A s * G) := by
  have fees : Energy (targets s k) (fun z => fee C A (sub s k z)) (k * √k * fee C A s) := by
    have e := Ev.of_forall (fee_rss s k C A)
    unfold Energy
    ugrow [e, hk.fast, card_cost hk]
  have sv : Energy S.ids (fun i => survey s g k (S.t i) (S.x i))
      (k * √k * fee C A s * (√(S.N * (k * A.p)) * G)) := by
    unfold survey
    refine (fees.scale _).swap fun z _ => ?_
    exact (band_poly (band hs hk hb z) hS g
      (fun a ha => hg a (from_sub ha))).weaken (by ugrow [])
  refine sv.pay ((k * √k)⁻¹) ?_ (by ugrow [hk.fast, hs.high.fast])
  intro i _
  have h := (big_high hs.base hk).mono fun h => box s g h (S.t i) (S.x i)
  have : Ev (0 ≤ boxRms k (poly s g) (S.t i) (S.x i)) :=
    hk.one_le.mono fun h => mul_nonneg
      (mul_nonneg (zero_le_one.trans h) (Real.sqrt_nonneg _)) lpNorm_nonneg
  have c : Ev (0 ≤ ((modes k).card : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [c, h, this, hk.fast, card_cost hk]

end
end Bump

/-! ## Single-ledger level -/

theorem single [Request] [Design] [Scene] {C : Hy Cell} (hb : BasicScale C)
    (A : Hy Ledger) (ha : High C A.p) {H : Hy Head}
    {f : Hy PaneView} (hc : Ev (Color H A.p f))
    (G : Hy (Note → Display)) (hf : Ev (Expansion A.page Prod.fst G f))
    (hg : ∀ a : Hy Note, Ev (a ∈ A.page) → ‖G a‖ ≲[faint] √A.p * A.b a) :
    Level C H A.p f false (A.cost C) := by
  have hs := leaf_page hb A ha
  have e := fee_page hb A
  have hg' (a : Hy Note) (h : Ev (a ∈ A.page)) : ‖G a‖ ≲[faint] A.b a * √A.p := by
    ugrow [hg a h]
  have hm : Marg A.page zone (fun a => ‖G a‖) (A.cost C * √A.p) :=
    hs.spatial.pay _ hg' (by ugrow [e])
  have hslice (t : Hy ℝ) : score f t ≲[faint] A.cost C * √A.p :=
    Marg.slice hm hf t
  have hct := hf.mono Expansion.continuous
  have hp := hf.mono Expansion.per
  refine ⟨hc, hct, hp, level_point hb ha hc hslice, hslice, by simp, ?_, ?_⟩
  · change Peak _ (A.cost C * A.p * √A.p)
    apply peak_shot hb (hf.mono fun h => peak_input h.continuous h.per)
    intro S hS
    refine ((band_poly hs.band hS G hg').dom ?_).weaken (by ugrow [e, ha.fast])
    intro i _
    have : Ev (f (vecT (S.t i) (S.x i)) = poly A.page G (S.X i)) := hf.mono fun h => h _
    vgrow [this]
  · intro k hk h
    apply peak_shot hb
    · filter_upwards [hct, hp, big_high hb hk] with _ hc hp hk
      exact Bump.input _ hc hp hk
    intro S hS
    have h' : k ≲[faint] A.p := by ugrow [hk.fast, h]
    refine ((Bump.sample_box hs hk h' G hg' hS).dom ?_).weaken (by ugrow [e, ha.fast, hk.fast])
    intro i _
    have : Ev (boxRms k f (S.t i) (S.x i) = boxRms k (poly A.page G) (S.t i) (S.x i)) :=
      hf.mono fun h => congrArg (fun g => boxRms k g (S.t i) (S.x i)) (funext h)
    ugrow [this]

/-! ## Pair marginals

For a pair of bands. Consider the positive majorant, grouping by
sum of frequency labels. This convolution has an energy bound
from endpoint × slice.
-/

/-- Spacetime sum mode. -/
def out (x : Note × Note) := x.1.1 + x.2.1

/-- Spatial sum mode. -/
def lane (x : Note × Note) := space (out x)

theorem lane_eq (x : Note × Note) : lane x = zone x.1 + zone x.2 := rfl

/-- Positive spectrum. Absolute values are implicit in summations. -/
def duo (A B : Ledger) (x : Note × Note) := A.b x.1 * B.b x.2

def hum (A : Ledger) (s : Finset Note) (X : V 4) : ℂ :=
  ∑ a ∈ s, osc a.1 X * (|A.b a| : ℝ)

theorem hum_exp (A : Ledger) (s : Finset Note) :
    Expansion s Prod.fst (fun a => (|A.b a| : ℝ) : Note → ℂ) (hum A s) :=
  fun _ => rfl

theorem hum_parseval (A B : Ledger) (s t : Finset Note) :
    rss (image (s ×ˢ t) out) (loads (s ×ˢ t) out (duo A B)) =
    lpNorm (fun X => hum A s X * hum B t X) 2 tvol := by
  have h : Expansion (s ×ˢ t) out (fun x => ((|duo A B x| : ℝ):ℂ))
      (fun X => hum A s X * hum B t X) := by
    intro X
    beta_reduce
    rw [hum, hum, Finset.sum_mul, Finset.sum_product]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul, out, duo, abs_mul, osc_add, Complex.ofReal_mul]
    ring
  rw [h.grouped.parseval]
  apply congrArg
  funext j
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_of_nonneg (loads_nonneg ..)).symm

/-- Symmetry for pair marginal costs. -/
theorem Marg.swap [Request] [Design] [Scene]
    {s t : Hy (Finset Note)} {f : Hy (Note × Note → ℝ)} {A : Hy ℝ}
    (h : Marg (s ×ˢ t) out f A) :
    Marg (t ×ˢ s) out (fun x => f x.swap) A := by
  refine Marg.of_strands (h.energy _) fun j _ => ?_
  exact Mass.pull (f := f) (s := strand (s ×ˢ t) out j) (by
    unfold Mass
    change loads (s ×ˢ t) out f j ≲[faint] _
    ugrow []) Prod.swap (by
      apply Ev.of_forall
      intro _ x hx
      simpa [mem_strand, out, add_comm, and_left_comm, and_assoc] using hx)
    (.of_forall fun _ _ _ e => Prod.swap_injective e)

variable [Request] [Design] [Scene] {C : Hy Cell} {A B : Hy Ledger}
    {s t : Hy (Finset Note)} {k : Hy ℝ}

theorem mode_marg (hs : Band C k A s) (ht : Leaf C B t) :
    Marg (s ×ˢ t) out (duo A B) (fee C A s * fee C B t * √(k * A.p)) := by
  have he := hs.endpoint (G := 1) (.of_forall (hum_exp A s)) (fun a _ => by simp; ugrow [])
  have hm : Marg t zone (fun a => ‖((|B.b a| : ℝ) : ℂ)‖) (fee C B t) :=
    ht.spatial.dom (fun a _ => by simp; ugrow [])
  have hslice := Marg.slice_complex (p := Prod.fst) hm (.of_forall (hum_exp B t))
  have h := peak_product (f := hum A s) (g := hum B t)
    (.of_forall (hum_exp A s).continuous) (.of_forall (hum_exp B t).continuous)
    he hslice
  unfold Marg Energy
  simp_rw [hum_parseval]
  ugrow [h]

theorem lane_mass (hs : Leaf C A s) (ht : Leaf C B t) (z : Hy (Λ 3)) :
    Mass (strand (s ×ˢ t) lane z) (duo A B) (fee C A s * fee C B t) := by
  refine hs.spatial.join ht.spatial (z - ·) ?_ Prod.fst Prod.snd ?_ ?_
  · exact .of_forall fun h => by simpa using h
  · apply Ev.of_forall
    intro _ x hx
    obtain ⟨h, e⟩ := mem_strand.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp h
    exact ⟨ha, hb, by rw [← e, lane_eq]; abel⟩
  · exact .of_forall fun _ _ _ e => e

theorem lane_cube (hs : Band C k A s) (ht : Band C k B t) :
    Cube (image (s ×ˢ t) lane) k := by
  refine ⟨high_span hs.base hs.width, ?_⟩
  intro i j hi hj
  obtain ⟨x, hx, e⟩ := eimage hi
  obtain ⟨y, hy, e'⟩ := eimage hj
  obtain ⟨ha, hb⟩ := ev_and.mp (hx.mono Finset.mem_product.mp)
  obtain ⟨ha', hb'⟩ := ev_and.mp (hy.mono Finset.mem_product.mp)
  have : Ev (freq i - freq j = (freq (zone x.1) - freq (zone y.1)) +
      (freq (zone x.2) - freq (zone y.2))) := by
    filter_upwards [e, e'] with _ e e'
    rw [← e, ← e', lane_eq, lane_eq, freq_add, freq_add]
    abel
  vgrow [this, hs.diam ha ha', ht.diam hb hb']

theorem lane_marg (hs : Band C k A s) (ht : Band C k B t) :
    Marg (s ×ˢ t) lane (duo A B) (fee C A s * fee C B t * (k * √k)) := by
  refine Marg.of_strands (g := fun _ => fee C A s * fee C B t) (Energy.iff_sq.mpr ?_)
    (fun z _ => lane_mass hs.toLeaf ht.toLeaf z)
  exact (lane_cube hs ht).count.pay ((fee C A s * fee C B t) ^ 2)
    (fun _ _ => by ugrow []) (by ugrow [hs.width.fast])

omit [Request] [Design] [Scene] in
/-- From exchange size to spatial matching. -/
theorem exchange {a b : Hy Note} {l : Hy (Λ 4)} {k : Hy ℝ}
    (hl : ‖freq l‖ ≲ k) (h : ‖freq (l + a.1 + b.1)‖ ≲ k) :
    ‖freq (zone a) + freq (zone b)‖ ≲ k := by
  have : Ev (‖freq (zone a) + freq (zone b)‖ ≤ ‖freq (a.1 + b.1)‖) := by
    apply Ev.of_forall
    intro
    rw [← freq_add]
    exact ((freq_space (a.1 + b.1)) ▸ space_norm_le (freq (a.1 + b.1)))
  have e : Ev (freq (a.1 + b.1) = freq (l + a.1 + b.1) - freq l) := by
    apply Ev.of_forall; intro; rw [add_assoc, freq_add l]; abel
  vgrow [this, e, h, hl]

/-! ## Mixture -/

namespace Mix

abbrev Ix := Λ 4 × Note × Note

def mode (i : Ix) := i.1 + i.2.1.1 + i.2.2.1

/-- Active terms of the mixture, with their costs. -/
structure Input (C : Hy Cell) (k : Hy ℝ) (A B : Hy Ledger)
    (u : Hy (Finset Ix)) (f : Hy (Ix → ℝ))
    (r : Hy (Finset (Λ 4))) (w : Hy (Λ 4 → ℝ)) : Prop where
  base : BasicScale C
  high : High C k
  left : High C A.p
  right : High C B.p
  places : Ev (∀ i ∈ u, i.1 ∈ r ∧ i.2.1 ∈ A.page ∧ i.2.2 ∈ B.page)
  weight : Mass r w 1
  cost (i : Hy Ix) : Ev (i ∈ u) →
    (k ≲ A.p) ∧ (k ≲ B.p) ∧
    (‖freq (zone i.2.1) + freq (zone i.2.2)‖ ≲ k) ∧
    (f i ≲[faint] w i.1 * k⁻¹ * duo A B i.2)

variable {u : Hy (Finset Ix)} {f : Hy (Ix → ℝ)}
    {r : Hy (Finset (Λ 4))} {w : Hy (Λ 4 → ℝ)} (h : Input C k A B u f r w)

include h

theorem marg {J : Type} [AddCommGroup J] (q : Λ 4 → J) (add : ∀ x y, q (x + y) = q x + q y)
    (D : Hy ℝ) (pay : ∀ {s t : Hy (Finset Note)}, Band C k A s → Band C k B t →
      Marg (s ×ˢ t) (fun x => q (out x)) (duo A B) (fee C A s * fee C B t * (k * D))) :
    Marg u (fun i => q (mode i)) f (A.cost C * B.cost C * D) := by
  apply Marg.vac
  intro i hi
  obtain ⟨ha, hb, -⟩ := h.cost i hi
  apply Marg.dual
  intro z E hz
  refine ((h.weight.scale (A.cost C * B.cost C * D * E)).project Prod.fst
    (h.places.mono fun hp i hi => (hp i hi).1) ?_).weaken (by ugrow [])
  intro l _
  let v : Hy (Finset Ix) := strand u Prod.fst l
  have hp : Ev (∀ i ∈ v, i.2.1 ∈ A.page) :=
    h.places.mono fun hp i hi => (hp i (mem_strand.mp hi).1).2.1
  have hq : Ev (∀ i ∈ v, i.2.2 ∈ B.page) :=
    h.places.mono fun hp i hi => (hp i (mem_strand.mp hi).1).2.2
  refine (Mass.matching (u := v) h.high (leaf_page h.base A h.left) (leaf_page h.base B h.right)
    (by ugrow [ha]) (by ugrow [hb]) (·.2.1) (·.2.2) hp hq
    (fun i hi => by ugrow [(h.cost i (estrand hi).1).2.2.1])
    (w l * D * E) ?_).weaken (by ugrow [fee_page h.base A, fee_page h.base B])
  intro v' s t hv' hs ht hs' ht'
  have hm := pay hs.toBand ht.toBand
  have htst : Marg (image u (fun i => q (mode i))) id z E :=
    Marg.of_inj hz (.of_forall fun _ _ _ e => e)
  have ok : Ev (∀ i ∈ v', i.2 ∈ s ×ˢ t ∧
      q (mode i) ∈ image u (fun j => q (mode j)) ∧ q (mode i) = q l + q (out i.2)) := by
    filter_upwards [hv', hs', ht'] with _ hv hs ht i hi
    obtain ⟨hi', e⟩ := mem_strand.mp (hv hi)
    refine ⟨Finset.mem_product.mpr ⟨hs i hi, ht i hi⟩, to_image _ hi', ?_⟩
    rw [mode, e, add_assoc, add, out]
  have inj : Ev (Set.InjOn (fun i => (i.2, q (mode i))) v') :=
    hv'.mono fun hv i hi j hj e => Prod.ext
      ((mem_strand.mp (hv hi)).2.trans (mem_strand.mp (hv hj)).2.symm)
      (Prod.mk.inj e).1
  refine (hm.join htst (q l + ·) (.of_forall fun h => add_left_cancel h)
    Prod.snd (fun i => q (mode i)) ok inj).pay (w l * k⁻¹) ?_ (by ugrow [h.high.fast])
  intro i hi
  obtain ⟨hi, e⟩ := estrand ((hv'.and hi).mono fun h => h.1 h.2)
  have : Ev (w i.1 = w l) := e.mono (congrArg w)
  ugrow [this, (h.cost i hi).2.2.2]

theorem spatial : Marg u (fun i => space (mode i)) f (A.cost C * B.cost C * √k) :=
  marg h space (fun _ _ => rfl) _ (fun hs ht => lane_marg hs ht)

theorem spacetime : Marg u mode f (A.cost C * B.cost C * √(C.P / k)) :=
  marg h id (fun _ _ => rfl) _ fun hs ht => (mode_marg hs ht.toLeaf).weaken
    (by ugrow [h.left.fast, h.high.fast, h.base.fast])

end Mix

theorem mixture (hb : BasicScale C) (A B : Hy Ledger) (ha : High C A.p) (hc : High C B.p)
    {k : Hy ℝ} (hk : High C k) {H : Hy Head} {f : Hy PaneView}
    (hcol : Ev (Color H k f))
    (s : Hy (Finset (Λ 4))) (w : Hy (Λ 4 → ℂ))
    (hw : (∑ l ∈ s, ‖w l‖) ≲[faint] 1)
    (hs : ∀ l : Hy (Λ 4), Ev (l ∈ s) → ‖freq l‖ ≲ k)
    (G : Hy (Λ 4 → Note → Note → Display))
    (hf : Ev (∀ X, f X = ∑ l ∈ s, w l •
      ∑ a ∈ A.page, ∑ b ∈ B.page, osc (l + a.1 + b.1) X • G l a b))
    (hg : ∀ (l : Hy (Λ 4)) (a b : Hy Note),
      Ev (l ∈ s) → Ev (a ∈ A.page) → Ev (b ∈ B.page) → Ev (G l a b ≠ 0) →
        Charge2 k A B l a b (G l a b)) :
    Level C H k f true (A.cost C * B.cost C) := by
  classical
  let u : Hy (Finset Mix.Ix) :=
    (s ×ˢ (A.page ×ˢ B.page)).filter fun i => G i.1 i.2.1 i.2.2 ≠ 0
  let g : Hy (Mix.Ix → Display) := fun i => w i.1 • G i.1 i.2.1 i.2.2
  have he : Ev (Expansion u Mix.mode g f) := by
    filter_upwards [hf] with _ hf X
    unfold u
    rw [Finset.sum_filter_of_ne, hf, Finset.sum_product]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.smul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    · intro i _ h e
      apply h
      simp [g, e]
  have hp : Ev (∀ i ∈ u, i.1 ∈ s ∧ i.2.1 ∈ A.page ∧ i.2.2 ∈ B.page) := by
    apply Ev.of_forall
    intro _ i hi
    simpa only [Finset.mem_product] using (Finset.mem_filter.mp hi).1
  have h : Mix.Input C k A B u (fun i => ‖g i‖) s (fun l => ‖w l‖) := by
    refine ⟨hb, hk, ha, hc, hp, ?_, ?_⟩
    · simpa [Mass, total] using hw
    intro i hi
    obtain ⟨hl, hab⟩ := ev_and.mp ((hi.and hp).mono fun h => h.2 i h.1)
    obtain ⟨ha, hc⟩ := ev_and.mp hab
    have ch := hg i.1 i.2.1 i.2.2 hl ha hc (hi.mono fun h => (Finset.mem_filter.mp h).2)
    refine ⟨ch.high.1, ch.high.2, exchange (hs i.1 hl) ch.size, ?_⟩
    unfold g duo
    vgrow [ch.cost]
  exact level_correction hb hk hcol
    (fun t => (Mix.spatial h).slice he t)
    ((Mix.spacetime h).lp_poly he)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound
