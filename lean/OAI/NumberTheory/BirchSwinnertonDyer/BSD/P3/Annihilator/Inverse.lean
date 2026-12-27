module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DecayExp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator

open P1 Complex Filter Set MeasureTheory
open scoped Real ContDiff Topology

def vert (σ y : ℝ) : ℂ := σ + I * y

@[simp] theorem vert_re (σ y) : (vert σ y).re = σ := by simp [vert]
@[simp] theorem vert_im (σ y) : (vert σ y).im = y := by simp [vert]
theorem vert_neg (σ y) : vert (-σ) (-y) = - vert σ y := by apply Complex.ext <;> simp

@[fun_prop] theorem continuous_vert (σ) : Continuous (vert σ) := by unfold vert; fun_prop

def brom (D : ℂ → ℂ) (σ t : ℝ) : ℂ :=
  (∫ y, exp (-vert σ y * t) * D (vert σ y)) / (2 * π)

def RapidOn (D : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s, ‖z‖ ^ k * ‖D z‖ ≤ C

structure Rapid (D : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ D
  rapid (a : ℝ) : RapidOn D {z | |z.re| ≤ a}

variable {D D' : ℂ → ℂ} {s : Set ℂ}

namespace RapidOn

lemma restrict (h : RapidOn D s) {s'} (hs : s' ⊆ s) : RapidOn D s' := by
  intro k
  obtain ⟨C, hC, h⟩ := h k
  exact ⟨C, hC, fun z hz ↦ h z (hs hz)⟩

lemma mono (h : RapidOn D s) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ z ∈ s, ‖D' z‖ ≤ c * ‖D z‖) : RapidOn D' s := by
  intro k
  obtain ⟨C, hC, h⟩ := h k
  refine ⟨c*C, by positivity, fun z hz ↦ ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (hle z hz) (by positivity))
  rw [mul_left_comm]
  gcongr
  exact h z hz

lemma add (h : RapidOn D s) (h' : RapidOn D' s) :
    RapidOn (fun z ↦ D z + D' z) s := by
  intro k
  obtain ⟨C, hC, h⟩ := h k
  obtain ⟨C', hC', h'⟩ := h' k
  refine ⟨C+C', by positivity, fun z hz ↦ ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity))
  rw [mul_add]
  exact add_le_add (h z hz) (h' z hz)

lemma cmul (h : RapidOn D s) (c : ℂ) : RapidOn (fun z ↦ c * D z) s :=
  h.mono (norm_nonneg c) fun _ _ ↦ by simp

lemma zmul (h : RapidOn D s) : RapidOn (fun z ↦ z * D z) s := by
  intro k
  simpa [pow_succ, mul_assoc] using h (k+1)

lemma integrable {σ : ℝ} (h : RapidOn D {z | z.re = σ})
    (hc : Continuous (fun y ↦ D (vert σ y))) :
    Integrable (fun y ↦ D (vert σ y)) := by
  obtain ⟨C, _, hC⟩ := h 0
  obtain ⟨C', _, hC'⟩ := h 2
  refine (integrable_inv_one_add_sq.const_mul (C+C')).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity), add_mul]
  apply add_le_add
  · simpa using hC (vert σ y) (vert_re ..)
  apply le_trans _ (hC' (vert σ y) (vert_re ..))
  rw [← sq_abs y]
  gcongr
  simpa using abs_im_le_norm (vert σ y)

end RapidOn

lemma integrable_exp {σ : ℝ} (h : Integrable (fun y ↦ D (vert σ y))) (t : ℝ) :
    Integrable (fun y ↦ exp (-vert σ y * t) * D (vert σ y)) :=
  (h.norm.const_mul (Real.exp (-σ*t))).mono'
    (AEStronglyMeasurable.mul (by fun_prop) h.1)
    (ae_of_all _ fun y ↦ by simp [norm_exp])

lemma brom_derivative {σ : ℝ} (h : Integrable (fun y ↦ D (vert σ y)))
    (h' : Integrable (fun y ↦ -vert σ y * D (vert σ y))) (t : ℝ) :
    HasDerivAt (brom D σ) (brom (fun z ↦ -z * D z) σ t) t := by
  unfold brom
  apply HasDerivAt.div_const
  have b := (show ContinuousAt (fun x => Real.exp (-σ*x)) t by fun_prop).eventually
    (ge_mem_nhds (lt_add_one _))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t : ℝ ↦ fun y ↦ exp (-vert σ y * t) * D (vert σ y))
    (F' := fun t : ℝ ↦ fun y ↦ exp (-vert σ y * t) * (-vert σ y * D (vert σ y)))
    b (.of_forall fun x ↦ (integrable_exp h x).1)
    (integrable_exp h t)
    (integrable_exp (D := fun z ↦ -z * D z) h' t).1
    (.of_forall fun y x hx ↦ ?_) (h'.norm.const_mul (Real.exp (-σ*t)+1))
    (.of_forall fun y x _ ↦ ?_)).2
  · rw [norm_mul, norm_exp]
    gcongr
    simpa using hx
  · simpa [mul_assoc] using
      (((hasDerivAt_id' x).ofReal_comp.const_mul (-vert σ y)).cexp.mul_const (D (vert σ y)))

namespace Rapid

lemma dz (h : Rapid D) : Rapid (fun z ↦ -z * D z) :=
  ⟨differentiable_id.neg.mul h.diff, fun a ↦ by simpa using (h.rapid a).zmul.cmul (-1)⟩

lemma integrable (h : Rapid D) (σ : ℝ) : Integrable (fun y ↦ D (vert σ y)) :=
  ((h.rapid |σ|).restrict (by simp +contextual [subset_def])).integrable
    (h.diff.continuous.comp (continuous_vert σ))

lemma shift (h : Rapid D) (σ τ t : ℝ) : brom D σ t = brom D τ t := by
  unfold brom
  congr 1
  have hd := h.diff
  refine vertical_shift (f := fun z ↦ exp (-z * t) * D z) (by fun_prop)
    (integrable_exp (h.integrable σ) _) (integrable_exp (h.integrable τ) _) ?_
  let a := max |σ| |τ|
  obtain ⟨C, hC, hb⟩ := h.rapid a 1
  intro ε hε
  refine ⟨Real.exp (a * |t|) * (C+1) / ε, fun x hx y hy ↦ ?_⟩
  change ‖exp (- vert x y * t) * D (vert x y)‖ ≤ ε
  have hx' : |x| ≤ a := by
    apply (show uIcc σ τ ⊆ Icc (-a) a from ?_) hx |> abs_le.mpr
    exact uIcc_subset_Icc (abs_le.mp (le_max_left ..)) (abs_le.mp (le_max_right ..))
  have hy' : |y| ≤ ‖vert x y‖ := by simpa using abs_im_le_norm (vert x y)
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) (hy.trans hy'))
  apply le_trans _ ((div_le_iff₀ hε).mp (hy.trans hy'))
  rw [norm_mul, norm_exp, mul_left_comm]
  gcongr
  · simp only [mul_re, neg_re, vert_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    calc
      _ ≤ |-x * t| := le_abs_self _
      _ ≤ _ := by rw [abs_mul, abs_neg]; gcongr
  · apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    simpa using hb (vert x y) (by simpa)

lemma derivative (h : Rapid D) (t : ℝ) :
    HasDerivAt (brom D 0) (brom (fun z ↦ -z * D z) 0 t) t :=
  brom_derivative (h.integrable 0) (h.dz.integrable 0) t

lemma derivative_eq (h : Rapid D) :
    deriv (brom D 0) = brom (fun z ↦ -z * D z) 0 :=
  funext fun t ↦ (h.derivative t).deriv

lemma smooth (h : Rapid D) : ContDiff ℝ ∞ (brom D 0) := by
  rw [contDiff_infty]
  intro n
  have hd (D : ℂ → ℂ) (h : Rapid D) : Differentiable ℝ (brom D 0) :=
    fun t ↦ (h.derivative t).differentiableAt
  induction n generalizing D with
  | zero => simpa [contDiff_zero] using (hd D h).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, h.derivative_eq]
    exact ⟨hd D h, by simp, ih h.dz⟩

lemma brom_le (h : Rapid D) (σ t : ℝ) :
    Real.exp (σ*t) * ‖brom D 0 t‖ ≤ (∫ y, ‖D (vert σ y)‖) / ‖(2 * π : ℂ)‖ := by
  rw [h.shift 0 σ, brom, norm_div, ← mul_div_assoc]
  gcongr
  calc
    _ ≤ Real.exp (σ*t) * ∫ y, ‖exp (-vert σ y * t) * D (vert σ y)‖ := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ = _ := by
      rw [← integral_const_mul]
      simp [norm_exp, neg_mul, ← mul_assoc, ← Real.exp_add]

lemma decay (h : Rapid D) (a : ℝ) : HasDecay a (fun _ : Unit ↦ brom D 0) := by
  refine ⟨fun _ ↦ h.smooth, fun n ↦ ?_⟩
  induction n generalizing D with
  | zero =>
    rw [iteratedDeriv_zero]
    let C (σ : ℝ) := (∫ y, ‖D (vert σ y)‖) / ‖(2 * π : ℂ)‖
    refine ⟨max (C a) (C (-a)), fun _ x ↦ ?_⟩
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact (h.brom_le a x).trans (le_max_left ..)
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      exact (h.brom_le (-a) x).trans (le_max_right ..)
  | succ _ ih =>
    rw [iteratedDeriv_succ', h.derivative_eq]
    exact ih h.dz

lemma even (he : Function.Even D) : Function.Even (brom D 0) := by
  intro t
  rw [brom, brom, ← integral_neg_eq_self]
  have v y : vert 0 (-y) = -vert 0 y := by simpa using vert_neg 0 y
  unfold Function.Even at he
  simp [v, he]

lemma transform (h : Rapid D) (z : ℂ) : laplace (brom D 0) z = D z := by
  let f (y : ℝ) := D (vert z.re (-y))
  have hf : Integrable f := (h.integrable z.re).comp_neg
  have hc : Continuous f := h.diff.continuous.comp ((continuous_vert _).comp continuous_neg)

  have hp : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * π ≠ 0)
  have ff (t : ℝ) :
      laplace f (I * t) = 2 * π * (exp (z.re * (t : ℂ)) * brom D 0 t) := by
    rw [laplace, ← integral_neg_eq_self, h.shift 0 z.re, brom,
      ← mul_div_assoc, mul_div_cancel₀ _ hp, ← integral_const_mul]
    congr 1
    ext1 y
    dsimp [f]
    rw [← mul_assoc, ← exp_add, neg_neg, ofReal_neg]
    unfold vert
    ring_nf
  have hi : Integrable (fun t : ℝ ↦ laplace f (I * t)) := by
    simp_rw [ff]
    apply Integrable.const_mul
    have hi := ((HasDecay.exp z.re).ofReal.mul
      (h.decay (|z.re|+1))).integrable (by linarith) ()
    simpa using! hi
  have el : D z = f (-z.im) := by
    unfold f
    congr 1
    apply Complex.ext <;> simp
  rw [el, ← laplace_inversion hf hi hc.continuousAt, ← integral_div, laplace]
  congr 1
  ext1 t
  rw [ff, mul_left_comm, mul_div_cancel_left₀ _ hp, ← mul_assoc, ← exp_add, ofReal_neg]
  congr 2
  nth_rw 1 [← re_add_im z]
  ring

/-- Maximum principle with a small Gaussian factor. -/
private lemma strip {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    {M a : ℝ} (ha : 0 < a) (hM : 1 ≤ M)
    (hb : ∀ w : ℂ, |w.re| = a → ‖f w‖ ≤ M)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in Bornology.cobounded ℂ, ‖f w‖ ≤ Real.exp (ε*‖w‖^2))
    (z : ℂ) (hz : |z.re| ≤ a) : ‖f z‖ ≤ M := by
  let g (ε : ℝ) (w : ℂ) := f w * exp (ε * (w^2-a^2))
  have h : Tendsto (fun ε => ‖g ε z‖) (𝓝[>] 0) (𝓝 ‖f z‖) := by
    simpa [g] using (show ContinuousWithinAt (fun ε => ‖g ε z‖) (Ioi 0) 0 by unfold g; fun_prop).tendsto
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have eq w : ‖g ε w‖ = ‖f w‖ * Real.exp (ε * (w.re^2-w.im^2-a^2)) := by
    simp [g, norm_exp, pow_two]
  have ij {x d : ℝ} (h : 0 < d) (hx : x ∈ ({-d,d} : Set ℝ)) : |x| = d := by
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with e|e <;> simp [e,abs_of_pos h]
  have bg := hg (ε/2) (by positivity)
  rw [← comap_norm_atTop] at bg
  obtain ⟨r,H⟩ := (atTop_basis.comap _).eventually_iff.mp bg
  let R := max (max a |z.im|) r
  have hR : a ≤ R := le_max_of_le_left (le_max_left ..)
  refine norm_le_of_forall_mem_frontier_norm_le
    ((Metric.isBounded_Icc (-a) a).reProdIm (Metric.isBounded_Icc (-R) R))
    (Differentiable.diffContOnCl (by unfold g; fun_prop)) ?_
    (subset_closure ⟨abs_le.mp hz, abs_le.mp (le_max_of_le_left (le_max_right ..))⟩)
  rw [frontier_reProdIm, closure_Icc, frontier_Icc (by linarith), frontier_Icc (by linarith)]
  rintro w (⟨⟨hw,hw'⟩,hw''⟩ | ⟨hw,-⟩) <;> rw [eq]
  · have hi := ij (ha.trans_le hR) hw''
    refine le_trans (mul_le_mul_of_nonneg_right (H.2 ?_) (Real.exp_pos _).le) ?_
    · exact (le_max_right ..).trans ((hi.ge.trans (abs_im_le_norm w)))
    · apply le_trans _ hM
      rw [← Real.exp_add, Real.exp_le_one_iff, ← normSq_eq_norm_sq, normSq_apply]
      nlinarith [sq_le_sq' hw hw', pow_le_pow_left₀ ha.le (hR.trans hi.ge) 2, sq_abs w.im]
  · refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hb w (ij ha hw))
    rw [Real.exp_le_one_iff, ← ij ha hw, sq_abs]; nlinarith

/-- Boundary control + functional equation + growth imply rapid decrease on all vertical
strips. -/
lemma of_FE (hd : Differentiable ℂ D) (he : Function.Even D)
    (hb : ∀ σ : ℝ, 1 < σ → RapidOn D {z | z.re = σ})
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in Bornology.cobounded ℂ, ‖D w‖ ≤ Real.exp (ε*‖w‖^2)) :
    Rapid D := by
  refine ⟨hd, fun a k ↦ ?_⟩
  obtain ⟨σ, hs, ha⟩ : ∃ σ : ℝ, 1 < σ ∧ a ≤ σ :=
    ⟨max a 2, lt_max_of_lt_right (by norm_num), le_max_left ..⟩
  obtain ⟨M, hM, hm⟩ := hb σ hs k
  refine ⟨M+1, by positivity, fun z hz ↦ ?_⟩
  rw [← norm_pow, ← norm_mul]
  refine strip (f := fun z => z^k * D z) (by fun_prop) (zero_lt_one.trans hs)
    (by linarith) ?_ ?_ _ (le_trans hz ha)
  · intro w hw
    rw [norm_mul, norm_pow]
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    rcases (abs_eq (by linarith : 0 ≤ σ)).mp hw with h|h
    · exact hm w h
    · simpa [he w] using hm (-w) (by simp [h])
  · intro ε hε
    filter_upwards [eventually_cobounded_le_norm (k / (ε/2)), hg (ε/2) (by positivity)]
      with w hw H
    have l := (lt_add_one ‖w‖).le.trans (Real.add_one_le_exp _)
    rw [norm_mul, norm_pow]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) l k)
      H (norm_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [(div_le_iff₀ (by positivity : 0 < ε/2)).mp hw, norm_nonneg w]

end Rapid

lemma brom_add {σ : ℝ} (h : Integrable (fun y ↦ D (vert σ y)))
    (h' : Integrable (fun y ↦ D' (vert σ y))) (t : ℝ) :
    brom (fun z ↦ D z + D' z) σ t = brom D σ t + brom D' σ t := by
  simp only [brom, mul_add]
  rw [integral_add (integrable_exp h _) (integrable_exp h' _), add_div]

lemma brom_cmul (D : ℂ → ℂ) (c : ℂ) (σ t : ℝ) :
    brom (fun z ↦ c * D z) σ t = c * brom D σ t := by
  simp only [brom, mul_left_comm _ c, integral_const_mul]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator
