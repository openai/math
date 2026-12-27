module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Factors.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion

/-!
# Signals with jet cancellation; Fourier inversion on a shifted line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open MeasureTheory
open scoped Real

/-- The even part of the signal. -/
def evenSignal (F : ℝ → ℝ) (x : ℝ) := (F x + F (-x))/2

/-- Weighted sample; x > 0. -/
def sample (h : ℝ → ℝ) (x : ℝ) : ℂ :=
  ↑(x ^ (-(1/4):ℝ) * h (Real.log x / 2))

private abbrev SD (B : ℝ) (f : ℝ → ℝ) := HasDecay B (fun _ : Unit => f)
private abbrev tr (f : ℝ → ℝ) := laplace (fun x => (f x : ℂ))

/-- `\hat f(w−1/2)`. -/
def V (f : ℝ → ℝ) (w : ℂ) := laplace (fun x => (f x : ℂ)) (w - 1/2)

/-- The data needed from a cancellation example. -/
structure Input (B : ℝ) (F : ℝ → ℝ) : Prop where
  pos : 1/2 < B
  decay : HasDecay B (fun _ : Unit => F)
  jets : ∀ w : ℂ, |(w - 1/2).re| < B → (¬∃ n : ℕ, w = -2 * (n+1)) → w ≠ 1 →
    analyticOrderAt riemannZeta w ≤
      analyticOrderAt (laplace (fun x => (F x : ℂ))) (w - 1/2)

variable {B c : ℝ} {F h : ℝ → ℝ} {w : ℂ}

private lemma inside (hc : c - 1/2 < min B 1) (hw : w ∈ box c) : |(w - 1/2).re| < B := by
  simpa using (mem_box.mp hw).trans_lt (lt_min_iff.mp hc).1

private lemma rapid_SD (hd : SD B h) (hc : c - 1/2 < min B 1) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ w ∈ box c, (1 + ‖w‖)^k * ‖V h w‖ ≤ M := by
  let D := 2/(B-(c-1/2)) * 3^k * decayNorm B k (fun _ : Unit => fun x => (h x : ℂ))
  refine ⟨|D|+1, by positivity, fun w hw => ?_⟩
  have l : 1 + ‖w‖ ≤ 2 + ‖w-1/2‖ := by
    have := norm_sub_norm_le w (1/2)
    norm_num at this
    linarith
  grw [l]
  exact (hd.ofReal.laplace_rapid (lt_min_iff.mp hc).1
    (by simpa using mem_box.mp hw) k ()).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))

private lemma even_SD (hd : SD B F) : SD B (evenSignal F) := by
  convert! (hd.add hd.reflect).const_smul (1/2 : ℝ) using 1
  ext
  simp [evenSignal]
  ring

private lemma reflect_V (hd : SD B F) (hw : |(w-1/2).re| < B) :
    V (evenSignal F) w = (V F w + V F (1-w))/2 := by
  let f := fun x => (F x : ℂ)
  let g := fun x => f (-x)
  have e : (fun x => (evenSignal F x : ℂ)) = fun x => (1/2) * (f+g) x := by
    ext1; simp [evenSignal, f, g]; ring
  unfold V
  rw [e, laplace_const_mul, laplace_add (hd.ofReal.laplaceAt hw ()).integrable
    (hd.reflect.ofReal.laplaceAt hw ()).integrable]
  rw [show 1-w-1/2 = -(w-1/2) by ring, ← laplace_reflect]
  ring

/-- Jet cancellation plus symmetrization gives precisely the `Factors`
hypothesis used for shifting the contour. -/
lemma Input.factor (H : Input B F) : ∃ Q, Factors (V (evenSignal F)) B Q := by
  let g := ratio (V F) Xi
  have hg {c : ℝ} (hc : c - 1/2 < min B 1) {w} (hw : w ∈ box c) :
      AnalyticAt ℂ g w ∧ V F w = g w * Xi w := by
    have az : AnalyticAt ℂ (fun z : ℂ => z - 1/2) w := by fun_prop
    have a : AnalyticAt ℂ (V F) w :=
      (H.decay.ofReal.laplaceAt (inside hc hw) ()).analyticAt.comp (f := fun z => z - 1/2) az
    suffices l : analyticOrderAt Xi w ≤ analyticOrderAt (V F) w by
      have := ratio_spec a (anaXi _) l (Xi_order_finite w)
      exact ⟨this.1, this.2.self_of_nhds⟩
    rcases eq_or_ne w 1 with rfl|ne
    · rw [analyticOrderAt_eq_zero.mpr (.inr (by simp [Xi]))]
      exact zero_le
    · have lo : -1 < w.re := by linarith [hw.1, (lt_min_iff.mp hc).2]
      change _ ≤ analyticOrderAt (tr F ∘ (fun z : ℂ => z - 1/2)) w
      rw [Xi_order lo ne, analyticOrderAt_comp_of_deriv_ne_zero az (by simp)]
      refine H.jets w (inside hc hw) ?_ ne
      rintro ⟨n, rfl⟩
      simp at lo
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have sym {c w} (hw : w ∈ box c) : 1-w ∈ box c := by
    constructor
    · rw [sub_re, one_re]; linarith [hw.2]
    · rw [sub_re, one_re]; linarith [hw.1]
  refine ⟨fun w => (g w + g (1-w))/2, ?_⟩
  constructor
  · simp [add_comm]
  · exact rapid_SD (even_SD H.decay)
  · intro c hc w hw
    exact ((hg hc hw).1.add
      ((hg hc (sym hw)).1.comp (f := fun z => 1-z) (by fun_prop))).div_const
  · intro c hc w hw
    rw [reflect_V H.decay (inside hc hw), (hg hc hw).2, (hg hc (sym hw)).2, Xi_reflect]
    ring

private lemma invert {Q : ℂ → ℂ} (hd : SD B h) (g : Factors (V h) B Q)
    (hc : c - 1/2 < min B 1) (hc' : 1/2 ≤ c) (t : ℝ) :
    (∫ y : ℝ, exp (-I * y * t) * V h (rail c y)) =
      2 * π * (exp (((c : ℂ) - 1/2) * t) * h t) := by
  have hu : |((c : ℂ)-1/2).re| < B := by
    rw [sub_re, ofReal_re, div_ofNat_re, one_re, abs_of_nonneg (sub_nonneg.mpr hc')]
    exact (lt_min_iff.mp hc).1
  let f := fun x : ℝ => exp (((c : ℂ)-1/2)*x) * h x
  have e (y : ℝ) : laplace f (I*y) = V h (rail c y) := by
    rw [laplace_mul_exp (fun x => (h x : ℂ)), V, rail]
    congr 1; ring
  have fc : Continuous f := Continuous.mul (by fun_prop) (hd.ofReal.smooth ()).continuous
  simp only [← e]
  have hn : (2:ℂ) * π ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_comm (2 * _), ← div_eq_iff hn]
  refine laplace_inversion (hd.ofReal.laplaceAt hu ()).integrable ?_ fc.continuousAt
  simp only [e]
  exact g.integrable hc hc'

lemma Input.inverse (H : Input B F) (t : ℝ) :
    (∫ y : ℝ, exp (-I * y * t) * V (evenSignal F) (rail (1/2) y)) =
      2 * π * evenSignal F t := by
  obtain ⟨Q, g⟩ := H.factor
  simpa using invert (even_SD H.decay) g
    (by rw [sub_self]; exact lt_min (by linarith [H.pos]) zero_lt_one) le_rfl t

/-- The reconstruction limit for fixed s, given a `Slice`.
Here we identify the vertical integrals via Fourier inversion. -/
lemma Input.limit (H : Input B F) (d : Slice) :
    Tendsto (fun X : ℝ => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, sample (evenSignal F) n * d.b n)
      atTop (𝓝 (V (evenSignal F) d.s)) := by
  have hu : 1/2 < min B 1 := lt_min H.pos (by norm_num)
  obtain ⟨c, hc', hc⟩ := exists_between (show 1 < 1/2 + min B 1 by linarith)
  have hc : c - 1/2 < min B 1 := by linarith
  obtain ⟨Q, g⟩ := H.factor
  refine g.reconstruction hc hc' d (fun x hx => ?_)
  let t := Real.log x / 2
  have e (y) : V (evenSignal F) (rail c y) * dpow (rail c y) x =
      exp (-c*t) * (exp (-I * y * t) * V (evenSignal F) (rail c y)) := by
    rw [dpow, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      ← ofReal_log hx.le, ← mul_assoc, ← exp_add, mul_comm _ (V ..)]
    congr 2
    unfold t rail; push_cast; ring
  simp only [e]
  rw [integral_const_mul, invert (even_SD H.decay) g hc (by linarith),
    mul_left_comm, ← mul_assoc (exp _), ← exp_add, sample,
    Real.rpow_def_of_pos hx, ofReal_mul, ofReal_exp]
  have : (-(c : ℂ) * t + (c-1/2) * t) = ↑(Real.log x * (-(1/4))) := by
    unfold t; push_cast; ring
  rw [this]

private lemma sample_deriv (hd : SD B h) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sample h)
      (ofReal (x ^ (-(1/4)-1:ℝ) * (-(1/4)*h (Real.log x / 2) + 1/2 * deriv h (Real.log x / 2)))) x := by
  convert! ((Real.hasDerivAt_rpow_const (p := (-(1/4):ℝ)) (.inl hx.ne')).mul
    (((hd.smooth ()).differentiable (by simp) _).hasDerivAt.comp x
      ((Real.hasDerivAt_log hx.ne').div_const 2))).ofReal_comp using 1
  congr 1
  simp only [Function.comp_apply]
  rw [Real.rpow_sub_one hx.ne']
  ring

private lemma SD_bound (hd : SD B h) (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 1 ≤ x →
      ‖ofReal (x ^ r * h (Real.log x / 2))‖ ≤ M * x ^ (r + -B/2) := by
  refine ⟨_, decayNorm_nonneg B 0 (fun _ : Unit => h), fun x hx => ?_⟩
  have xp := zero_lt_one.trans_le hx
  rw [norm_real, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg xp.le r),
    Real.rpow_add xp, mul_left_comm _ (x^r)]
  gcongr
  convert! hd.apply_le () (Real.log x / 2) using 2
  rw [abs_of_nonneg (by have := Real.log_nonneg hx; positivity), Real.rpow_def_of_pos xp]
  congr 1; ring

private lemma test_SD (hd : SD B h) :
    ∃ M : ℝ, Test (sample h) (B/2-1/4) M := by
  have h₁ : SD B (fun x => -(1/4) * h x + 1/2 * deriv h x) :=
    (hd.const_smul (-(1/4):ℝ)).add (hd.deriv.const_smul (1/2:ℝ))
  obtain ⟨M, m, hm⟩ := SD_bound hd (-(1/4))
  obtain ⟨N, n, hn⟩ := SD_bound h₁ (-(1/4)-1)
  refine ⟨M+N, add_nonneg m n,
    fun x hx => (sample_deriv hd (zero_lt_one.trans_le hx)).differentiableAt,
    fun x hx => ?_, fun x hx => ?_⟩
  · have := zero_lt_one.trans_le hx
    rw [show -(B/2-1/4)-1/2 = -(1/4) + -B/2 by ring]
    exact (hm x hx).trans (by gcongr; simp [n])
  · have := zero_lt_one.trans_le hx
    rw [(sample_deriv hd this).deriv, show -(B/2-1/4)-1/2-1 = -(1/4)-1 + -B/2 by ring]
    exact (hn x hx).trans (by gcongr; simp [m])

lemma Input.test (H : Input B F) : ∃ M : ℝ, Test (sample (evenSignal F)) (B/2-1/4) M :=
  test_SD (even_SD H.decay)

lemma Input.hat_at (H : Input B F) (z : ℂ) (hz : |z.re| < B) :
    LaplaceAt (fun x => (evenSignal F x : ℂ)) z :=
  (even_SD H.decay).ofReal.laplaceAt hz ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
