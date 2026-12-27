module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Lines
import Mathlib.Analysis.MellinInversion

/-!
# A positive weight and its expansion over squares

Here we prepare an even Schwartz weight negated by the Fourier transform.
Its dilation sum along squares is an alternating sum of Gaussians.
It is positive (indeed of order at least one up to unit scale), and has
Mellin representation as close to zero as we want. Both features are
important.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
open Filter
open scoped Topology Real Complex ComplexConjugate Classical
open MeasureTheory

def pw (z : ℂ) (x : ℝ) := cexp (z * x)

lemma tab_pw (z : ℂ) (x : ℝ) : Tab (pw z x) (z.re * x) := by
  simpa [pw] using tab_exp (z * x)

lemma pw_add (z : ℂ) (x y : ℝ) : pw z (x+y) = pw z x * pw z y := by
  simp [pw, mul_add, Complex.exp_add]

variable {a : ℝ}

/-- Gamma inversion. -/
lemma gamma_line (ha : 0 < a) (X : ℝ) :
    Line a (fun z => Complex.Gamma z * pw z (-X)) (rexp (-rexp X)) := by
  obtain ⟨C, hc⟩ := gamma_rapid a a ha 2
  have cont : Continuous (fun t => Complex.Gamma (yard a t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (gamma_diff (z := yard a t) (by simpa)).continuousAt.comp (yard_cont a).continuousAt
  constructor
  · refine (line_scan (f := fun z => Complex.Gamma z * pw z (-X)) (C + a * -X)
      (cont.mul (by unfold pw; fun_prop)) ?_).1
    intro z hz
    exact ((hc z hz.ge hz.le).mul (tab_pw ..)).mono (by rw [hz]; linarith)
  have rep (y : ℝ) := Complex.Gamma_eq_integral (s := yard a y) (by simpa)
  rw [← mellinInv_mellin_eq a (fun t => (rexp (-t) : ℂ)) (Real.exp_pos X)]
  · rw [scan, mellinInv, ← Complex.GammaIntegral_eq_mellin, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_comm (1 / _), ← mul_div_assoc, mul_one]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    rw [mul_comm (y : ℂ), ← yard, ← rep, smul_eq_mul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos X).ne'),
      ← Complex.ofReal_log (by positivity), Real.log_exp]
    simp [pw, mul_comm]
  · simpa only [MellinConvergent, smul_eq_mul, mul_comm] using
      Complex.GammaIntegral_convergent (s := ↑a) ha
  · simp only [← Complex.GammaIntegral_eq_mellin, Complex.VerticalIntegrable,
      mul_comm _ Complex.I, ← yard.eq_def, ← rep]
    exact (line_scan C cont (fun z e => hc z e.ge e.le)).1
  · fun_prop

/-! ## Gaussian -/

def G (x : ℝ) := rexp (-(π / 4 * x^2))

def hatG (z : ℂ) := Complex.Gamma z * pw z (-Real.log (π/4))

lemma line_G (ha : 0 < a) (x : ℝ) :
    Line a (fun z => hatG z * pw z (-2*x)) (G (rexp x)) := by
  have h := gamma_line ha (Real.log (π/4) + 2*x)
  rw [Real.exp_add, Real.exp_log (by positivity), show rexp (2*x) = _ from
    (by simpa using Real.exp_nat_mul x 2 : rexp (2*x) = rexp x ^ 2)] at h
  refine h.congr (fun z _ => ?_)
  rw [hatG, mul_assoc, ← pw_add, neg_add, neg_mul]

lemma rapid_G (ha : 0 < a) : ∃ C, ∀ z : ℂ, z.re = a →
    Tab (hatG z) (C - 3 * wind z.im) := by
  obtain ⟨C,h⟩ := gamma_rapid a a ha 3
  exact ⟨C + a * (-Real.log (π/4)), fun z e =>
    ((h z e.ge e.le).mul (tab_pw ..)).mono (by rw [e]; ring_nf; exact le_rfl)⟩

lemma bound_G (ha : 0 < a) : ∃ C, ∀ x, Tab (G (rexp x)) (C - 2*a*x) := by
  obtain ⟨C,h⟩ := rapid_G ha
  exact ⟨C, fun x => (line_G ha x).tab _ (fun z e =>
    ((h z e).mul (tab_pw ..)).mono (by rw [e]; linarith [wind_nonneg z.im]))⟩

def wav (x : ℝ) : ℂ := G x - 2 * G (4*x)

def wave (x : ℝ) := wav (rexp x)

lemma bound_wave : ∃ C, ∀ x, Tab (wave x) (C - 2*x) := by
  obtain ⟨C,h⟩ := bound_G (a := 1) (by norm_num)
  have ht : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 2 + 2 + C, fun x => ?_⟩
  have h' := h (Real.log 4 + x)
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h'
  have ht' : Tab 2 2 := by simpa using tab_self 2
  rw [wave, wav, sub_eq_add_neg]
  exact (((h x).mono (b := 2 + C - 2*x) (by linarith)).add
    ((ht'.mul h').neg.mono (by linarith))).mono (by linarith)

/-! ## Grouping in pairs -/

def gs (x : ℝ) (k : ℕ+) := G (rexp (x + 2*ht k))

def low (n : ℕ) : ℕ+ := ⟨2*n+1,by omega⟩
def high (n : ℕ) : ℕ+ := ⟨2*n+2,by omega⟩

lemma low_inj : Function.Injective low := by
  intro i j h
  have : 2*i+1 = 2*j+1 := PNat.coe_inj.mpr h
  omega

lemma high_inj : Function.Injective high := by
  intro i j h
  have : 2*i+2 = 2*j+2 := PNat.coe_inj.mpr h
  omega

lemma summable_gs (x : ℝ) : Summable (gs x) := by
  obtain ⟨C,h⟩ := bound_G (a := 1) (by norm_num)
  refine ((pays_ht (-4) (by norm_num)).const_add (C-2*x)).exp.of_norm_bounded (fun k => ?_)
  rw [← Complex.norm_real]
  exact ((h _).mono (by linarith)).le

def dye (x : ℝ) := (∑' n, gs x (low n)) - (∑' n, gs x (high n))

lemma dye_pair (x : ℝ) : HasSum (fun n => gs x (low n) - gs x (high n)) (dye x) :=
  ((summable_gs x).comp_injective low_inj).hasSum.sub
    ((summable_gs x).comp_injective high_inj).hasSum

lemma dye_sum (x : ℝ) :
    HasSum (fun k => wave (x + 2*ht k)) (dye x) := by
  let a := ∑' n, gs x (low n)
  let b := ∑' n, gs x (high n)
  have hl : HasSum (fun n => gs x (low n)) a :=
    ((summable_gs x).comp_injective low_inj).hasSum
  have hh : HasSum (fun n => gs x (high n)) b :=
    ((summable_gs x).comp_injective high_inj).hasSum
  have h1 : HasSum (gs x) (a+b) := by
    have bp : Function.Bijective (Sum.elim low high) := by
      constructor
      · rintro (i|i) (j|j) e <;> have := PNat.coe_inj.mpr e <;>
          simp [low,high] at this ⊢ <;> omega
      intro k
      have := k.pos
      by_cases p : k.val % 2 = 1
      · exact ⟨.inl (k.val / 2), PNat.coe_inj.mp (by simp [low]; omega)⟩
      · exact ⟨.inr (k.val / 2 - 1), PNat.coe_inj.mp (by simp [high]; omega)⟩
    exact (Equiv.ofBijective _ bp).hasSum_iff.mp (HasSum.sum hl hh)
  have h2 : HasSum (fun k : ℕ+ => G (4 * rexp (x+2*ht k))) b := by
    apply Equiv.pnatEquivNat.symm.hasSum_iff.mp
    refine hh.congr_fun (fun n => ?_)
    simp only [Function.comp_apply, gs, Equiv.pnatEquivNat_symm_apply,
      two_mul, Real.exp_add, exp_ht]
    congr 1
    simp [high]
    ring
  rw [show dye x = a+b - 2*b from show a-b = _ by ring,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact (Complex.hasSum_ofReal.mpr h1).sub ((Complex.hasSum_ofReal.mpr h2).mul_left _)

lemma gs_formula (x : ℝ) (k : ℕ+) :
    gs x k = rexp (- (π / 4 * (rexp x)^2 * (k : ℝ)^4)) := by
  simp only [gs, G, two_mul, Real.exp_add, exp_ht]
  congr 1; ring

lemma dye_lower (x : ℝ) : G (rexp x) / 8 ≤ dye x := by
  let T := ∑' n, gs x (low n)
  have hs : HasSum (fun n => gs x (low n)) T :=
    ((summable_gs x).comp_injective low_inj).hasSum
  have hs' := (hasSum_nat_add_iff 1 (g := T - G (rexp x))
    (f := fun n => gs x (low n))).mpr (by
      simp [show low 0 = 1 from rfl, gs]
      exact hs)
  rw [show G (rexp x) = T - (T - G (rexp x)) by ring]
  refine hasSum_le ?_ ((hs.sub hs').div_const 8) (dye_pair x)
  intro n
  let e (k : ℕ+) := -(π/4 * (rexp x)^2 * (k : ℝ)^4)
  have h : e (high n) ≤ (7/8 : ℝ) • e (low n) + (1/8 : ℝ) • e (low (n+1)) := by
    unfold e low high
    rw [← sub_nonneg]
    simp
    ring_nf
    positivity
  have h' := (Real.exp_le_exp.mpr h).trans (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _)
    (by norm_num) (by norm_num) (by norm_num))
  simp only [smul_eq_mul, e, ← gs_formula] at h'
  linarith

lemma dye_nonneg (x : ℝ) : 0 ≤ dye x :=
  le_trans (by unfold G; positivity) (dye_lower x)

lemma dye_payment {x : ℝ} (hx : x ≤ 0) : 1 ≤ dye x * rexp 10 := by
  have h : (rexp x) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (by simpa using Real.exp_le_exp.mpr hx)
  have h1 : π/4 * (rexp x)^2 ≤ 1 :=
    _root_.le_trans (_root_.mul_le_of_le_one_left (by positivity) (by linarith [Real.pi_le_four])) h
  apply le_trans _ (mul_le_mul_of_nonneg_right (dye_lower x) (Real.exp_nonneg 10))
  rw [G, div_mul_eq_mul_div, ← Real.exp_add, le_div_iff₀ (by norm_num)]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

/-! ## Mellin of the paired sum -/

def jar (n : ℕ) (z : ℂ) :=
  hatG z * (pw z (-4 * ht (low n)) - pw z (-4 * ht (high n)))

def ink (z : ℂ) := ∑' n, jar n z

private lemma close {z : ℂ} {c : ℝ} (h : Tab z c) (hz : z.re ≤ 0) :
    Tab (1 - cexp z) (2 + c) := by
  rw [Tab, norm_sub_rev]
  apply tab_of_mul
  suffices ‖cexp z - 1‖ ≤ 2 * ‖z‖ from this.trans (by gcongr; exact h)
  by_cases p : ‖z‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le p
  refine (norm_sub_le ..).trans ?_
  rw [Complex.norm_exp, norm_one]
  linarith [Real.exp_le_one_iff.mpr hz]

lemma jar_rapid (ha : 0 < a) :
    ∃ c : ℕ → ℝ, Pays c ∧ ∀ n z, z.re = a → Tab (jar n z) (c n - 2*wind z.im) := by
  obtain ⟨C,h⟩ := rapid_G ha
  refine ⟨_, ((pays_ht (-4*a-1) (by linarith)).comp low low_inj).const_add (C+6+wind a),
    fun n z e => ?_⟩
  have hn : ht (low n) ≤ ht (high n) :=
    ht_mono (show 2*n+1 ≤ 2*n+2 by omega)
  let d := ht (high n) - ht (low n)
  have hd : 0 ≤ d := sub_nonneg.mpr hn
  have ds : d ≤ rexp (-ht (low n)) := by
    have he := Real.add_one_le_exp d
    dsimp [d] at he
    rw [Real.exp_sub, exp_ht, exp_ht] at he
    rw [Real.exp_neg, exp_ht]
    refine (le_sub_iff_add_le.mpr he).trans ?_
    field_simp
    simp [low,high]
    linarith
  have hd' : Tab ((-4*d : ℝ) : ℂ) (4 + -ht (low n)) := by
    apply tab_of_mul
    simpa [abs_of_nonneg hd] using mul_le_mul_of_nonneg_left ds (show (0:ℝ) ≤ 4 by norm_num)
  rw [jar, show -4 * ht (high n) = -4 * ht (low n) + (-4*d) by dsimp [d]; ring, pw_add,
    ← mul_one_sub]
  have re : (z * ↑(-4*d : ℝ)).re ≤ 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, e]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
  exact ((h z e).mul ((tab_pw ..).mul (close ((tab_pylon z).mul hd') re))).mono
    (by rw [e]; linarith)

lemma ink_cont (ha : 0 < a) : Continuous (fun t => ink (yard a t)) := by
  obtain ⟨c,p,h⟩ := jar_rapid ha
  have hc : Continuous (fun t => hatG (yard a t)) := by
    unfold hatG pw
    refine Continuous.mul (continuous_iff_continuousAt.mpr fun t =>
      (gamma_diff (z := yard a t) (by simpa)).continuousAt.comp (yard_cont a).continuousAt)
      (by fun_prop)
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold ink
  refine p.cont (Eventually.of_forall fun u n => ⟨?_, (h _ _ (yard_re ..)).mono ?_⟩)
  · apply Continuous.continuousAt
    unfold jar pw; fun_prop
  · exact sub_le_self _ (mul_nonneg (by norm_num) (wind_nonneg _))

lemma ink_rapid (ha : 0 < a) : ∃ C, ∀ z : ℂ, z.re = a →
    Tab (ink z) (C - 2 * wind z.im) := by
  obtain ⟨c,p,h⟩ := jar_rapid ha
  exact ⟨fee c, fun z e => p.total _ (fun n => (h n z e).mono (by linarith))⟩

lemma dye_line (ha : 0 < a) (x : ℝ) :
    Line a (fun z => ink z * pw z (-2*x)) (dye x) := by
  suffices HasSum (fun n => ((gs x (low n) - gs x (high n) : ℝ) : ℂ))
      (scan a (fun z => ink z * pw z (-2*x))) by
    rw [(Complex.hasSum_ofReal.mpr (dye_pair x)).unique this]
    obtain ⟨C,h⟩ := ink_rapid ha
    exact line_scan (C - 2*a*x) ((ink_cont ha).mul (by unfold pw; fun_prop))
      (fun z e => ((h z e).mul (tab_pw ..)).mono (by rw [e]; linarith))
  obtain ⟨c,p,h⟩ := jar_rapid ha
  refine (p.const_add (a*(-2*x))).scan_sum (u := fun n z => jar n z * pw z (-2*x))
    (fun n => ?_) (fun z e => ?_) (fun n z e =>
      ((h n z e).mul (tab_pw ..)).mono (by rw [e]; linarith))
  · rw [Complex.ofReal_sub, sub_eq_add_neg, ← neg_one_mul (gs x (high n) : ℂ)]
    refine ((line_G ha _).add ((line_G ha _).scale (-1))).congr (fun z _ => ?_)
    rw [jar, mul_assoc, sub_mul, ← pw_add, ← pw_add, mul_sub, neg_one_mul, ← sub_eq_add_neg]
    congr 3 <;> ring
  · exact ((p.const_add (-2*wind z.im)).summable (g := fun n => jar n z)
      (fun n => (h n z e).mono (by linarith))).hasSum.mul_right _

/-! ## Reflection -/

open scoped FourierTransform

lemma fourier_G (y : ℝ) : 𝓕 (fun x => (G x : ℂ)) y = 2 * (G (4*y) : ℂ) := by
  let f (x : ℝ) := cexp (-π * (x:ℂ)^2)
  have ff : 𝓕 f = f := by
    simpa [f] using fourier_gaussian_pi (b := 1) (by simp)
  rw [show (fun x => (G x : ℂ)) = (fun x => f (2⁻¹ * x)) by
    ext1 x; dsimp [G,f]; push_cast; ring_nf]
  rw [fourier_scale f (by norm_num), ff]
  dsimp [G, f]; push_cast; ring_nf

lemma fourier_wav : 𝓕 wav = fun x => -wav x := by
  have gi : Integrable (fun x => (G x : ℂ)) := by
    have : Integrable G := by
      unfold G
      simpa using integrable_exp_neg_mul_sq (show 0 < π/4 by positivity)
    exact this.ofReal
  ext1 y
  have step : 𝓕 wav y = 𝓕 (fun x => (G x : ℂ)) y - 2 * 𝓕 (fun x => (G (4*x) : ℂ)) y := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul, ← integral_sub]
    · simp [wav,two_mul,smul_add,smul_sub]
    · exact (Real.fourierIntegral_convergent_iff _).mpr gi
    · exact ((Real.fourierIntegral_convergent_iff _).mpr (gi.comp_mul_left' (by norm_num))).const_mul _
  rw [step, fourier_scale (fun x => (G x : ℂ)) (by norm_num), fourier_G, fourier_G, wav]
  push_cast
  ring_nf

lemma wav_neg (x : ℝ) : wav (-x) = wav x := by simp [wav, G]

lemma decay_wav : Decay wav := by
  obtain ⟨C,h⟩ := bound_wave
  refine ⟨rexp C, fun x => ?_⟩
  by_cases hx : x = 0
  · simpa [hx] using Real.exp_nonneg C
  specialize h (Real.log |x|)
  have p := abs_pos.mpr hx
  have e : wav |x| = wav x := by
    rcases abs_choice x with e|e
    · rw [e]
    · rw [e, wav_neg]
  rwa [wave, Real.exp_log p, e, Tab, Real.exp_sub,
    two_mul, Real.exp_add, Real.exp_log p, ← sq, sq_abs, le_div_iff₀ (by positivity)] at h

def spin (q : ℕ+) (v : ℝ) := ∑' n : ℕ+, chi q n * wave (ht n - v)

lemma spin_sum (q : ℕ+) (v : ℝ) :
    HasSum (fun n : ℕ+ => chi q n * wave (ht n - v)) (spin q v) := by
  obtain ⟨C,h⟩ := bound_wave
  refine (((pays_ht (-2) (by norm_num)).const_add (C+2*v)).summable (fun n =>
    ((tab_chi ..).mul (h _)).mono (by linarith))).hasSum

variable {q : ℕ+}

lemma spin_twice (ho : Odd q.val) (he : shade q = 1) (hq : q ≠ 1) (v : ℝ) :
    HasSum (fun k : ℤ => wav (k / rexp v) * zchi q k) (2 * spin q v) := by
  let f (k : ℤ) := wav (k / rexp v) * zchi q k
  have h : HasSum (fun n : ℕ => f (↑(n+1 : ℕ))) (spin q v) := by
    refine (Equiv.pnatEquivNat.symm.hasSum_iff.mpr (spin_sum ..)).congr_fun (fun n => ?_)
    simp only [Function.comp_apply, wave, Real.exp_sub, exp_ht, f, zchi_cast,
      Equiv.pnatEquivNat_symm_apply]
    rw [Int.cast_natCast, mul_comm]; rfl
  have zero : f 0 = 0 := by
    have : chi q 0 = 0 := by simp [chi, jacobiSym.eq_zero_iff, q.pos.ne',hq]
    unfold f
    rw [zchi_cast, this, mul_zero]
  have even (k : ℤ) : f (-k) = f k := by
    simp only [f, Int.cast_neg, neg_div, wav_neg, zchi_cast]
    rw [← neg_one_mul k, chi_mul, chi_neg_one ho, he, Int.cast_one, one_mul]
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one (f := f) ?_ (h.congr_fun (fun n => by rw [even]; simp))
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero, add_zero] using
    (hasSum_nat_add_iff (f := fun n => f n) 1).mp h

lemma spin_reflect (ho : Odd q.val) (hs : Squarefree q.val)
    (he : shade q = 1) (hq : q ≠ 1) (v : ℝ) :
    spin q v = -cexp (↑(v - ht q / 2 : ℝ)) * spin q (ht q - v) := by
  have hd : Decay (𝓕 wav) := by
    rw [fourier_wav]
    simpa [Decay] using decay_wav
  have h := poisson (by unfold wav G; fun_prop) decay_wav hd (zchi q) (Real.exp_pos v)
  rw [(spin_twice ho he hq v).tsum_eq, fourier_wav] at h
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [mul_left_comm 2 (-cexp _)]
  refine h.unique (((spin_twice ho he hq _).mul_left _).congr_fun fun k => ?_)
  have e : (k:ℝ) / rexp (ht q - v) = rexp v * k / q := by
    rw [Real.exp_sub, exp_ht, div_div_eq_mul_div, mul_comm (k:ℝ)]
  rw [gauss ho hs, phase, _root_.ite_eq_left he, one_mul, e, Complex.ofReal_exp]
  push_cast
  rw [sub_eq_add_neg (v:ℂ),Complex.exp_add,neg_div]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Loom
