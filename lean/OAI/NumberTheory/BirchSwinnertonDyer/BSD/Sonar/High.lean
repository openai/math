module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Locker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Hull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Radio.Winch
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open Real (exp)
open scoped Topology ComplexConjugate Classical ContDiff

namespace High

/-! ## Shrinking test -/

abbrev Bump := Hull (1/4)

lemma exists_bump : ∃ ψ, Bump ψ ∧ deriv ψ (1/8) = 1 := by
  obtain ⟨f, s, -, d, -, hf⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Icc_mem_nhds (by norm_num : (0:ℝ) < 1/8) (by norm_num : (1:ℝ)/8 < 1/4))
  refine ⟨fun t => (((t-1/8)*f t : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.sub contDiff_const).mul d)
  · refine (closure_mono ?_).trans s
    intro x hx hz
    exact hx (by simp [hz])
  · simpa [hf, -one_div] using (((hasDerivAt_id' ((1:ℝ)/8)).sub_const ((1:ℝ)/8)).mul
      (d.differentiable (by simp) _).hasDerivAt).ofReal_comp.deriv

structure Bound (φ : ℝ → ℂ) (C : ℝ) : Prop where
  pos : 0 < C
  mean_zero (z : ℂ) : z.re ≤ 1 → ‖lap φ z‖ ≤ ‖z‖ * C
  one (z : ℂ) : z.re ≤ 1 → ‖z‖ * ‖lap φ z‖ ≤ C
  two (z : ℂ) : z.re ≤ 1 → ‖z‖ * (‖z‖ * ‖lap φ z‖) ≤ C

lemma chosen : ∃ φ, Bump φ ∧ φ (1/8) = 1 ∧ ∃ C, Bound φ C := by
  obtain ⟨ψ, h, hd⟩ := exists_bump
  obtain ⟨a, ha⟩ := h.block
  obtain ⟨b, hb⟩ := h.diff.diff.block
  obtain ⟨d, hd'⟩ := h.diff.diff.diff.block
  refine ⟨_, h.diff, hd, max (max 1 a) (max b d), by positivity, ?_, ?_, ?_⟩
  · intro z hz
    rw [h.ibp, norm_neg, norm_mul]
    gcongr
    exact (ha z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro z hz
    rw [← norm_mul, ← norm_neg, ← h.diff.ibp]
    exact (hb z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro z hz
    rw [← norm_mul, ← norm_neg (_ * _), ← h.diff.ibp, ← norm_mul, ← norm_neg, ← h.diff.diff.ibp]
    exact (hd' z hz).trans ((le_max_right _ _).trans (le_max_right _ _))

def base (y : ℝ) := y - exp (-y) * (1/8)
def test (φ : ℝ → ℂ) (y t : ℝ) := φ ((t - base y) / exp (-y))
def term (φ : ℝ → ℂ) (y : ℝ) (z : ℂ) : ℂ := exp (y / 2) * lap (test φ y) z

lemma formula (φ : ℝ → ℂ) (y : ℝ) (z : ℂ) :
    ‖term φ y z‖ =
      exp (y/2 + z.re * base y) * (exp (-y) * ‖lap φ (↑(exp (-y)) * z)‖) := by
  let δ := exp (-y)
  have hδ : 0 < δ := Real.exp_pos _
  have hl : lap (test φ y) z = Complex.exp (z * base y) * (δ • lap φ (↑δ * z)) := by
    have h := Measure.integral_comp_mul_left
      (fun t : ℝ => Complex.exp (δ*z*t) * φ t) δ⁻¹
    rw [inv_inv, abs_of_pos hδ] at h
    rw [lap, ← integral_add_right_eq_self _ (base y), lap, ← h, ← integral_const_mul]
    congr 1; funext t
    rw [test, add_sub_cancel_right, div_eq_inv_mul, ← mul_assoc, ← Complex.exp_add]
    have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    congr 2
    push_cast
    field_simp
    ring
  rw [term, hl, norm_mul, norm_mul, Complex.norm_exp, norm_smul, Real.exp_add]
  simp [δ, Complex.norm_exp, ← mul_assoc]

variable {φ : ℝ → ℂ} {C y : ℝ} {z : ℂ}

lemma scale_re (hy : 2 ≤ y) (hz : z.re ≤ 1/2) :
    ((exp (-y) : ℝ) * z : ℂ).re ≤ 1 := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (hz.trans (by norm_num))).trans
    (Real.exp_le_one_iff.mpr (by linarith))

lemma shallow (b : Bound φ C) (hy : 2 ≤ y) (hz : z.re ≤ 1/2) :
    ‖term φ y z‖ ≤ exp (-y) * (‖z‖ * C) := by
  have d : exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb : 0 ≤ base y := by unfold base; linarith
  have hb' : base y ≤ y := by unfold base; linarith [Real.exp_pos (-y)]
  have h := b.mean_zero _ (scale_re hy hz)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rw [formula, ← mul_assoc, ← Real.exp_add]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans ?_
  · nlinarith
  · rw [← mul_assoc]
    exact h

lemma shell_pos (h : 0 < (shell z : ℝ)) : exp (shell z) ≤ ‖z‖ := by
  have hn : 0 < Real.log ‖z‖ := by
    by_contra! hx
    rw [shell, Nat.floor_of_nonpos hx] at h
    simp at h
  rw [shell]
  refine (Real.exp_le_exp.mpr (Nat.floor_le hn.le)).trans ?_
  rw [Real.exp_log]
  exact (norm_nonneg _).lt_of_ne' (by intro e; simp [e] at hn)

/-- Dyadic summation will use the exponential saving in the shell index,
paid for by the strict depth (or beyond height exp(y), also transform decay). -/
lemma deep (b : Bound φ C) (hy : 2 ≤ y) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hz : z.re ≤ -(1/2) - u) :
    ‖z‖ * ‖term φ y z‖ ≤ exp (3 + z.re - u * shell z) * C := by
  have hr := scale_re hy (hz.trans (by linarith))
  let w := (exp (-y) : ℝ) * z
  have hw : ‖w‖ = exp (-y) * ‖z‖ := by
    unfold w
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  let L := ‖w‖ * ‖lap φ w‖
  have f : ‖z‖ * ‖term φ y z‖ = exp (y/2 + z.re * base y) * L := by
    rw [formula, mul_left_comm]
    congr 1
    unfold L
    rw [hw, ← mul_assoc, mul_comm ‖z‖]
  rw [f]
  have hb : y - 1 ≤ base y := by
    unfold base
    linarith [Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)]
  have hx : y / 2 + z.re * base y ≤ 3 + z.re - u * y := by
    nlinarith
  rcases le_total (shell z : ℝ) y with hs|hs
  · exact mul_le_mul_of_nonneg_left (b.one _ hr) (Real.exp_pos _).le |>.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) b.pos.le)
  · have hl : exp (-y + shell z) * L ≤ C :=
      calc
        _ ≤ ‖w‖ * L := by
          rw [hw, Real.exp_add]
          have : 0 ≤ L := by unfold L; positivity
          gcongr
          exact shell_pos (by linarith)
        _ ≤ C := b.two _ hr
    calc
      _ = exp (y/2 + z.re * base y + y - shell z) * (exp (-y + shell z) * L) := by
        rw [← mul_assoc _ _ L, ← Real.exp_add]
        ring_nf
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) b.pos.le)

/-! ## Summing over the marks -/

open Cut

def mask (m : ℂ → ℝ) (z : ℂ) : ℝ := if z.re ≤ 0 then m z else 0

variable {A B : Points ℚ} {m n : ℂ → ℝ} {u : ℝ}

lemma shoal (hA : A.IsAV) (hm : Marks A.euler m) : Shoal (mask m) 2 ∧ Taut (mask m) 2 := by
  have r := radio hA hA.isEuler hm
  have k : Taut (mask m) 2 :=
    r.taut.mono (by intro; unfold mask; split <;> simp [abs_nonneg])
  refine ⟨⟨fun K hK => (r.finite _ hK).subset ?_, ?_, ?_, k.nonneg, k.narrow⟩, k⟩
  · exact fun z hz => ⟨hz.1, fun he => hz.2 (by simp [mask, show m z = 0 from he])⟩
  · exact fun z hz => by_contra fun h => hz (ite_eq_right h)
  · intro z
    simp [mask, marks_conj hA hA.isEuler hm]

def maj (u C : ℝ) (m : ℂ → ℝ) (z : ℂ) : ℝ :=
  weight (mask m) 1 z * exp (-u * shell z) * (exp 3 * C)

lemma maj_sum (hu : 0 < u) (hA : A.IsAV) (hm : Marks A.euler m) :
    Summable (maj u C m) := by
  obtain ⟨S,k⟩ := shoal hA hm
  obtain ⟨d,d0,hd⟩ := S.slab_total (a := 1) k zero_lt_one
  refine Summable.mul_right _ (summable_of_sum_le
    (c := d * ∑' j : ℕ, (j+1 : ℝ)^(1:ℝ) * exp (-u*j))
    (fun z => mul_nonneg weight_nonneg (Real.exp_pos _).le) ?_)
  intro s
  refine group_tsum shell (summable_poly 1 hu) (fun _ => by positivity) d0 ?_
  intro j r hr
  simp only [Real.rpow_one]
  calc
    _ = (∑ z ∈ r, weight (mask m) 1 z) * exp (-u*j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun z hz => by rw [(hr z hz).2])
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hd j r (fun z hz => by rw [← (hr z hz).2]; exact slab_shell _))
        (Real.exp_pos _).le

lemma far (b : Bound φ C) (hy : 2 ≤ y) (hu : 0 < u) (hu' : u ≤ 1)
    (hz : z.re ≤ -(1/2) - u) :
    ‖(m z : ℂ) * term φ y z‖ ≤ maj u C m z := by
  have hneg : z.re < 0 := by linarith
  have nz : z ≠ 0 := by rintro rfl; simp at hneg
  calc
    _ = ‖(m z : ℂ) / z‖ * (‖z‖ * ‖term φ y z‖) := by
      rw [← mul_assoc, ← norm_mul, div_mul_cancel₀ _ nz, norm_mul]
    _ ≤ ‖(m z : ℂ) / z‖ * (exp (3 + z.re - u * shell z) * C) :=
      mul_le_mul_of_nonneg_left (deep b hy hu hu' hz) (norm_nonneg _)
    _ = _ := by
      rw [maj, weight, mask, ite_eq_left hneg.le, one_mul, sub_eq_add_neg, ← neg_mul, Real.exp_add, Real.exp_add]
      ring

def response (φ : ℝ → ℂ) (m n : ℂ → ℝ) (y : ℝ) : ℂ :=
  ∑' z, ((m z : ℂ) - n z) * term φ y z

lemma tends (hA : A.IsAV) (hB : B.IsAV) (hm : Marks A.euler m) (hn : Marks B.euler n)
    (b : Bound φ C) (hu : 0 < u) (hu' : u ≤ 1)
    (hf : {z : ℂ | -(1/2) - u < z.re ∧ m z ≠ n z}.Finite) :
    Tendsto (response φ m n) atTop (𝓝 0) := by
  let E := {z : ℂ | -(1/2) - u < z.re ∧ m z ≠ n z}
  have hr (z : ℂ) (hz : m z ≠ n z) : z.re ≤ 1/2 := by
    by_cases hm0 : m z = 0
    · exact (radio hB hB.isEuler hn).weak_left _ (fun h => hz (hm0.trans h.symm))
    · exact (radio hA hA.isEuler hm).weak_left _ hm0
  have hM : Summable (fun z =>
      if z ∈ E then ‖(m z : ℂ) - n z‖ * (‖z‖ * C) else maj u C m z + maj u C n z) := by
    refine ((maj_sum (C := C) hu hA hm).add (maj_sum (C := C) hu hB hn)).congr_cofinite ?_
    filter_upwards [show Eᶜ ∈ (cofinite : Filter ℂ) from by simpa [E] using hf]
      with z hz using (ite_eq_right hz).symm
  have hc := b.pos
  unfold response
  rw [show (0 : ℂ) = ∑' _ : ℂ, (0:ℂ) by simp]
  refine tendsto_tsum_of_dominated_convergence hM ?_ ?_
  · intro z
    by_cases hz : m z = n z
    · simp [hz]
    have h0 : Tendsto (fun y => term φ y z) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun y => exp (-y) * (‖z‖ * C)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy using shallow b hy (hr z hz)
      · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (‖z‖ * C)
    simpa using h0.const_mul ((m z : ℂ) - n z)
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy z
    split
    · next he =>
        rw [norm_mul]
        gcongr
        exact (shallow b hy (hr z he.2)).trans
          (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith)))
    · next he =>
        by_cases hz : m z = n z
        · rw [hz, sub_self, zero_mul, norm_zero]
          unfold maj weight
          positivity
        have hx : z.re ≤ -(1/2) - u := le_of_not_gt (fun h => he ⟨h, hz⟩)
        rw [sub_mul]
        exact (norm_sub_le ..).trans (add_le_add (far b hy hu hu' hx) (far b hy hu hu' hx))

/-! ## Isolating one prime power -/

abbrev Index := FinitePrime ℚ × ℕ

lemma unique : Function.Injective (size q : Index → ℕ) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ e
  obtain ⟨f, hf⟩ := rational_primes
  obtain ⟨p, rfl⟩ := f.surjective v
  obtain ⟨p', rfl⟩ := f.surjective w
  simp only [size, hf] at e
  have d : p.val ∣ p'.val := p.property.dvd_of_dvd_pow (n := j+1) (by rw [← e]; simp)
  have : p = p' := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property p'.property).mp d)
  subst p'
  rw [Nat.succ.inj ((pow_right_strictMono₀ p.property.one_lt).injective e)]

lemma support (hf : Bump φ) (y : ℝ) :
    tsupport (test φ y) ⊆ Metric.closedBall y (exp (-y)/8) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro t ht
  obtain ⟨l, r⟩ := hf.support (subset_tsupport φ
    (show φ ((t-base y)/exp (-y)) ≠ 0 from ht))
  rw [le_div_iff₀ (Real.exp_pos _), base] at l
  rw [div_le_iff₀ (Real.exp_pos _), base] at r
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith

lemma isolates (hf : Bump φ) (i j : Index) (hne : j ≠ i) :
    test φ (time q i) (time q j) = 0 := by
  let y := time q i
  let t := time q j
  have d : exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((band ℚ).time_pos _).le)
  by_contra hn
  have h := support hf y (subset_tsupport _ hn)
  rw [Metric.mem_closedBall, Real.dist_eq] at h
  change |t-y| ≤ _ at h
  have hlt : |exp t - exp y| < 1 := by
    rw [show exp t = exp (t-y) * exp y by rw [← Real.exp_add, sub_add_cancel],
      ← sub_one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ 2 * (exp (-y) / 8) * exp y := by
        gcongr
        exact (Real.abs_exp_sub_one_le (by linarith)).trans (by gcongr)
      _ < _ := by
        rw [mul_div_assoc', div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel]
        norm_num
  simp only [t, y, (band ℚ).exp_time, abs_lt] at hlt
  have l : size q i < size q j + 1 := by
    exact_mod_cast (show (size q i:ℝ) < size q j + 1 by linarith)
  have r : size q j < size q i + 1 := by
    exact_mod_cast (show (size q j:ℝ) < size q i + 1 by linarith)
  exact hne (unique (by omega))

def trace (A : Points ℚ) (i : Index) : ℂ :=
  tones A.euler i.1 (i.2+1) / Real.sqrt (size q i)

lemma heard (hA : A.IsAV) (hm : Marks A.euler m) (hf : Bump φ) (h0 : φ (1/8) = 1)
    (i : Index) (hi : 2 ≤ time q i) :
    HasSum (fun z => (m z : ℂ) * term φ (time q i) z)
      (-↑(Real.log (q i.1)) * trace A i) := by
  let y := time q i
  have sm : ContDiff ℝ ∞ (test φ y) :=
    hf.smooth.comp (by fun_prop)
  have hc : HasCompactSupport (test φ y) := (isCompact_closedBall ..).of_isClosed_subset
    (isClosed_tsupport _) (support hf y)
  have hs : tsupport (test φ y) ⊆ Ioi 0 := by
    intro t ht
    have h := support hf y ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h
    change 2 ≤ y at hi
    exact (show 0 < t by linarith [Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)])
  have p := (radio hA hA.isEuler hm).pulse _ sm hc hs
  have hpeak : test φ y (time q i) = 1 := by
    rw [test, base, show time q i = y from rfl, sub_sub_cancel,
      mul_div_cancel_left₀ _ (Real.exp_pos _).ne', h0]
  rw [finsum_eq_single _ i (fun j h => by rw [isolates hf _ _ h, mul_zero]), hpeak, mul_one] at p
  have pe := p.mul_left (exp (y/2) : ℂ)
  convert! pe using 1
  · funext z
    rw [term, mul_left_comm]
  · have e : exp (y/2) ^ 2 = size q i := by
      rw [sq, ← Real.exp_add, add_halves]
      exact (band ℚ).exp_time i
    have e' : (exp (y/2) : ℂ)^2 = size q i := by exact_mod_cast e
    have nz : (exp (y/2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    rw [trace, atom, ← e, Real.sqrt_sq (Real.exp_pos _).le, ← e']
    field_simp

lemma fading (hA : A.IsAV) (hB : B.IsAV) (hm : Marks A.euler m) (hn : Marks B.euler n)
    (hu : 0 < u) (hu' : u ≤ 1)
    (hf : {z : ℂ | -(1/2) - u < z.re ∧ m z ≠ n z}.Finite)
    (v : FinitePrime ℚ) :
    Tendsto (fun j => trace A (v, j) - trace B (v, j)) atTop (𝓝 0) := by
  obtain ⟨φ, b, h0, C, c⟩ := chosen
  have hl : 0 < Real.log (q v) := Real.log_pos (by exact_mod_cast (band ℚ).two_le v)
  let d : ℂ := -↑(Real.log (q v))
  have hd : d ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hl.ne')
  have ht : Tendsto (fun j => time q (v, j)) atTop atTop := by
    simp only [time_eq]
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hl
  have h := ((tends hA hB hm hn c hu hu' hf).comp ht).div_const d
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with j hj
  have hs := (heard hA hm b h0 _ hj).sub (heard hB hn b h0 _ hj)
  rw [Function.comp_apply, response]
  simp only [sub_mul]
  rw [hs.tsum_eq, ← mul_sub, mul_div_cancel_left₀ _ hd]

/-! ## Cesàro isolation -/

lemma geom {x : ℂ} (hx : ‖x‖ = 1) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, x^(j+1)) / n) atTop
      (𝓝 (if x = 1 then 1 else 0)) := by
  split
  · next h =>
      subst x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [hn.ne']
  · next h =>
      refine squeeze_zero_norm' (a := fun n : ℕ => 2 / ‖x-1‖ / n) (.of_forall fun n => ?_)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simp only [pow_succ, ← Finset.sum_mul, geom_sum_eq h, norm_div, norm_mul, hx, mul_one,
        Complex.norm_natCast]
      gcongr
      simpa [hx, one_add_one_eq_two] using (norm_sub_le (x^n) (1:ℂ))

lemma counts {z : ℂ} (hz : z ≠ 0) {S : Multiset ℂ}
    (h : ∀ x ∈ S, ‖x‖ = ‖z‖) :
    Tendsto (fun n : ℕ =>
        (∑ j ∈ Finset.range n, (S.map fun x => x^(j+1)).sum / z^(j+1)) / n)
      atTop (𝓝 (S.count z : ℂ)) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    have r : ‖x / z‖ = 1 := by rw [norm_div, h x (by simp), div_self (norm_ne_zero_iff.mpr hz)]
    specialize ih (fun y hy => h _ (by simp [hy]))
    rw [Multiset.count_cons, add_comm _ (if z = x then 1 else 0)]
    simpa only [Multiset.map_cons, Multiset.sum_cons, add_div, Finset.sum_add_distrib,
      Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero,
      div_eq_one_iff_eq hz, div_pow, eq_comm (a := z)] using (geom r).add ih

lemma hear_roots (hA : A.IsAV) (hB : B.IsAV) (v : FinitePrime ℚ)
    (ha : A.Good v) (hb : B.Good v)
    (h : Tendsto (fun j => trace A (v, j) - trace B (v, j)) atTop (𝓝 0)) :
    reciprocalRoots (A.euler v) = reciprocalRoots (B.euler v) := by
  have ra := (hA.counted.shape.pure v ha).2
  have rb := (hB.counted.shape.pure v hb).2
  apply Multiset.ext.mpr
  intro z
  by_cases hz : ‖z‖ = Real.sqrt (q v)
  swap
  · exact (Multiset.count_eq_zero.mpr (fun e => hz (ra _ e))).trans
      (Multiset.count_eq_zero.mpr (fun e => hz (rb _ e))).symm
  have nz : z ≠ 0 := by
    rw [← norm_pos_iff, hz]
    exact Real.sqrt_pos.mpr (by exact_mod_cast (band ℚ).q_pos v)
  let f (A : Points ℚ) (j : ℕ) := tones A.euler v (j+1) / z^(j+1)
  have hf : Tendsto (fun j => f A j - f B j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    refine h.congr (fun j => ?_)
    simp only [trace, f, ← sub_div, norm_div, norm_pow, hz, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), sqrt_size]
  have tc : Tendsto (fun n : ℕ =>
      ((∑ j ∈ Finset.range n, f A j) / n) - ((∑ j ∈ Finset.range n, f B j) / n))
      atTop (𝓝 0) := by
    refine hf.cesaro_smul.congr (fun n => ?_)
    rw [← sub_div, Finset.sum_sub_distrib, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_inv_mul]
  have ca := counts nz (fun x e => (ra x e).trans hz.symm)
  have cb := counts nz (fun x e => (rb x e).trans hz.symm)
  exact_mod_cast sub_eq_zero.mp (tendsto_nhds_unique (ca.sub cb) tc)

end High

variable {A B : Points ℚ} {m n : ℂ → ℝ}

public theorem echo_high (hA : A.IsAV) (hB : B.IsAV)
    (hm : Marks A.euler m) (hn : Marks B.euler n) {ε H : ℝ} (he : 0 < ε)
    (h : ∀ z : ℂ, H < z.im → -(1/2) - ε < z.re → m z = n z) :
    A.Isogenous B := by
  let u := min 1 ε
  have hu : u ≤ ε := min_le_right _ _
  have hu' : u ≤ 1 := min_le_left _ _
  have ra := radio hA hA.isEuler hm
  have rb := radio hB hB.isEuler hn
  have hf : {z : ℂ | -(1/2) - u < z.re ∧ m z ≠ n z}.Finite := by
    have k := isCompact_closedBall (0:ℂ) (2+H)
    refine ((ra.finite _ k).union (rb.finite _ k)).subset ?_
    rintro z ⟨hz, hd⟩
    have hez : -(1/2) - ε < z.re := by linarith
    have hi : |z.im| ≤ H := by
      apply abs_le'.mpr
      constructor
      · exact le_of_not_gt (fun hh => hd (h z hh hez))
      · apply le_of_not_gt
        intro hh
        apply hd
        rw [← marks_conj hA hA.isEuler hm, ← marks_conj hB hB.isEuler hn]
        exact h _ hh hez
    have hb (h : z.re ≤ 1/2) : z ∈ Metric.closedBall (0:ℂ) (2+H) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans
        (add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hi)
    by_cases hx : m z = 0
    · have hy : n z ≠ 0 := fun e => hd (hx.trans e.symm)
      exact .inr ⟨hb (rb.weak_left _ hy), hy⟩
    · exact .inl ⟨hb (ra.weak_left _ hx), hx⟩
  apply Trace.Moment.isogenous_Q A B hA hB
  filter_upwards [hA.counted.good, hB.counted.good] with v ha hb
  have hfad := High.fading hA hB hm hn (lt_min zero_lt_one he) hu' hf v
  unfold tones jet
  rw [High.hear_roots hA hB v ha hb hfad]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
