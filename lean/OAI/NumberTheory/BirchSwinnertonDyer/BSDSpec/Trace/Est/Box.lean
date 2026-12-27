module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Trigger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est.Shares
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Matrix

/-!
# A frequency band and its statistics

The spread in the target estimate leads to the multiplicative "tax" T in
front of the band's L² norm. Here we also set up the law for the scaled
frequency ξ/(sign * Y), to apply the wage argument in `Shares`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open scoped ComplexConjugate

structure Smooth where
  fn : ℝ → ℂ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn

instance : CoeFun Smooth (fun _ => ℝ → ℂ) := ⟨Smooth.fn⟩

def Smooth.diff (f : Smooth) : Smooth where
  fn := deriv f
  smooth := (contDiff_infty_iff_deriv.mp f.smooth).2
  compact := f.compact.deriv

structure Box where
  X : ℝ
  Y : ℝ
  I : Set ℝ
  hx : 2 ≤ X
  hy : 1 ≤ Y
  zone : Zone Y I

namespace Box
variable (p : Box)

lemma xpos : 0 < p.X := by linarith [p.hx]

lemma ypos : 0 < p.Y := zero_lt_one.trans_le p.hy

abbrev μ : Measure ℝ := volume.restrict p.I

lemma mem {g : ℝ → ℂ} (hg : Continuous g) : MemLp g 2 p.μ :=
  continuous_mem2 hg p.zone.compact

lemma int {g : ℝ → ℝ} (hg : Continuous g) : Integrable g p.μ :=
  hg.continuousOn.integrableOn_compact p.zone.compact

/-- Oriented frequency scale. -/
def z : ℝ := by
  classical
  exact if p.I = Set.Icc p.Y (2*p.Y) then p.Y else -p.Y

lemma abs_z : |p.z| = p.Y := by
  unfold z
  split <;> simp [abs_of_pos p.ypos]

lemma zne : p.z ≠ 0 :=
  abs_pos.mp (p.abs_z.symm ▸ p.ypos)

lemma region (hp : 1 < p.Y) {ξ : ℝ} (hξ : ξ ∈ p.I) : ξ / p.z ∈ Set.Icc 1 2 := by
  unfold z
  split
  · rename_i h; rw [h] at hξ
    simpa [Set.mem_Icc, le_div_iff₀ p.ypos, div_le_iff₀ p.ypos] using hξ
  · rename_i h
    rw [((p.zone.resolve_left h).resolve_right (fun he => hp.ne' he.1))] at hξ
    have lo := hξ.1; have hi := hξ.2
    rw [div_neg, ← neg_div, Set.mem_Icc, le_div_iff₀ p.ypos, div_le_iff₀ p.ypos]
    constructor <;> linarith

variable (D : Data) (f : Smooth)

def wave := F D.c 0 0 p.X f

lemma cont : Continuous (p.wave D f) :=
  F_continuous _ _ _ p.xpos f.smooth.continuous f.compact

def M : ℝ := l2 (p.wave D f) p.μ

lemma M_nonneg : 0 ≤ p.M D f := l2_nonneg

def avg := center (p.wave D f) p.I
def dev := spread (p.wave D f) p.I
def δ := p.dev D f / p.Y

def tax := √(1 + p.dev D f / H p.Y (maxBeta D.Z))

def load := p.tax D f * p.M D f

lemma dev_nonneg : 0 ≤ p.dev D f :=
  div_nonneg (sqrt_nonneg _) (p.M_nonneg D f)

lemma M_sq : p.M D f ^ 2 = ∫ ξ, ‖p.wave D f ξ‖ ^ 2 ∂p.μ := l2_sq _ _

def mom (g : ℝ → ℝ) : ℝ := ∫ ξ, g ξ * ‖p.wave D f ξ‖ ^ 2 ∂p.μ

lemma int_mom {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun ξ => g ξ * ‖p.wave D f ξ‖ ^ 2) p.μ :=
  p.int (hg.mul ((p.cont D f).norm.pow _))

private lemma mom_mono {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (le : ∀ ξ ∈ p.I, g ξ ≤ h ξ) :
    p.mom D f g ≤ p.mom D f h := by
  apply integral_mono_ae (p.int_mom D f hg) (p.int_mom D f hh)
  filter_upwards [ae_restrict_mem p.zone.meas] with ξ hξ using
    mul_le_mul_of_nonneg_right (le ξ hξ) (sq_nonneg _)

private lemma mom_const (c : ℝ) :
    p.mom D f (fun _ => c) = c * p.M D f ^ 2 := by rw [mom, M_sq, integral_const_mul]

lemma avg_le : |p.avg D f| ≤ 2*p.Y := by
  change |p.mom D f id / p.M D f ^ 2| ≤ _
  by_cases h : p.M D f = 0
  · have := p.ypos
    rw [h, zero_pow (by decide), div_zero, abs_zero]; positivity
  rw [abs_div, abs_of_nonneg (sq_nonneg (p.M D f)), div_le_iff₀ (by positivity), abs_le]
  constructor
  · rw [← neg_mul, ← mom_const]
    exact p.mom_mono D f continuous_const continuous_id fun _ hξ =>
      (abs_le.mp (p.zone.abs_le hξ)).1
  · rw [← mom_const]
    exact p.mom_mono D f continuous_id continuous_const fun _ hξ =>
      (abs_le.mp (p.zone.abs_le hξ)).2

private lemma dev_pair :
    p.dev D f ≤ 4*p.Y ∧
    p.mom D f (fun ξ => (ξ - p.avg D f)^2) = p.dev D f ^ 2 * p.M D f ^ 2 := by
  let q := p.mom D f (fun ξ => (ξ - p.avg D f)^2)
  have hq : 0 ≤ q := integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h : q ≤ (4*p.Y)^2 * p.M D f ^ 2 := by
    rw [← mom_const]
    apply p.mom_mono D f (by fun_prop) continuous_const
    intro ξ hξ
    rw [← sq_abs (ξ-_)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) _
    linarith [p.avg_le D f, p.zone.abs_le hξ]
  change √q / p.M D f ≤ _ ∧ q = (√q / p.M D f) ^ 2 * _
  have hy := p.ypos
  rcases (p.M_nonneg D f).eq_or_lt with h0|hp
  · rw [← h0, zero_pow (by decide), mul_zero] at h
    rw [← h0, zero_pow (by decide), mul_zero, div_zero]
    exact ⟨by positivity, h.antisymm hq⟩
  rw [div_le_iff₀ hp, sqrt_le_iff, mul_pow, div_pow, sq_sqrt hq,
    div_mul_cancel₀ _ (by positivity)]
  exact ⟨⟨by positivity,h⟩,rfl⟩

lemma var_integral :
    ∫ ξ, ‖p.wave D f ξ‖ ^ 2 * (ξ - p.avg D f)^2 ∂p.μ =
      p.dev D f ^ 2 * p.M D f ^ 2 := by
  simp_rw [mul_comm (‖_‖ ^ 2)]
  exact (p.dev_pair D f).2

lemma tax_lb : 1 ≤ p.tax D f := by
  exact one_le_sqrt.mpr (le_add_of_nonneg_right (div_nonneg (p.dev_nonneg D f)
    (rpow_nonneg p.ypos.le _)))

lemma M_load : p.M D f ≤ p.load D f :=
  le_mul_of_one_le_left (p.M_nonneg D f) (p.tax_lb D f)

lemma tax_sq : p.tax D f ^ 2 = 1 + p.Y ^ maxBeta D.Z * p.δ D f := by
  have := p.dev_nonneg D f
  have := p.ypos
  rw [tax, H, sq_sqrt (by positivity), δ, rpow_sub p.ypos, rpow_one]
  field_simp

lemma tax_ub : p.tax D f ≤ 3 * p.Y ^ (maxBeta D.Z / 2) := by
  have := p.ypos
  apply le_of_sq_le_sq _ (by positivity)
  rw [tax_sq, mul_pow, ← rpow_mul_natCast p.ypos.le,
    Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]
  have h : 1 ≤ p.Y ^ maxBeta D.Z := one_le_rpow p.hy (by
    have := D.Z_nonneg; unfold maxBeta; positivity)
  have : p.δ D f ≤ 4 := (div_le_iff₀ p.ypos).mpr (p.dev_pair D f).1
  linarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans h)]

def E : Expectation where
  toFun u := p.mom D f (fun ξ => u (ξ / p.z)) / p.M D f ^ 2
  map_add' u v := by
    simp only [mom, ContinuousMap.add_apply, add_mul]
    rw [integral_add, add_div] <;> exact p.int_mom D f (by fun_prop)
  map_smul' c u := by
    simp only [mom, ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, mul_div_assoc]

lemma E_one (hm : 0 < p.M D f) : p.E D f 1 = 1 := by
  change p.mom D f (fun _ => 1) / _ = _
  rw [mom_const, one_mul, div_self (by positivity)]

lemma law (hp : 1 < p.Y) (hm : 0 < p.M D f) : Law (p.E D f) where
  one := p.E_one D f hm
  mono {u v} h := div_le_div_of_nonneg_right
    (p.mom_mono D f (by fun_prop) (by fun_prop) fun _ hξ => h _ (p.region hp hξ))
    (sq_nonneg _)

lemma mean : p.E D f Law.X = p.avg D f / p.z := by
  change (∫ ξ, (ξ / p.z) * ‖p.wave D f ξ‖ ^ 2 ∂p.μ) / _ =
    (∫ ξ, ξ * ‖p.wave D f ξ‖ ^ 2 ∂p.μ) / p.M D f ^ 2 / _
  simp_rw [div_mul_eq_mul_div, integral_div]
  ring

lemma variance (hm : 0 < p.M D f) : Law.var (p.E D f) = p.δ D f ^ 2 := by
  rw [Law.var, mean]
  simp only [E, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.pow_apply, Law.dev_apply]
  rw [mom]
  simp_rw [← sub_div, div_pow, div_mul_eq_mul_div, integral_div]
  rw [← mom, (p.dev_pair D f).2, ← sq_abs p.z, p.abs_z, δ, div_pow]
  rw [div_right_comm, mul_div_cancel_right₀ _ (by positivity)]

variable (u : C(ℝ, ℝ))

/-- Coefficient for the dual test function. -/
def kern (ξ : ℝ) : ℂ := u (ξ / p.z) * conj (p.wave D f ξ) / p.M D f

lemma kern_cont : Continuous (p.kern D f u) := by
  have := p.cont D f
  unfold kern; fun_prop

lemma kern_l2_sq : l2 (p.kern D f u) p.μ ^ 2 = p.E D f (u ^ 2) := by
  rw [l2_sq]
  simp_rw [kern, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
    div_pow, mul_pow, sq_abs, integral_div]
  rfl

lemma kern_bound (hu : p.E D f (u ^ 2) ≤ 2) : l2 (p.kern D f u) p.μ ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [kern_l2_sq]
  exact hu.trans (by norm_num)

def lead (g : ℝ → ℂ) (j : ℕ) : ℂ :=
  ∫ ξ, (g ξ * (-Complex.I * ξ)^j) * p.wave D f ξ ∂p.μ

lemma lead_kern (_hm : 0 < p.M D f) (j : ℕ) :
    p.lead D f (p.kern D f u) j =
      (-Complex.I) ^ j * ↑(p.z ^ j * p.M D f * (p.E D f (Law.X ^ j * u))) := by
  let b := (-Complex.I) ^ j * (p.z : ℂ) ^ j / p.M D f
  let g (ξ : ℝ) := (ξ/p.z)^j * u (ξ/p.z) * ‖p.wave D f ξ‖ ^ 2
  calc
    _ = ∫ ξ, b * (g ξ : ℂ) ∂p.μ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [kern, b, g]
      push_cast
      rw [← Complex.conj_mul', div_pow]
      have : (p.z : ℂ) ≠ 0 := by exact_mod_cast p.zne
      rw [mul_pow]
      field_simp
    _ = _ := by
      rw [integral_const_mul, integral_complex_ofReal]
      have : p.E D f (Law.X ^ j * u) = (∫ ξ, g ξ ∂p.μ) / (p.M D f)^2 := rfl
      rw [this]
      unfold b
      push_cast
      field_simp

variable {g : ℝ → ℂ}

/-- Response in degree j. -/
def out (g : ℝ → ℂ) (j : ℕ) := tilt D.c p.X (packet f p.I g) j

lemma out_zero (hg : Continuous g) : p.out D f g 0 = p.lead D f g 0 := by
  rw [out, tilt, iteratedDeriv_zero, ← L_zero _ 0]
  rw [L_packet _ _ _ p.xpos f.smooth.continuous f.compact p.zone.compact hg]
  simp [lead, wave]

lemma lead_bound (hg : Continuous g) : ‖p.lead D f g 0‖ ≤ p.M D f * l2 g p.μ := by
  simp only [lead, pow_zero, mul_one]
  rw [mul_comm]
  exact l2_cs_int (p.mem hg) (p.mem (p.cont D f))

/-- Differentiation hitting the inner phase. -/
def hit (g : ℝ → ℂ) (ξ : ℝ) := g ξ * (-Complex.I * ξ)

lemma hit_cont (hg : Continuous g) : Continuous (hit g) := by unfold hit; fun_prop

lemma hit_le (hg : Continuous g) : l2 (hit g) p.μ ≤ 2 * (p.Y * l2 g p.μ) := by
  have := p.ypos
  rw [← mul_assoc]
  refine l2_le_mul (by positivity) (p.mem hg) ?_
  filter_upwards [ae_restrict_mem p.zone.meas] with ξ hξ
  simpa [hit, mul_comm] using mul_le_mul_of_nonneg_right (p.zone.abs_le hξ) (norm_nonneg (g ξ))

lemma lead_succ (j : ℕ) : p.lead D f g (j+1) = p.lead D f (hit g) j := by
  simp [lead, hit, pow_succ', mul_assoc]

private lemma tilt_add {ψ φ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ) (j : ℕ) :
    tilt D.c p.X (ψ + φ) j = tilt D.c p.X ψ j + tilt D.c p.X φ j := by
  have hk := IsCompact.union hcψ hcφ
  have a := (subset_tsupport ψ).trans (Set.subset_union_left (t := tsupport φ))
  have b := (subset_tsupport φ).trans (Set.subset_union_right (s := tsupport ψ))
  have h : Function.support (ψ + φ) ⊆ _ := Function.support_add ψ φ |>.trans (Set.union_subset a b)
  unfold tilt
  rw [test_sum _ p.xpos hk (supp_D hk h j),
      test_sum _ p.xpos hk (supp_D hk a j),
      test_sum _ p.xpos hk (supp_D hk b j), ← Finset.sum_add_distrib]
  have hj : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [iteratedDeriv_add (hψ.of_le hj).contDiffAt (hφ.of_le hj).contDiffAt, mul_add]

lemma out_succ (hg : Continuous g) (j : ℕ) :
    p.out D f g (j+1) = p.out D f.diff g j + p.out D f (hit g) j := by
  rw [out, tilt, iteratedDeriv_succ', deriv_packet (f.smooth.differentiable (by simp))
    p.zone.compact hg]
  exact p.tilt_add D (packet_contDiff f.diff.smooth p.zone.compact hg)
    (packet_contDiff f.smooth p.zone.compact (hit_cont hg))
    (packet_compact f.diff.compact) (packet_compact f.compact) j

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Est
