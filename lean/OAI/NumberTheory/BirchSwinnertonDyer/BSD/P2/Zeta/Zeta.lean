module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Riemann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Zeta

open MeasureTheory Common P1 Synthetic
open scoped ContDiff
/-- A smooth, compactly supported signal. -/
structure Pulse where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

instance : CoeFun Pulse (fun _ => ℝ → ℝ) := ⟨Pulse.f⟩

variable (p : Pulse)

/-- Laplace transform. -/
def P (s : ℂ) := ∫ t : ℝ, Complex.exp (s * t) * p t

def p0 := ∫ t, p t
def p1 := ∫ t, Real.exp t * p t

lemma integrable_P (s : ℂ) : Integrable (fun t : ℝ => Complex.exp (s * t) * p t) := by
  have := p.smooth.continuous
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact (p.compact.comp_left Complex.ofReal_zero).mul_left

lemma P_zero : P p 0 = p0 p := by simp [P,p0,integral_complex_ofReal]
lemma P_one : P p 1 = p1 p := by simp only [P,p1, ← integral_complex_ofReal]; simp

def seam : Seam :=
  .ofCompact (fun z => p z.t)
    ⟨Classical.ofNonempty, fun _ _ h => by
      have := congrArg TimeType.t h; exact congrArg p this⟩
    (fun _ => p.smooth)
    (let ⟨R,h⟩ := p.compact.isBounded.exists_norm_le
     ⟨R,fun z hz => h z.t (subset_tsupport _ hz)⟩)

/-- The indicated divisor. -/
def D (a b : ℝ) : Divisor Bool :=
  ⟨(fun | false => a • Pole.H | true => b • Pole.H), .pair false true (-seam p)⟩

lemma compact : (seam p).Compact := Seam.compact_ofCompact ..

lemma effective (h : ∀ t, 0 ≤ p t) : 0 ≤ seam p := fun _ => h _

lemma D_seam (a b) : (D p a b).seam false true = -seam p :=
  SeamTuple.pair_left (by decide) _

lemma seam_μ : (seam p).mu = p0 p :=
  Profile.integral_comp_of_mp TimeType.measurePreserving_t
    p.smooth.continuous.aestronglyMeasurable

lemma seam_ν : (seam p).nu = p1 p :=
  Profile.integral_comp_of_mp TimeType.measurePreserving_t
    (Real.continuous_exp.mul p.smooth.continuous).aestronglyMeasurable

lemma D_width0 (a b) : (D p a b).width false = a - p0 p := by
  simp [D, Twist.width, Seam.mass_eq, seam_μ, sub_eq_add_neg]
lemma D_width1 (a b) : (D p a b).width true = b - p1 p := by
  simp [D, Twist.width, Seam.mass_rev, seam_ν, sub_eq_add_neg]

lemma D_energy (a b) : ((D p a b).seam false true).energy = (seam p).energy := by
  rw [D_seam, Seam.toProfile_neg, Profile.energy_neg]

/-! ## Spectral terms -/

open scoped Matrix.Norms.Frobenius

local notation "G" => Gal(ℚ/ℚ)
local notation "T" => (1 : Irr G)

private lemma trivial_char (r : Irr G) : r = T := by
  by_contra h
  have := Irr.orthogonality r T
  rw [Fintype.sum_subsingleton _ 1] at this
  simp [h,r.d_pos.ne'] at this

private lemma fourier (c : ℂ) : ‖(T).fourier (fun _ => c)‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [Irr.fourier_apply]
  rw [Fintype.sum_subsingleton _ 1, Nat.card_unique]
  rw [Nat.cast_one, inv_one, one_smul, inv_one, map_one, norm_smul, mul_pow,
    norm_sq_of_unitary 1 (by simp)]
  simp

theorem zero_sum :
    HasSum (fun s : Riemann.zeros => Riemann.multiplicity s * ‖P p s‖ ^ 2)
      (2 * (seam p).energy) := by
  let j : ℚ →ₐ[ℚ] Qbar := IsAlgClosed.lift
  have ⟨formula, summable, _⟩ := (seam p).energy_formula j (fun _ => p.f) (fun _ => rfl)
  have : Subsingleton (Irr G) :=
    ⟨fun r s => (trivial_char r).trans (trivial_char s).symm⟩
  rw [formula, Fintype.sum_subsingleton _ T, mul_div_cancel₀ _ (by norm_num)]
  apply (Riemann.sum (fun s => ‖P p s‖ ^ 2) _).mpr
  apply (summable T).hasSum.congr_fun
  intro y
  rw [Seam.energyTerm, fourier]
  rfl

/-! ## Two-factor arithmetic Riemann–Roch -/

open _root_.CategoryTheory CategoryTheory SharedCat
variable {C : Type*} [Category* C] [Abelian C] [Length C] [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} (S : System W 1 Bool)

theorem two_factor_intro (a b : ℝ) :
    euler S.R (D p a b) = (a - p0 p) * (b - p1 p)
      - (∑' s : Riemann.zeros, Riemann.multiplicity s * ‖P p s‖ ^ 2) / 2 := by
  rw [(zero_sum p).tsum_eq, S.stat_one.pair_euler (.refl Bool)]
  simp only [Equiv.refl_apply, D_width0, D_width1, D_energy]
  ring

theorem inDegree (b : ℝ) :
    InDegree S.R (D p (p0 p) b) 1
      ((∑' s : Riemann.zeros, Riemann.multiplicity s * ‖P p s‖ ^ 2) / 2) := by
  rw [(zero_sum p).tsum_eq, mul_div_cancel_left₀ _ (by norm_num)]
  simpa [D_width0, D_energy] using
    S.stat_one.pair_mixed (.refl Bool) (D := D p (p0 p) b) (by simp [D_width0])

lemma hasSum_length (b : ℝ) :
    HasSum (fun s : Riemann.zeros => (Riemann.multiplicity s * ‖P p s‖ ^ 2) / 2)
      (S.length (D p (p0 p) b) 1) := by
  rw [System.length, (inDegree p S b).len]
  exact (zero_sum p).summable.hasSum.div_const _

/-! ## Recovering frequencies -/

variable (u : ℝ)

def echo : Pulse where
  f t := p t + Real.exp (-u/2) * p (t-u)
  smooth := by have := p.smooth; fun_prop
  compact := p.compact.add (p.compact.comp_homeomorph (.subRight u)).mul_left

lemma P_echo (s : ℂ) :
    P (echo p u) s = (1 + Complex.exp ((s - 1/2) * u)) * P p s := by
  let f (t : ℝ) := Complex.exp (s * t) * p t
  have hf : Integrable f := integrable_P p s
  have h (t : ℝ) : Complex.exp (s * t) * echo p u t =
      f t + Complex.exp ((s - 1/2) * u) * f (t-u) := by
    dsimp [f, echo]
    push_cast
    rw [mul_add, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    ring_nf
  simp only [P,h]
  rw [integral_add hf ((hf.comp_sub_right u).const_mul _), integral_const_mul,
    integral_sub_right_eq_self, add_mul, one_mul]

lemma P_echo_sq (s : Riemann.zeros) :
    ‖P (echo p u) s‖ ^ 2 = (2 * (1 + Real.cos (u * s.val.im))) * ‖P p s‖ ^ 2 := by
  have hz : (s.val - 1/2) * u = ((u * s.val.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Riemann.real_part, mul_comm]
  rw [P_echo, hz, norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_add, map_one,
    ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.conj_re,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- The frequencies in the first cohomology lengths. -/
theorem echo_length (b : ℝ) :
    HasSum (fun s : Riemann.zeros =>
      Riemann.multiplicity s * ‖P p s‖ ^ 2 * (1 + Real.cos (u * s.val.im)))
      (S.length (D (echo p u) (p0 (echo p u)) b) 1) :=
  (hasSum_length _ S b).congr_fun fun s => by rw [P_echo_sq]; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Zeta
