module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
An odd sigma function on the square lattice, via a theta product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green

open Function Filter Topology Asymptotics
open scoped ComplexConjugate Real
local notation "ii" => Complex.I

namespace Square

def tau : ℂ := 2 * π * ii
def e (z : ℂ) : ℂ := Complex.exp (tau * z)
def q := e ii

def P (z : ℂ) : ℂ := ∏' n : ℕ, (1 - q^n * z)

lemma e_add (z w : ℂ) : e (z + w) = e z * e w := by
  simp [e, mul_add, Complex.exp_add]

lemma e_ne (z : ℂ) : e z ≠ 0 := Complex.exp_ne_zero _

lemma e_neg (z : ℂ) : e (-z) = (e z)⁻¹ := by simp [e, Complex.exp_neg]

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_one : e 1 = 1 := by simp [e, tau]

lemma tau_ne : tau ≠ 0 := by simp [tau, Real.pi_ne_zero]

lemma norm_q : ‖q‖ < 1 := by
  simp [q, e, tau, Complex.norm_exp, Real.pi_pos]

lemma geom (C : ℝ) : Summable (fun n : ℕ => ‖q‖^n * C) :=
  (summable_geometric_of_lt_one (norm_nonneg _) norm_q).mul_right _

lemma P_full : HasProdLocallyUniformlyOn (fun n : ℕ => fun z => 1 - q^n * z) P Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ h
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn (f := id) continuousOn_id
  apply Summable.hasProdUniformlyOn_one_add (f := fun n z => -(q^n * z)) h (geom C)
  · exact Eventually.of_forall (fun i x hx => by
      simpa using mul_le_mul_of_nonneg_left (hC x hx) (show 0 ≤ ‖q‖^i by positivity))
  · fun_prop

@[local fun_prop] lemma diff_P : Differentiable ℂ P := by
  rw [← differentiableOn_univ]
  apply TendstoLocallyUniformlyOn.differentiableOn P_full _ isOpen_univ
  filter_upwards with S
  fun_prop

lemma P_head (z : ℂ) : P z = (1 - z) * P (q * z) := by
  rw [P, tprod_eq_zero_mul']
  · simp only [P, pow_succ, mul_assoc, pow_zero, one_mul]
  · simpa only [pow_succ, mul_assoc] using
      (P_full.hasProd (Set.mem_univ (q*z))).multipliable

lemma P_ne (z : ℂ) (hz : ∀ n : ℕ, q^n * z ≠ 1) : P z ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun n => -(q^n*z))
  · exact fun n => sub_ne_zero.mpr (hz n).symm
  · simpa using geom ‖z‖

def gaussian (z : ℂ) := π * (z^2/2 - ii*z)
def raw (z : ℂ) := Complex.exp (gaussian z) * P (e z) * P (q * e (-z))

lemma raw_neg (z : ℂ) : raw (-z) = -raw z := by
  rw [raw, raw, P_head (e (-z)), P_head (e z), neg_neg,
    show gaussian (-z) = gaussian z + tau*z by unfold gaussian tau; ring,
    Complex.exp_add, ← e, e_neg]
  field_simp [e_ne]
  ring

@[local fun_prop] lemma diff_raw : Differentiable ℂ raw := by
  unfold raw gaussian e
  fun_prop

def c := -tau * (P q)^2

lemma c_ne : c ≠ 0 := by
  refine mul_ne_zero (neg_ne_zero.mpr tau_ne) (pow_ne_zero _ (P_ne _ fun n hn => ?_))
  have := congrArg norm hn
  rw [← pow_succ, norm_pow, norm_one] at this
  exact (pow_lt_one₀ (norm_nonneg _) norm_q (by omega : n+1 ≠ 0)).ne this

lemma raw_deriv : HasDerivAt raw c 0 := by
  let a (z : ℂ) := Complex.exp (gaussian z) * P (q * e z) * P (q * e (-z))
  have ha : DifferentiableAt ℂ a 0 := by unfold a gaussian e; fun_prop
  have he : HasDerivAt e tau 0 := by simpa using! ((hasDerivAt_id' (0:ℂ)).const_mul tau).cexp
  have h : raw = fun z => (1 - e z) * a z := by
    funext z; rw [raw, P_head (e z)]; unfold a; ring
  rw [h]
  simpa [e_zero, a, gaussian, c, pow_two] using! (he.const_sub 1).mul ha.hasDerivAt

lemma raw_zero : raw 0 = 0 := by rw [raw, e_zero, P_head 1]; simp

lemma raw_one (z : ℂ) :
    raw (z + 1) = -Complex.exp (π * (z + 1/2)) * raw z := by
  rw [raw, raw, e_neg (z+1), e_add, e_one, e_neg z, mul_one,
    show gaussian (z+1) = -(π * ii) + (π * (z+1/2) + gaussian z) by unfold gaussian; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_add]
  ring

lemma raw_i (z : ℂ) :
    raw (z + ii) = -Complex.exp (π * (-ii*z + 1/2)) * raw z := by
  have e1 : e (z+ii) = q * e z := by rw [e_add, q, mul_comm]
  have e2 : q * e (-(z+ii)) = e (-z) := by
    rw [q, ← e_add, show ii + -(z+ii) = -z by ring]
  have dr : gaussian (z+ii) =
      π * (-ii*z + 1/2) + gaussian z + tau*z := by
    unfold gaussian tau
    linear_combination -(π:ℂ)/2 * Complex.I_sq
  rw [raw, raw, e2, e1, P_head (e (-z)), P_head (e z), dr, Complex.exp_add,
    ← e, Complex.exp_add, e_neg]
  field_simp [e_ne]
  ring

lemma p_bad {z : ℂ} (h : P (e z) = 0) :
    ∃ m n : ℤ, z = m + n * ii := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q^n * e z = 1 :=
    not_forall_not.mp fun k => P_ne _ k h
  rw [q, e, e, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_one_iff] at hn
  obtain ⟨m, hm⟩ := hn
  refine ⟨m, -(n:ℤ), mul_left_cancel₀ tau_ne ?_⟩
  push_cast
  unfold tau at *
  linear_combination hm

lemma raw_bad {z : ℂ} (h : raw z = 0) :
    ∃ m n : ℤ, z = m + n * ii := by
  rw [raw, mul_assoc, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), mul_eq_zero] at h
  rcases h with h|h
  · exact p_bad h
  rw [q, ← e_add] at h
  obtain ⟨m,n,h⟩ := p_bad h
  refine ⟨-m, 1-n, ?_⟩
  push_cast
  linear_combination -h

end Square

/-- Square period lattice with basis a, ai. -/
def Tile (a u : ℂ) : Prop := ∃ m n : ℤ, u = a * (m + n*ii)

/-- Odd entire function with simple zeros at lattice, normalization derivative 1. -/
def sigma (a u : ℂ) : ℂ := a / Square.c * Square.raw (u/a)

/-- π divided by covolume. -/
def freq (a : ℂ) : ℝ := π / Complex.normSq a

def radius (a u : ℂ) : ℝ := freq a * Complex.normSq u / 2

/-- A norm of sigma, doubly periodic. -/
def shade (a u : ℂ) : ℝ := ‖sigma a u‖ * Real.exp (-radius a u)

/-- Torus Green function, with singularity −log|u|. -/
def light (a u : ℂ) : ℝ := -Real.log (shade a u)

open Classical in
/-- A periodic harmonic function, with simple pole; minus twice the
holomorphic partial derivative of light. -/
def glint (a u : ℂ) : ℂ :=
  if sigma a u = 0 then 0 else deriv (sigma a) u / sigma a u - freq a * conj u

lemma sigma_zero (a) : sigma a 0 = 0 := by simp [sigma, Square.raw_zero]

lemma sigma_neg (a u) : sigma a (-u) = -sigma a u := by simp [sigma, neg_div, Square.raw_neg]

lemma diff_sigma (a) : Differentiable ℂ (sigma a) := by
  have := Square.diff_raw
  unfold sigma
  fun_prop

lemma sigma_analytic (a u) : AnalyticAt ℂ (sigma a) u := (diff_sigma _).analyticAt _

lemma shade_neg (a u) : shade a (-u) = shade a u := by simp [shade, sigma_neg, radius]

lemma shade_zero (a) : shade a 0 = 0 := by simp [shade, sigma_zero]

lemma shade_nonneg (a u) : 0 ≤ shade a u := by unfold shade; positivity

lemma continuous_shade (a) : Continuous (shade a) := by
  have := (diff_sigma a).continuous
  unfold shade radius
  fun_prop

lemma shade_ne {a u} : shade a u ≠ 0 ↔ sigma a u ≠ 0 := by simp [shade, Real.exp_ne_zero]

lemma shift_extend {A} (f : ℂ → A) {a u : ℂ} (hu : Tile a u)
    (h : ∀ b, b = a ∨ b = a*ii → Periodic f b) : Periodic f u := by
  obtain ⟨m,n,rfl⟩ := hu
  rw [show a*((m:ℂ)+n*ii) = m • a + n • (a*ii) by simp only [zsmul_eq_mul]; ring]
  exact ((h _ (.inl rfl)).zsmul m).add_period ((h _ (.inr rfl)).zsmul n)

variable {a : ℂ} (ha : a ≠ 0)
include ha

lemma sigma_deriv : HasDerivAt (sigma a) 1 0 := by
  have h : HasDerivAt Square.raw Square.c (0/a) := by rw [zero_div]; exact Square.raw_deriv
  convert! (h.comp (0:ℂ) ((hasDerivAt_id' _).div_const a)).const_mul (a / Square.c) using 1
  field_simp [Square.c_ne]

lemma sigma_shift (b : ℂ) (hb : b = a ∨ b = a*ii) (u) :
    sigma a (u+b) = -Complex.exp (freq a * conj b * (u + b/2)) * sigma a u := by
  have hf : (freq a : ℂ) * conj a = π/a := by
    rw [freq, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self]
    field_simp [show conj a ≠ 0 by simp [ha]]
  unfold sigma
  rw [add_div]
  rcases hb with rfl|rfl
  · rw [hf, div_self ha, Square.raw_one,
        show (π:ℂ)/b*(u+b/2) = π * (u/b+1/2) by field_simp]
    ring
  · rw [mul_div_cancel_left₀ _ ha, Square.raw_i, map_mul, ← mul_assoc _ (conj a), hf,
      Complex.conj_I]
    have hr : (π:ℂ) / a * -ii * (u+a*ii/2) = π * (-ii * (u/a) + 1/2) := by
      field_simp
      linear_combination -a * Complex.I_sq
    rw [hr]; ring

lemma shade_periodic {u} (h : Tile a u) : Periodic (shade a) u := by
  apply shift_extend _ h
  intro b hb z
  have hr : radius a (z+b) = radius a z + (freq a * conj b * (z + b/2)).re := by
    simp [radius, Complex.normSq_apply]
    ring
  rw [shade, shade, sigma_shift ha b hb, norm_mul, norm_neg, Complex.norm_exp, hr,
    neg_add, Real.exp_add, Real.exp_neg (freq a * conj b * (z + b/2)).re]
  field_simp

lemma glint_periodic {u} (h : Tile a u) : Periodic (glint a) u := by
  apply shift_extend _ h
  intro b hb z
  rw [glint, sigma_shift ha b hb, glint,
    ← deriv_comp_add_const, funext (sigma_shift ha b hb)]
  by_cases hz : sigma a z = 0
  · simp [hz]
  rw [_root_.ite_eq_right (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hz), _root_.ite_eq_right hz]
  rw [(((((hasDerivAt_id' z).add_const (b/2)).const_mul (freq a * conj b)).cexp.fun_neg).fun_mul
    ((diff_sigma a z).hasDerivAt)).deriv, map_add]
  field_simp
  ring

lemma sigma_eq_zero {u} : sigma a u = 0 ↔ Tile a u := by
  constructor
  · intro h
    rw [sigma, mul_eq_zero, or_iff_right (div_ne_zero ha Square.c_ne)] at h
    obtain ⟨m,n,h⟩ := Square.raw_bad h
    exact ⟨m,n, by rw [← h, mul_div_cancel₀ _ ha]⟩
  · intro h
    rw [← not_ne_iff, ← shade_ne]
    simpa [shade_zero] using shade_periodic ha h 0

lemma tendsto_shade : Tendsto (fun u => shade a u / ‖u‖) (𝓝[≠] 0) (𝓝 1) := by
  have h := (sigma_deriv ha).tendsto_slope_zero.norm
  have h' : Tendsto (fun u => Real.exp (-radius a u)) (𝓝[≠] 0) (𝓝 1) := by
    have hh : Continuous (fun u => Real.exp (-radius a u)) := by unfold radius; fun_prop
    simpa [ContinuousWithinAt, radius] using hh.continuousWithinAt (s := {0}ᶜ) (x := 0)
  simpa [sigma_zero, shade, div_eq_inv_mul, mul_assoc] using h.mul h'

lemma tendsto_light : Tendsto (fun u => light a u + Real.log ‖u‖) (𝓝[≠] 0) (𝓝 0) := by
  have h := ((tendsto_shade ha).log one_ne_zero).neg
  rw [Real.log_one, neg_zero] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_shade ha).eventually_ne one_ne_zero] with u hu
  have ⟨hu₁,hu₂⟩ := div_ne_zero_iff.mp hu
  rw [light, Real.log_div hu₁ hu₂]; ring

lemma bounded_tile {f : ℂ → ℝ} (h : ∀ x, Tile a x → Periodic f x)
    (hu : ∀ u, (𝓝[≠] u).IsBoundedUnder (· ≤ ·) f) :
    ∃ C, ∀ u, f u ≤ C := by
  let S := (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
  let K := (fun p : ℝ × ℝ => a * (p.1 + p.2 * ii)) '' S
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ : ∃ C, ∀ u ∈ K, f u ≤ C := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · simp
    · rintro U V hUV ⟨C, hC⟩
      exact ⟨C, fun _ hx => hC _ (hUV hx)⟩
    · rintro U V ⟨C,hC⟩ ⟨D,hD⟩
      exact ⟨max C D, fun _ hx => hx.elim (fun hx => le_max_of_le_left (hC _ hx))
        (fun hx => le_max_of_le_right (hD _ hx))⟩
    · intro x _
      obtain ⟨b,hb⟩ := hu x
      change ∀ᶠ y in 𝓝[≠] x, f y ≤ b at hb
      refine ⟨{y | f y ≤ max b (f x)}, mem_nhdsWithin_of_mem_nhds ?_, _, fun _ hy => hy⟩
      rw [eventually_nhdsWithin_iff] at hb
      filter_upwards [hb] with y hy
      by_cases he : y = x
      · subst y; exact le_max_right ..
      exact le_max_of_le_left (hy he)
  refine ⟨C, fun u => ?_⟩
  let z := u/a
  let p := (Int.fract z.re, Int.fract z.im)
  let v := a * (p.1 + p.2 * ii)
  have hv : v ∈ K := ⟨p, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩
  have ht : Tile a (u-v) := by
    refine ⟨⌊z.re⌋, ⌊z.im⌋, ?_⟩
    have hz : u = a * z := (mul_div_cancel₀ _ ha).symm
    rw [hz]; unfold v; rw [← mul_sub]
    congr 1
    apply Complex.ext <;> simp [p, Int.fract, -Int.self_sub_floor]
  rw [← add_sub_cancel v u, h _ ht v]
  exact hC _ hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Green
