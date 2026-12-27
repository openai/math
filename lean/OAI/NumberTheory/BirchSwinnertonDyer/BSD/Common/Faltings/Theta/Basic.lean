module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Mean
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Liouville

/-!
# Theta functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Metric ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Alternating form: imaginary part of Hermitian form, linear in the first argument. -/
def alt (x y : E) : ℝ := (inner ℂ y x).im

def χ (x y : E) : ℂ := Complex.exp (inner ℂ y x - inner ℂ x y)

def T (x : E) (f : E → ℂ) (y : E) : ℂ := χ x y * f (x+y)

def V (f : E → ℂ) (x y : E) : ℂ := Real.exp (‖y‖^2) * T x f y

structure IsTheta (f : E → ℂ) : Prop where
  hol : Differentiable ℂ (fun x => (Real.exp (‖x‖^2) : ℂ) * f x)
  bdd : ∃ B, ∀ x, ‖f x‖ ≤ B

def Period (f : E → ℂ) (d : E) : Prop := T d f = f

/-- Covering radius bound. -/
def cover (D : AddSubgroup E) (C : ℝ) : Prop := ∀ x, ∃ d ∈ D, ‖x-d‖ ≤ C

/-- Nonzero points all long. -/
def separated (D : AddSubgroup E) (ε : ℝ) : Prop :=
  ∀ d ∈ D, d ≠ 0 → ε ≤ ‖d‖

variable {f g : E → ℂ}

lemma alt_comm (x y : E) : alt x y = -alt y x := by
  unfold alt
  rw [← inner_conj_symm y x, Complex.conj_im]

lemma alt_add (x y z : E) : alt (x+y) z = alt x z + alt y z := by
  simp [alt, inner_add_right]

lemma alt_smul (r : ℝ) (x y : E) : alt (r • x) y = r * alt x y := by
  rw [← Complex.coe_smul]
  unfold alt
  rw [inner_smul_right]
  simp

@[simp] lemma alt_self (x : E) : alt x x = 0 := by linarith [alt_comm x x]

lemma abs_alt (x y : E) : |alt x y| ≤ ‖x‖ * ‖y‖ := by
  rw [mul_comm]
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm ..)

lemma alt_I (x y : E) : alt (Complex.I • x) y = (inner ℂ y x).re := by
  simp [alt, inner_smul_right]

lemma alt_I_self (x : E) : alt (Complex.I • x) x = ‖x‖^2 := by
  rw [alt_I, inner_self_eq_norm_sq_to_K]
  simp [sq]

def altL : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := alt x
      map_add' := by intros; rw [alt_comm, alt_add, alt_comm x, alt_comm x]; ring
      map_smul' := by intros; rw [alt_comm, alt_smul, alt_comm x]; simp }
  map_add' x y := LinearMap.ext fun z => alt_add ..
  map_smul' x y := LinearMap.ext fun z => alt_smul ..

@[simp] lemma altL_apply (x y : E) : altL x y = alt x y := rfl

lemma χ_alt (x y : E) : χ x y = Complex.exp (↑(2 * alt x y) * Complex.I) := by
  rw [χ, ← inner_conj_symm x y, Complex.sub_conj]
  rfl

@[simp] lemma χ_self (x : E) : χ x x = 1 := by simp [χ]

lemma χ_comm (x y : E) : χ x y = (χ y x)⁻¹ := by
  rw [χ, χ, ← Complex.exp_neg, neg_sub]

@[simp] lemma χ_nonzero (x y : E) : χ x y ≠ 0 := Complex.exp_ne_zero _

@[simp] lemma norm_χ (x y : E) : ‖χ x y‖ = 1 := by rw [χ_alt, Complex.norm_exp]; simp

lemma conj_χ (x y : E) : conj (χ x y) = χ y x := by
  rw [χ, ← Complex.exp_conj, map_sub, inner_conj_symm, inner_conj_symm, χ]

@[simp] lemma χ_zero_left (y : E) : χ 0 y = 1 := by simp [χ]

lemma χ_add_left (x t y : E) : χ (x+t) y = χ x y * χ t y := by
  unfold χ
  rw [← Complex.exp_add, inner_add_left, inner_add_right]
  congr 1
  ring

lemma χ_neg_left (x y : E) : χ (-x) y = (χ x y)⁻¹ := by
  unfold χ
  rw [← Complex.exp_neg, inner_neg_left, inner_neg_right]
  congr 1
  ring

lemma χ_sub_left (x t y : E) : χ (x-t) y = χ x y / χ t y := by
  rw [sub_eq_add_neg, χ_add_left, χ_neg_left, div_eq_mul_inv]

lemma χ_nsmul_left (n : ℕ) (x y : E) : χ (n • x) y = χ x y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, χ_add_left, ih, pow_succ]

@[simp] lemma χ_zero_right (y : E) : χ y 0 = 1 := by simp [χ]

lemma χ_add_right (y x t : E) : χ y (x+t) = χ y x * χ y t := by
  unfold χ
  rw [← Complex.exp_add, inner_add_left, inner_add_right]
  congr 1
  ring

lemma χ_neg_right (y x : E) : χ y (-x) = (χ y x)⁻¹ := by
  unfold χ
  rw [← Complex.exp_neg, inner_neg_left, inner_neg_right]
  congr 1
  ring

lemma χ_sub_right (y x t : E) : χ y (x-t) = χ y x / χ y t := by
  rw [sub_eq_add_neg, χ_add_right, χ_neg_right, div_eq_mul_inv]

lemma χ_nsmul_right (n : ℕ) (y x : E) : χ y (n • x) = χ y x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, χ_add_right, ih, pow_succ]

lemma χ_smul (r : ℝ) (x y : E) : χ (r • x) y = χ x (r • y) := by
  rw [χ_alt, χ_alt, alt_smul, alt_comm x (r • y), alt_smul, alt_comm y x, mul_neg r, neg_neg]

lemma χ_same (r s : ℝ) (x : E) : χ (r • x) (s • x) = 1 := by
  rw [← χ_smul s, smul_smul, χ_alt, alt_smul]
  simp

@[simp] lemma norm_T (x y : E) : ‖T x f y‖ = ‖f (x+y)‖ := by simp [T]

lemma T_mul (x y : E) (f : E → ℂ) :
    T x (T y f) = χ y x • T (x+y) f := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  unfold T
  rw [χ_add_right, χ_add_left, add_left_comm y, ← add_assoc x y]
  ring

lemma Period.equation {d : E} (h : Period f d) (x : E) :
    f (x+d) = χ x d * f x := by
  have H : χ d x * f (d+x) = f x := congrFun h x
  rw [add_comm, χ_comm, ← H, inv_mul_cancel_left₀ (χ_nonzero d x)]

lemma Period.norm {d : E} (h : Period f d) (x : E) :
    ‖f (x+d)‖ = ‖f x‖ := by simp [h.equation]

@[simp] lemma V_zero (x : E) : V f x 0 = f x := by simp [V,T]

lemma norm_V (x y : E) : ‖V f x y‖ = Real.exp (‖y‖^2) * ‖f (x+y)‖ := by
  rw [V,norm_mul,Complex.norm_real,norm_T,Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma weight (x y : E) :
    (Real.exp (‖y‖^2) : ℂ) * χ x y =
    Complex.exp (-inner ℂ x x - 2 * inner ℂ x y) * Real.exp (‖x+y‖^2) := by
  rw [χ, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  have h (z : E) : ((‖z‖^2 : ℝ) : ℂ) = inner ℂ z z := by
    rw [inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow _ _
  rw [h, h, inner_add_left, inner_add_right, inner_add_right]
  congr 1
  ring

namespace IsTheta

lemma V_hol (hf : IsTheta f) (x : E) : Differentiable ℂ (V f x) := by
  have d : Differentiable ℂ (fun y => Complex.exp (-inner ℂ x x - 2 * inner ℂ x y)) :=
    ((differentiable_const _).sub ((innerSL ℂ x).differentiable.const_mul 2)).cexp
  convert! d.mul (hf.hol.comp (differentiable_id.const_add x)) using 1
  funext y
  rw [V, T, ← mul_assoc, weight, mul_assoc]
  rfl

lemma translate (hf : IsTheta f) (x : E) : IsTheta (T x f) where
  hol := hf.V_hol x
  bdd := hf.bdd.imp fun _ h _ => (norm_T _ _).trans_le (h _)

lemma continuous (hf : IsTheta f) : Continuous f := by
  have h (x : E) : (Real.exp (‖x‖^2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  refine (hf.hol.continuous.div (by fun_prop) h).congr ?_
  exact fun x => mul_div_cancel_left₀ _ (h x)

lemma add (hf : IsTheta f) (hg : IsTheta g) : IsTheta (f+g) where
  hol := by
    convert! hf.hol.add hg.hol using 1
    exact funext fun _ => mul_add ..
  bdd := by
    obtain ⟨a,ha⟩ := hf.bdd
    obtain ⟨b,hb⟩ := hg.bdd
    exact ⟨a+b, fun x => (norm_add_le ..).trans (add_le_add (ha x) (hb x))⟩

lemma zero : IsTheta (0 : E → ℂ) where
  hol := by simp
  bdd := ⟨0, by simp⟩

lemma sum {ι : Type} (s : Finset ι) (g : ι → E → ℂ)
    (hg : ∀ i, IsTheta (g i)) : IsTheta (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (E := E))
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (hg _).add ih

lemma scale (hf : IsTheta f) (c : ℂ) : IsTheta (c • f) where
  hol := by
    convert! hf.hol.const_mul c using 1
    exact funext fun _ => mul_left_comm ..
  bdd := by
    obtain ⟨a,ha⟩ := hf.bdd
    exact ⟨‖c‖*a, fun x => (norm_smul c (f x)).trans_le
      (mul_le_mul_of_nonneg_left (ha x) (norm_nonneg _))⟩

end IsTheta

def Mean.mass (M : Mean E) (f : E → ℂ) : ℝ :=
  M.r (fun x => ‖f x‖^2)

omit [InnerProductSpace ℂ E] in
lemma Mean.mass_bounds (M : Mean E) (f : E → ℂ) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    M.mass f ∈ Icc 0 (B^2) :=
  M.bound _ fun x => ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hb x) _⟩

private lemma real_const {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hs : ∀ z, (F z).im = 0)
    (x y : ℂ) : F x = F y := by
  have hb (z) : 1 ≤ ‖F z + Complex.I‖ := by
    simpa [hs] using Complex.im_le_norm (F z + Complex.I)
  have hn (z) : F z + Complex.I ≠ 0 := norm_pos_iff.mp (one_pos.trans_le (hb z))
  apply add_right_cancel (b := Complex.I)
  apply inv_injective
  refine ((hd.add_const Complex.I).inv hn).apply_eq_apply_of_bounded ?_ x y
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  rintro _ ⟨z,rfl⟩
  change ‖(F z + Complex.I)⁻¹‖ ≤ _
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (hb z)

private def corr (M : Mean E) (f : E → ℂ) (y : E) : ℂ :=
  M.c (fun x => V f x y * conj (f x))

lemma norm_V_le {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (x y : E) {r : ℝ} (hy : ‖y‖ ≤ r) :
    ‖V f x y‖ ≤ Real.exp (r^2) * B := by
  rw [norm_V]
  gcongr
  apply hb

private lemma corr_bound {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) (x y : E) {r : ℝ} (hy : ‖y‖ ≤ r) :
    ‖V f x y * conj (f x)‖ ≤ Real.exp (r^2) * B * B := by
  rw [norm_mul, Complex.norm_conj]
  have : 0 ≤ B := (norm_nonneg _).trans (hb x)
  exact mul_le_mul (norm_V_le hb x y hy) (hb x) (norm_nonneg _) (by positivity)

private lemma corr_neg (M : Mean E) (hf : IsTheta f) (y : E) :
    corr M f (-y) = conj (corr M f y) := by
  obtain ⟨B,hb⟩ := hf.bdd
  unfold corr
  rw [← M.c_conj,
    ← M.c_trans y (fun x => V f x (-y) * conj (f x)) (fun x => corr_bound hb _ _ le_rfl)]
  refine M.c_congr fun x => ?_
  unfold V T
  rw [norm_neg, add_neg_cancel_right, χ_neg_right, χ_add_left, χ_self, mul_one]
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, conj_χ, χ_comm y x, starRingEnd_self_apply]
  ring

private lemma corr_re (M : Mean E) (hf : IsTheta f) (y : E) :
    (corr M f y).re = M.mass f := by
  have hd : Differentiable ℂ (fun z : ℂ => corr M f (z • y)) := by
    refine M.c_differentiable (fun x =>
      ((hf.V_hol x).comp (differentiable_id.smul_const y)).mul_const _) ?_
    intro z
    obtain ⟨B,hb⟩ := hf.bdd
    refine ⟨_, fun w hw x => corr_bound hb _ _ (r := (1 + ‖z‖) * ‖y‖) ?_⟩
    rw [norm_smul]
    gcongr
    linarith [mem_ball_iff_norm.mp hw, norm_le_insert' w z]
  let F (z : ℂ) := corr M f (z • y) + corr M f ((-z) • y)
  have hdF : Differentiable ℂ F := hd.add (hd.comp differentiable_id.neg)
  have hF (z) : (F z).im = 0 := by simp [F, corr_neg M hf]
  have he : corr M f 0 = M.mass f := by
    rw [corr, Mean.mass, ← M.c_real]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := congrArg Complex.re (real_const hdF hF 1 0)
  simp [F, corr_neg M hf, he] at h
  linarith

/-- Twisted auto-correlation formula. -/
lemma IsTheta.autocorr (hf : IsTheta f) (M : Mean E) (y : E) :
    M.r (fun x => (T x f y * conj (f x)).re) =
      Real.exp (-(‖y‖^2)) * M.mass f := by
  rw [Real.exp_neg, eq_inv_mul_iff_mul_eq₀ (Real.exp_pos _).ne',
    ← corr_re M hf y, corr, M.re_c, ← M.r_mul]
  refine M.r_congr fun x => ?_
  rw [V,mul_assoc,Complex.re_ofReal_mul]

lemma IsTheta.coeff (hf : IsTheta f) (M : Mean E) (d : E) (hd : Period f d) :
    M.r (fun x => (χ x d ^ 2).re * ‖f x‖^2) =
      Real.exp (-(‖d‖^2)) * M.mass f := by
  rw [← hf.autocorr]
  refine M.r_congr fun x => ?_
  rw [T, hd.equation, ← mul_assoc, ← sq, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma exists_peak {X : Type} [Nonempty X] {f : X → ℂ} (hb : ∃ B, ∀ x, ‖f x‖ ≤ B) :
    ∃ x, ∀ y, ‖f y‖ ≤ 2*‖f x‖ := by
  obtain ⟨B,hB⟩ := hb
  let g (x) := ‖f x‖
  let S := ⨆ x, g x
  have h : BddAbove (range g) := ⟨B, by rintro _ ⟨x,rfl⟩; exact hB x⟩
  by_cases hS : 0 < S
  · obtain ⟨x,hx⟩ := exists_lt_of_lt_ciSup (half_lt_self hS)
    change S/2 < ‖f x‖ at hx
    have h' : S ≤ 2 * ‖f x‖ := by linarith
    exact ⟨x,fun y => (le_ciSup h y).trans h'⟩
  · exact ⟨Classical.ofNonempty, fun y => (le_ciSup h y).trans ((not_lt.mp hS).trans (by positivity))⟩

lemma finite_net [FiniteDimensional ℂ E] (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset E, ∀ x, ‖x‖ ≤ C → ∃ y ∈ s, ‖x-y‖ < ε := by
  let := FiniteDimensional.proper ℂ E
  obtain ⟨s,-,hs,h⟩ := (isCompact_closedBall (0:E) C).finite_cover_balls hε
  refine ⟨hs.toFinset, fun x hx => ?_⟩
  simpa [dist_eq_norm_sub] using h (show x ∈ closedBall 0 C by simpa using hx)

private lemma near_peak (hf : IsTheta f) (z : E) (hz : ∀ x, ‖f x‖ ≤ 2*‖f z‖)
    (x : E) (hx : ‖z-x‖ < (8*Real.exp 1)⁻¹) :
    ‖f z‖ ≤ 2 * ‖f x‖ := by
  have h1 := Real.add_one_le_exp (1:ℝ)
  have hx1 : ‖z-x-0‖ < 1 := by
    rw [sub_zero]
    exact hx.trans_le (inv_le_one_of_one_le₀ (by linarith))
  have h := schwarz (hf.V_hol x).differentiableOn
    (fun y hy => norm_V_le hz x y (mem_ball_zero_iff.mp hy).le) hx1
  rw [V_zero,sub_zero,one_pow] at h
  have h' : ‖f z‖ ≤ ‖V f x (z-x)‖ := by
    rw [norm_V,add_sub_cancel]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (sq_nonneg _))
  have h2 := norm_le_insert' (V f x (z-x)) (f x)
  have h3 : ‖z-x‖ * (8*Real.exp 1) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]
    exact hx.le
  linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (f z))]

variable (E) in
/-- Uniform sup estimate in terms of mass when the period subgroup covers. -/
theorem sup_estimate [FiniteDimensional ℂ E] (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : Mean E) (D : AddSubgroup E) (f : E → ℂ),
      cover D C → IsTheta f → (∀ d ∈ D, Period f d) →
      ∀ x, ‖f x‖^2 ≤ K * M.mass f := by
  obtain ⟨s,hs⟩ := finite_net (E := E) C (show 0 < (8*Real.exp 1)⁻¹ by positivity)
  refine ⟨1 + 16*s.card, by positivity, ?_⟩
  intro M D f hC hf hp t
  obtain ⟨z,hz⟩ := exists_peak hf.bdd
  let B := 2*‖f z‖
  have hb (x : E) : ‖f x‖^2 ∈ Icc 0 (B^2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hz x) _⟩
  let G x := ∑ y ∈ s, ‖f (x+y)‖^2
  have hG (x : E) : G x ∈ Icc ((‖f t‖/4)^2) (∑ _y ∈ s, B^2) := by
    obtain ⟨d,hd,h⟩ := hC (z-x)
    obtain ⟨y,hy,h'⟩ := hs _ h
    refine ⟨?_, Finset.sum_le_sum fun y _ => (hb _).2⟩
    have h1 := near_peak hf z hz (x+y+d) (by convert! h' using 2; abel)
    rw [(hp d hd).norm] at h1
    apply le_trans _ (Finset.single_le_sum (f := fun y => ‖f (x+y)‖^2)
      (fun _ _ => sq_nonneg _) hy)
    gcongr
    linarith [hz t]
  have hM (y : E) : M.r (fun x => ‖f (x+y)‖^2) = M.mass f :=
    M.trans y _ hb
  have he : M.r G = s.card * M.mass f := by
    unfold G
    rw [M.r_sum s (fun y x => ‖f (x+y)‖^2)]
    simp [hM]
  linarith [(M.bound G hG).1, (M.mass_bounds f hz).1]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
