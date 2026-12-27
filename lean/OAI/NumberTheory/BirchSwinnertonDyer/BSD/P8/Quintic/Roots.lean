module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

open scoped ComplexConjugate
open Real (pi)

scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩
scoped instance : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev Five := ZMod 5
abbrev Eleven := ZMod 11

def z : AddChar Five ℂ := ZMod.stdAddChar

def ζ := z 1

def x : AddChar Eleven ℂ := ZMod.stdAddChar

def ξ := x 1

lemma ζ_exp : ζ = Complex.exp (2 * pi * Complex.I / 5) := by
  simpa using! ZMod.stdAddChar_coe (N := 5) 1
lemma ξ_exp : ξ = Complex.exp (2 * pi * Complex.I / 11) := by
  simpa using! ZMod.stdAddChar_coe (N := 11) 1

lemma z_inj : Function.Injective z := ZMod.injective_stdAddChar
lemma x_inj : Function.Injective x := ZMod.injective_stdAddChar

lemma z_pow (i : Five) (n : ℕ) : z i ^ n = z (n * i) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
lemma x_pow (i : Eleven) (n : ℕ) : x i ^ n = x (n * i) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

lemma z_five (i : Five) : z i ^ 5 = 1 := by rw [z_pow,ZMod.natCast_self,zero_mul,z.map_zero_eq_one]
lemma x_eleven (i : Eleven) : x i ^ 11 = 1 := by rw [x_pow,ZMod.natCast_self,zero_mul,x.map_zero_eq_one]

lemma z_val (i : Five) : z i = ζ ^ i.val := by rw [ζ,z_pow,mul_one,ZMod.natCast_zmod_val]
lemma x_val (i : Eleven) : x i = ξ ^ i.val := by rw [ξ,x_pow,mul_one,ZMod.natCast_zmod_val]

lemma z_ne_one {i} (h : i ≠ 0) : z i ≠ 1 :=
  (z.map_zero_eq_one) ▸ (z_inj.ne h)

lemma z_poly {i} (h : i ≠ 0) : z i^4 + z i^3 + z i^2 + z i + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (z_ne_one h))
  linear_combination z_five i

/-- Index mod sign, based at the action of 2. -/
def ind (a : Eleven) : Five :=
  if a = 2 ∨ a = -2 then 1
  else if a = 4 ∨ a = -4 then 2
  else if a = 8 ∨ a = -8 then 3
  else if a = 5 ∨ a = -5 then 4
  else 0

def digit (i : Five) : Eleven := 2 ^ i.val

lemma ind_digit : ∀ i, ind (digit i) = i := by decide

lemma ind_neg : ∀ a, ind (-a) = ind a := by decide

lemma ind_mul : ∀ a b, a ≠ 0 → b ≠ 0 → ind (a*b) = ind a + ind b := by decide

lemma pm_digit : ∀ a : Eleven, a ≠ 0 → a = digit (ind a) ∨ a = -digit (ind a) := by decide

lemma digit_ne : ∀ i, digit i ≠ 0 := by decide

private def pairFn : Option (Five × Bool) → Eleven
  | none => 0
  | some (i,true) => digit i
  | some (i,false) => -digit i

lemma sum_eleven {A : Type*} [AddCommMonoid A] (f : Eleven → A) :
    ∑ a, f a = f 0 + ∑ i, (f (digit i) + f (-digit i)) := by
  have h : Function.Bijective pairFn := by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide
  rw [← (Equiv.ofBijective _ h).sum_comp, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  rfl

/-- Quintic characters of conductor 11 (`j=0` imprimitive). -/
def psi (j : Five) : DirichletCharacter ℂ 11 where
  toFun a := if a = 0 then 0 else z (j * ind a)
  map_one' := by simp [show ind 1 = 0 from rfl]
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl|h; · simp
    rcases eq_or_ne b 0 with rfl|k; · simp
    rw [_root_.ite_eq_right h, _root_.ite_eq_right k, _root_.ite_eq_right (mul_ne_zero h k), ind_mul _ _ h k,
      mul_add, z.map_add_eq_mul]
  map_nonunit' a h := _root_.ite_eq_left (not_not.mp (mt isUnit_iff_ne_zero.mpr h))

lemma psi_if (j : Five) (a : Eleven) :
    psi j a = if a = 0 then 0 else z (j * ind a) := rfl
lemma psi_eq (j : Five) {a : Eleven} (h : a ≠ 0) : psi j a = z (j * ind a) := _root_.ite_eq_right h
lemma psi_two (j : Five) : psi j 2 = z j := by
  rw [psi_eq _ (by decide), show ind 2 = 1 from rfl,mul_one]


lemma psi_even (j : Five) (a : Eleven) : psi j (-a) = psi j a := by
  simp [psi_if, ind_neg]

lemma psi_inv (j : Five) : (psi j)⁻¹ = psi (-j) := by
  ext a
  rw [MulChar.inv_apply_eq_inv,psi_if,psi_if,neg_mul,z.map_neg_eq_inv]
  split <;> simp

lemma primitive_prime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} (h : χ ≠ 1) :
    χ.IsPrimitive := by
  apply ((Nat.dvd_prime Fact.out).mp (DirichletCharacter.conductor_dvd_level χ)).resolve_left
  rwa [← DirichletCharacter.eq_one_iff_conductor_eq_one]

lemma psi_ne {j} (h : j ≠ 0) : psi j ≠ 1 := by
  intro e
  apply z_ne_one h
  rw [← psi_two, e, MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide))]

lemma psi_primitive {j} (h : j ≠ 0) : (psi j).IsPrimitive := primitive_prime (psi_ne h)

/-- The positive-exponential Gauss sum for the dual character. -/
def G (j : Five) := gaussSum (psi (-j)) x

lemma G_mul {j} (h : j ≠ 0) : G j * G (-j) = 11 := by
  have e := gaussSum_mul_gaussSum_eq_card (psi_ne (neg_ne_zero.mpr h))
    (show x.IsPrimitive from ZMod.isPrimitive_stdAddChar 11)
  rw [psi_inv, ZMod.card, Nat.cast_ofNat] at e
  rw [G,G,← mul_gaussSum_inv_eq_gaussSum (psi (- -j)), psi_even, map_one,one_mul]
  exact e

lemma G_ne {j} (h : j ≠ 0) : G j ≠ 0 :=
  left_ne_zero_of_mul (by rw [G_mul h];norm_num)

/-- `σ^r β`, where `σ` squares `ξ` and `β = ξ + ξ⁻¹`. -/
def beta (r : Five) := x (digit r) + x (-digit r)

lemma beta_zero : beta 0 = ξ + ξ⁻¹ := congrArg (ξ + ·) (x.map_neg_eq_inv 1)

lemma beta_conj (r : Five) : conj (beta r) = beta r := by
  rw [beta,map_add,← x.map_neg_eq_conj,← x.map_neg_eq_conj,neg_neg,add_comm]

lemma beta_ind {a : Eleven} (h : a ≠ 0) : beta (ind a) = x a + x (-a) := by
  rw [beta]
  rcases pm_digit a h with e|e
  · rw [← e]
  · rw [show digit (ind a) = -a from (neg_eq_iff_eq_neg.mpr e).symm,neg_neg,add_comm]

def fft (j : Five) (f : Five → ℂ) := ∑ r, z (-j * r) * f r

lemma G_beta (j : Five) : G j = fft j beta := by
  rw [G,gaussSum,sum_eleven]
  simp_rw [psi_even]
  rw [psi_if,_root_.ite_eq_left rfl,zero_mul,zero_add]
  simp_rw [psi_eq _ (digit_ne _),ind_digit,← mul_add]
  rfl

lemma G_conj (j : Five) : conj (G j) = G (-j) := by
  rw [G_beta,G_beta]
  simp only [fft,map_sum,map_mul,beta_conj,← z.map_neg_eq_conj,neg_mul]

lemma fft_add (j i : Five) (f : Five → ℂ) :
    fft j (fun r => f (r + i)) = z (j * i) * fft j f := by
  unfold fft
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun r => z (-j * r) * f r), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, ← z.map_add_eq_mul, Equiv.coe_addRight, show j*i + -j*(r+i) = -j*r by ring]

/-- Orbit of a trace-zero integer. -/
def alpha (r : Five) : ℂ :=
  3 * beta r + 4 * beta (r+1) - 4 * beta (r+3) - 3 * beta (r+4)

def d (j : Five) : ℂ := fft j alpha

def P (t : ℂ) := 3 + 4*t - 4*t^3 - 3*t^4

lemma d_eq (j : Five) : d j = P (z j) * G j := by
  suffices d j = 3 * fft j beta + 4 * fft j (fun r => beta (r+1))
      - 4 * fft j (fun r => beta (r+3)) - 3 * fft j (fun r => beta (r+4)) by
    rw [this,G_beta,P,z_pow,z_pow,fft_add,fft_add,fft_add]
    norm_num
    ring_nf
  simp only [d,fft,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by rw [alpha]; ring)

lemma d_conj (j : Five) : conj (d j) = d (-j) := by
  rw [d_eq,d_eq,map_mul,G_conj,z.map_neg_eq_conj]
  simp [P,map_ofNat]

lemma d_zero : d 0 = 0 := by
  rw [d_eq,P,z.map_zero_eq_one]
  ring


def W (t : ℂ) := 2 - 2*t + t^2 - t^4

lemma PW {j} (h : j ≠ 0) : P (z j) * W (z j) = 5 := by
  rw [P,W]
  linear_combination (3 * z j ^ 4 + z j ^ 3 - 7 * z j ^ 2 + z j + 1) * z_poly h

lemma P_ne {j} (h : j ≠ 0) : P (z j) ≠ 0 :=
  left_ne_zero_of_mul (by rw [PW h]; norm_num)

lemma d_ne {j} (h : j ≠ 0) : d j ≠ 0 :=
  d_eq j ▸ mul_ne_zero (P_ne h) (G_ne h)

lemma z_neg_pow (j : Five) : z (-j) = z j ^ 4 := by
  rw [z_pow, show ((4:ℕ):Five) = -1 from rfl, neg_one_mul]

def S (j : Five) := z j + z (-j)

lemma P_pair {j} (h : j ≠ 0) : P (z j) * P (z (-j)) = 90 + 55 * S j := by
  have a : P (z (-j)) = 3 + 4*z j^4 - 4*z j^2 - 3*z j := by
    simp only [P,z_pow,mul_neg,← neg_mul]
    rw [show -((4:ℕ):Five) = 1 from rfl, one_mul,
      ← neg_one_mul j]
    rfl
  rw [a,S,z_neg_pow,P]
  linear_combination (-12 * z j ^ 4 - 4 * z j ^ 3 + 28 * z j ^ 2 + 29 * z j - 81) * z_poly h

lemma S_one : S 1 = ((Real.sqrt 5 : ℂ) - 1)/2 := by
  have h : S 1 ^ 2 + S 1 - 1 = 0 := by
    rw [S,z_neg_pow]
    linear_combination (z 1 ^ 4 - z 1 ^ 3 + 2*z 1 - 1) * z_poly (show (1:Five) ≠ 0 by decide)
  rw [S,z.map_neg_eq_conj,Complex.add_conj] at *
  norm_cast at *
  have hp : 0 < (z 1).re := by
    change 0 < ζ.re
    rw [ζ_exp, Complex.exp_re]
    simp
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have e : 2 * (2 * (z 1).re) + 1 = Real.sqrt 5 := by
    symm
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr (by linear_combination -4*h)
  linarith

lemma S_two : S 2 = (-(Real.sqrt 5 : ℂ) - 1)/2 := by
  have h := z_poly (show (1:Five) ≠ 0 by decide)
  simp only [z_pow,mul_one] at h
  change z (-1) + z (-2) + z 2 + z 1 + 1 = 0 at h
  unfold S
  have a := S_one
  unfold S at a
  linear_combination h - a

lemma d_pair {j} (h : j ≠ 0) :
    d j * d (-j) = (90 + 55 * S j) * 11 := by
  rw [d_eq,d_eq,mul_mul_mul_comm,P_pair h,G_mul h]

lemma sqrt_sq : (Real.sqrt 5 : ℂ)^2 = 5 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

lemma d_ratio : ‖d 1‖ / ‖d 2‖ = (11 + 5 * Real.sqrt 5) / 2 := by
  rw [div_eq_iff (norm_ne_zero_iff.mpr (d_ne (by decide)))]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  apply Complex.ofReal_injective
  push_cast
  rw [mul_pow, ← Complex.mul_conj',d_conj, d_pair (by decide),
    ← Complex.mul_conj', d_conj, d_pair (by decide), S_one,S_two]
  grind [sqrt_sq]

lemma d_product :
    d 1 * d (-1) * (d 2 * d (-2)) = 125 * 121 := by
  rw [d_pair (by decide), d_pair (by decide),S_one,S_two]
  grind [sqrt_sq]

/-- Calibration ratios, twisted central value divided by the real period v. -/
def c (j : Five) : ℂ :=
  2 * W (z j) / G j

lemma c_times {j} (h : j ≠ 0) : c j * d j = 10 := by
  rw [d_eq,c,show (10:ℂ) = 2 * 5 by norm_num, ← PW h]
  have := G_ne h
  field_simp

lemma c_ne {j} (h : j ≠ 0) : c j ≠ 0 :=
  left_ne_zero_of_mul (by rw [c_times h]; norm_num)

lemma prod_nonzero {A : Type*} [CommMonoid A] (f : Five → A) :
    (∏ j ∈ Finset.univ.erase 0, f j) = f 1 * f (-1) * (f 2 * f (-2)) := by
  rw [show (Finset.univ.erase (0 : Five)) = {1,-1,2,-2} from by decide,
    Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),
    Finset.prod_singleton,mul_assoc]

lemma prod_c :
    (∏ j ∈ Finset.univ.erase 0, c j) = 80 / 121 := by
  have h : (∏ j ∈ Finset.univ.erase 0, c j * d j) = 10 ^ 4 :=
    (Finset.prod_congr rfl (fun j hj => c_times (Finset.mem_erase.mp hj).1)).trans (by
      rw [Finset.prod_const]; rfl)
  rw [Finset.prod_mul_distrib, prod_nonzero d,
    d_product] at h
  linear_combination h / (125 * 121)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
