module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Factors
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Convolution

/-!
From the Weil bounds and the identification of local factors to absolute
convergence and the Euler product of the Mathlib L-series. We extend the
two local inverse roots separately as completely multiplicative
functions and take their Dirichlet convolution.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open ArithmeticFunction Polynomial

namespace Two

variable (a : Nat.Primes → ℂ)

/-- Completely multiplicative extension. -/
private def ext : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod
    (fun p k => (if h : p.Prime then a ⟨p,h⟩ else 1)^k)
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [_root_.ite_eq_right (mul_ne_zero hm hn), _root_.ite_eq_right hm, _root_.ite_eq_right hn,
      Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ => pow_add _)

private theorem ext_apply (p : Nat.Primes) : ext a p.val = a p := by
  simp [ext,p.prop.ne_zero,Finsupp.prod_single_index,p.prop]

private def fn : ArithmeticFunction ℂ := ⟨ext a,map_zero _⟩

private theorem mult : IsMultiplicative (fn a) :=
  ⟨map_one (ext a), fun {_ _} _ => map_mul (ext a) _ _⟩

private theorem norm (ha : ∀ p, ‖a p‖ ≤ Real.sqrt p.val) (n : ℕ) :
    ‖ext a n‖ ≤ Real.sqrt n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    rw [map_pow,norm_pow, Nat.cast_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul (by positivity), mul_comm (_:ℝ),
      Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow,
      show ext a p = _ from ext_apply a ⟨p,hp⟩]
    exact pow_le_pow_left₀ (by positivity) (ha _) n
  | coprime m n _ _ _ hm hn =>
    rw [map_mul,norm_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    gcongr

private theorem summable (ha : ∀ p, ‖a p‖ ≤ Real.sqrt p.val)
    {s : ℂ} (hs : 3/2 < s.re) : LSeriesSummable (fn a) s := by
  apply LSeriesSummable_of_isBigO_rpow hs
  apply Asymptotics.IsBigO.of_bound 1
  refine Filter.Eventually.of_forall fun n => ?_
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    show (3:ℝ)/2-1=1/2 by norm_num, ← Real.sqrt_eq_rpow]
  exact norm a ha n

private def term (s : ℂ) : ℕ →*₀ ℂ where
  toFun := LSeries.term (fn a) s
  map_zero' := by simp
  map_one' := by simp [(mult a).map_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have e : (↑m * ↑n : ℂ)^s = (↑m : ℂ)^s * (↑n : ℂ)^s := by
      exact_mod_cast Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s
    simp only [LSeries.term_def, _root_.ite_eq_right (mul_ne_zero hm hn), _root_.ite_eq_right hm, _root_.ite_eq_right hn,
      Nat.cast_mul, e, div_mul_div_comm]
    exact congrArg (· / _) (map_mul (ext a) m n)

private theorem prod (ha : ∀ p, ‖a p‖ ≤ Real.sqrt p.val)
    {s : ℂ} (hs : 3/2 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - a p * (p.val : ℂ)^(-s))⁻¹)
      (LSeries (fn a) s) := by
  have h : Summable (term a s) := summable a ha hs
  apply (EulerProduct.eulerProduct_completely_multiplicative_hasProd h.norm).congr_fun
  intro p
  change _ = (1 - LSeries.term (fn a) s p.val)⁻¹
  rw [LSeries.term_def, _root_.ite_eq_right p.prop.ne_zero, Complex.cpow_neg, ← ext_apply a p,
    ← div_eq_mul_inv]
  rfl

private theorem coeff (p : Nat.Primes) (n : ℕ) :
    PowerSeries.coeff n (localSeries p (fn a)) = a p ^ n := by
  rw [localSeries_coeff, ← ext_apply a p]
  exact map_pow (ext a) _ _

private theorem inv (p : Nat.Primes) :
    ((1 - C (a p) * X : ℂ[X]) : PowerSeries ℂ) * localSeries p (fn a) = 1 := by
  push_cast
  rw [sub_mul, one_mul, mul_assoc]
  ext (_|n)
  · rw [map_sub, coeff]; simp
  · rw [map_sub, coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff, pow_succ']
    simp

variable (b : Nat.Primes → ℂ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
variable (h : ∀ p,
    (factor W p).map (algebraMap ℤ ℂ) = (1 - C (a p)*X)*(1 - C (b p)*X))

private theorem inv_complex (p : Nat.Primes) :
    localSeries p (W.LFunction : ArithmeticFunction ℂ) *
      ((factor W p).map (algebraMap ℤ ℂ) : PowerSeries ℂ) = 1 := by
  let m := PowerSeries.map (algebraMap ℤ ℂ)
  have f : localSeries p (W.LFunction : ArithmeticFunction ℂ) = m (localSeries p W.LFunction) := by
    ext n
    rw [localSeries_coeff,PowerSeries.coeff_map,localSeries_coeff]
    rfl
  have g : ((factor W p).map (algebraMap ℤ ℂ) : PowerSeries ℂ) = m (factor W p) := by
    ext n
    rw [coeff_coe, coeff_map, PowerSeries.coeff_map, coeff_coe]
  rw [f, g, mul_comm, ← map_mul, localSeries_inv, map_one]

include h

private theorem conv : (W.LFunction : ArithmeticFunction ℂ) = fn a * fn b := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (multiplicative W).intCast _ ((mult a).mul (mult b))).mpr
  intro p n hp
  let q : Nat.Primes := ⟨p,hp⟩
  change _ = (fn a * fn b) (q.val^n)
  rw [← localSeries_coeff q, ← localSeries_coeff q]
  refine congrArg _ (left_inv_eq_right_inv (inv_complex W q) ?_)
  rw [map_mul,h,Polynomial.coe_mul,mul_mul_mul_comm,inv,inv,one_mul]

private theorem result
    (ha : ∀ p, ‖a p‖ ≤ Real.sqrt p.val)
    (hb : ∀ p, ‖b p‖ ≤ Real.sqrt p.val)
    {s : ℂ} (hs : 3/2 < s.re) :
    LSeriesSummable ((↑) ∘ W.LFunction) s ∧
      HasProd (fun p => (((factor W p).map (algebraMap ℤ ℂ)).eval
        ((p.val : ℂ)^(-s)))⁻¹) (W.LSeries s) := by
  have A := summable a ha hs
  have B := summable b hb hs
  constructor
  · change LSeriesSummable (W.LFunction : ArithmeticFunction ℂ) s
    rw [conv a b W h]
    exact LSeriesSummable_mul A B
  change HasProd _ (LSeries (W.LFunction : ArithmeticFunction ℂ) s)
  rw [conv a b W h, LSeries_mul' A B]
  apply ((prod a ha hs).mul (prod b hb hs)).congr_fun
  intro p
  rw [h, eval_mul, mul_inv]
  simp

end Two

section Frobenius

/-- Characteristic polynomial of geometric Frobenius in degree ≤2,
with weights at most -1. -/
structure Small (p : Nat.Primes) (P : ℂ[X]) : Prop where
  monic : P.Monic
  degree : P.natDegree ≤ 2
  root (x) : x ∈ P.roots → ‖x‖ ≤ (p.val : ℝ)^((-1:ℝ)/2)

/-- Shift L(s) = Euler.L(s-1): classical factor from geometric Frobenius. -/
@[expose] def inflate (p : Nat.Primes) (P : ℂ[X]) : ℂ[X] :=
  P.reverse.comp (C (p.val : ℂ) * X)

private theorem reverse_one : (1 : ℂ[X]).reverse = 1 := by
  simpa using reverse_C (1:ℂ)

private theorem reverse_factor (a : ℂ) :
    (X - C a).reverse = 1 - C a*X := by
  have x : (X : ℂ[X]).reverse = 1 := by simpa [reverse_one] using reverse_mul_X (1:ℂ[X])
  rw [sub_eq_add_neg, ← map_neg, reverse_add_C, x]
  simp [sub_eq_add_neg]

private theorem Small.two {p : Nat.Primes} {P : ℂ[X]} (h : Small p P) :
    ∃ a b : ℂ, inflate p P = (1-C a*X)*(1-C b*X) ∧
      ‖a‖ ≤ Real.sqrt p.val ∧ ‖b‖ ≤ Real.sqrt p.val := by
  have z : ‖(0:ℂ)‖ ≤ Real.sqrt p.val := by simp
  have pos : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  have bd (x) (hx : x ∈ P.roots) : ‖x*(p.val:ℂ)‖ ≤ Real.sqrt p.val := by
    rw [norm_mul, Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_right (h.root x hx) pos.le).trans
    rw [← Real.rpow_add_one pos.ne', Real.sqrt_eq_rpow]
    norm_num
  have comp (x : ℂ) :
      (X-C x).reverse.comp (C (p.val : ℂ)*X) = 1 - C (x*p.val)*X := by
    rw [reverse_factor, sub_comp, one_comp, mul_comp, C_comp, X_comp, map_mul,mul_assoc]
  unfold inflate
  have eq := (IsAlgClosed.splits P).eq_prod_roots_of_monic h.monic
  have d := (IsAlgClosed.splits P).natDegree_eq_card_roots ▸ h.degree
  rcases show P.roots.card = 0 ∨ P.roots.card = 1 ∨ P.roots.card = 2 by omega with e|e|e
  · rw [Multiset.card_eq_zero] at e
    simp [e] at eq
    exact ⟨0,0, by simp [eq,reverse_one],z,z⟩
  · obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp e
    simp [hx] at eq
    refine ⟨_,0, ?_, bd x (by simp [hx]), z⟩
    rw [eq,comp]
    simp
  · obtain ⟨x,y,hxy⟩ := Multiset.card_eq_two.mp e
    simp [hxy] at eq
    refine ⟨_,_, ?_,bd x (by simp [hxy]),bd y (by simp [hxy])⟩
    rw [eq, reverse_mul_of_domain, mul_comp, comp, comp]

/-- Compare with the Euler product from geometric Frobenius. -/
theorem euler_product (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : Nat.Primes → ℂ[X]) (h : ∀ p, Small p (P p))
    (hp : ∀ p, (factor W p).map (algebraMap ℤ ℂ) = inflate p (P p))
    (s : ℂ) (hs : 3/2 < s.re) :
    LSeriesSummable ((↑) ∘ W.LFunction) s ∧
      W.LSeries s = ∏' p, ((P p).reverse.eval ((p.val : ℂ)^(-(s-1))))⁻¹ := by
  choose a b e ha hb using fun p => (h p).two
  obtain ⟨u,v⟩ := Two.result a b W (fun p => (hp p).trans (e p)) ha hb hs
  refine ⟨u, (v.congr_fun ?_).tprod_eq.symm⟩
  intro p
  rw [hp, inflate, eval_comp, eval_mul, eval_C, eval_X, show -(s-1) = 1 + -s by ring,
    Complex.cpow_add _ _ (by exact_mod_cast p.prop.ne_zero), Complex.cpow_one]

end Frobenius

private theorem inflate_expansion (p : Nat.Primes) (P : ℂ[X]) (h : Small p P) :
    inflate p P =
      let q := (p.val : ℂ)
      let b := P.reverse.coeff 2
      1 - C (q - P.eval 1*q + b*q) * X + C (b*q*q) * X^2 := by
  have d := P.reverse_natDegree_le.trans h.degree
  have e := P.reverse.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  simp [Finset.sum_range_succ,coeff_zero_reverse,h.monic.leadingCoeff] at e
  have v : P.eval 1 = P.reverse.eval 1 := by
    let := invertibleOfNonzero (one_ne_zero' ℂ)
    simpa using (P.eval₂_reverse_mul_pow (RingHom.id ℂ) 1).symm
  rw [e] at v
  simp only [eval_add,eval_one,eval_mul,eval_C,eval_X,eval_pow,one_pow,mul_one] at v
  unfold inflate
  conv_lhs => rw [e]
  dsimp only
  rw [v]
  simp only [add_comp,mul_comp,one_comp,X_comp,C_comp,pow_comp,map_add,map_sub,map_mul,map_one]
  ring

/-- To recover the shifted Euler polynomial from point counts it suffices
to know its evaluation at one and second reversed coefficient. -/
theorem count_eq_inflate {F : Type} [Field F] (W : WeierstrassCurve F)
    (p : Nat.Primes) (hq : Nat.card F = p.val)
    (P : ℂ[X]) (h : Small p P)
    (he : P.eval 1 = (Nat.card W.toAffine.Point : ℂ) / p.val)
    (hgood : W.Δ ≠ 0 → P.natDegree = 2 ∧ P.coeff 0 = (p.val : ℂ)⁻¹)
    (hbad : W.Δ = 0 → P.natDegree ≤ 1) :
    (count W).map (algebraMap ℤ ℂ) = inflate p P := by
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [inflate_expansion p P h]
  dsimp only [count]
  rw [hq, he, div_mul_cancel₀ _ hp]
  split
  · rename_i hw
    obtain ⟨d,e⟩ := hgood hw
    rw [coeff_reverse, d, revAt_le le_rfl, tsub_self, e, inv_mul_cancel₀ hp]
    simp
    ring
  · rename_i hw
    have d := P.reverse_natDegree_le.trans (hbad (not_not.mp hw))
    rw [coeff_eq_zero_of_natDegree_lt (show P.reverse.natDegree < 2 by omega)]
    simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
