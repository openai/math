module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Blend.Blend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Coefficients
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import Mathlib.NumberTheory.Real.Irrational

/-!
# Euler and Dirichlet coefficients

Using dimension, determinant (from Weil pairing), point count identity
and weights, get the polynomial and integrality formulas. This supplies
the numerical hypotheses of the Dirichlet-series calculations ("Blend");
we get 'an' with its Hecke recursions and Euler product.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors

open Nat (Primes)
open Polynomial Filter Module

variable (E : EC ℚ) (q : Primes)

theorem degree_le : E.degree q ≤ 2 := by
  simpa only [degree, E.dim_eq_one, mul_one] using E.euler_degree (ratPlace q)

section

variable {p q : Primes} (hp : p ≠ q)
include hp

theorem degree_eq_finrank :
    E.degree q = finrank ℚ_[p] (inertiaSpace (E.ρV p) (ratPlace q).inertia) := by
  let := padicComplex p
  rw [degree, E.eulerCompatible.eq_map_frobPoly _ p hp,
    natDegree_map_eq_of_injective (algebraMap ℚ_[p] ℂ).injective, frobPoly_eq,
    LinearMap.charpoly_natDegree]

omit hp in
lemma full_space_iff {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (ρ : Representation k G V) (H : Subgroup G) :
    finrank k (inertiaSpace ρ H) = finrank k V ↔ H ≤ ρ.ker := by
  constructor
  · intro h g hg
    rw [MonoidHom.mem_ker]
    ext x
    have hx : x ∈ inertiaSpace ρ H := by
      rw [Submodule.eq_top_of_finrank_eq h]; exact Submodule.mem_top
    exact hx ⟨g,hg⟩
  · intro h
    have : inertiaSpace ρ H = ⊤ := top_unique fun _ _ g => DFunLike.congr_fun (h g.property) _
    rw [this, finrank_top]

lemma full_iff : E.degree q = 2 ↔ (ratPlace q).inertia ≤ (E.ρV p).ker := by
  rw [← full_space_iff, E.finrank_Vp_eq_two, degree_eq_finrank E hp]

lemma det_F :
    LinearMap.det (E.ρV p (ratPlace q).arithFrob) = q.val := by
  rw [E.det_ρV, cyc_arithFrob _ hp.symm, map_natCast]
  rfl

lemma det_geo :
    LinearMap.det (E.ρV p ((ratPlace q).frob true)) = (q.val : ℚ_[p])⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← det_F E hp, ← map_mul, ← map_mul,
    FPlace.frob_true, inv_mul_cancel, map_one, map_one]

end

theorem degree_eventually : ∀ᶠ q in cofinite, E.degree q = 2 := by
  have he : ∀ᶠ q : Primes in cofinite, E.GoodAt (ratPlace q) := E.eventually_goodAt
  filter_upwards [he] with q hq
  obtain ⟨p,hp⟩ := exists_ne q
  exact (full_iff E hp).mpr (E.unram_ρV _ hq p hp)

private lemma constant {q : Primes} (hd : E.degree q = 2) :
    (E.euler (ratPlace q)).coeff 0 = (q.val : ℂ)⁻¹ := by
  obtain ⟨p,hp⟩ := exists_ne q
  let := padicComplex p
  have hd₁ := det_geo E hp
  rw [LinearMap.det_eq_sign_charpoly_coeff, E.finrank_Vp_eq_two, neg_one_sq, one_mul] at hd₁
  rw [E.eulerCompatible.eq_map_frobPoly _ p hp,
    frobPoly_unramified _ _ _ ((full_iff E hp).mp hd),
    coeff_map, hd₁, map_inv₀, map_natCast]

private theorem integral_point :
    ∃ n : ℕ, (q.val : ℂ) * (E.euler (ratPlace q)).eval 1 = n := by
  rw [E.euler_eval_one, E.dim_eq_one, pow_one,
    show (ratPlace q).q = q.val from rfl,
    mul_div_cancel₀ _ (by exact_mod_cast q.prop.ne_zero : (q.val : ℂ) ≠ 0)]
  exact ⟨_,rfl⟩

theorem ap_eq :
    (E.ap q : ℂ) = q.val + (if E.degree q = 2 then 1 else 0) -
      (q.val : ℂ) * (E.euler (ratPlace q)).eval 1 := by
  obtain ⟨n,hn⟩ := integral_point E q
  have hr : q.val * ((E.euler (ratPlace q)).eval 1).re = (n : ℝ) := by
    simpa using congrArg Complex.re hn
  rw [hn, ap, hr, Int.floor_natCast]
  push_cast
  rfl

variable {q}

theorem euler_of_zero (h : E.degree q = 0) : E.euler (ratPlace q) = 1 := by
  simpa [show (E.euler (ratPlace q)).natDegree = 0 from h]
    using (E.eulerCompatible.good.monic (ratPlace q)).as_sum

theorem ap_of_zero (h : E.degree q = 0) : E.ap q = 0 := by
  simpa [h, euler_of_zero E h] using ap_eq E q

theorem euler_of_one (h : E.degree q = 1) :
    E.euler (ratPlace q) = X - C (E.ap q / (q.val:ℂ)) := by
  obtain ⟨a,ha⟩ : ∃ a, E.euler (ratPlace q) = X + C a := by
    refine ⟨(E.euler (ratPlace q)).coeff 0, ?_⟩
    simpa [show (E.euler (ratPlace q)).natDegree = 1 from h]
      using (E.eulerCompatible.good.monic (ratPlace q)).as_sum
  rw [ha, ap_eq, h, ha, sub_eq_add_neg, ← map_neg]
  congr 2
  simp only [eval_add, eval_X, eval_C, _root_.ite_eq_right (by decide : 1 ≠ 2)]
  have : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  field_simp
  ring

theorem euler_of_two (h : E.degree q = 2) :
    E.euler (ratPlace q) = X^2 - C (E.ap q / (q.val:ℂ)) * X + C ((q.val:ℂ)⁻¹) := by
  obtain ⟨a,ha⟩ : ∃ a, E.euler (ratPlace q) = X^2 + (C ((q.val:ℂ)⁻¹) + C a * X) := by
    refine ⟨(E.euler (ratPlace q)).coeff 1, ?_⟩
    simpa [show (E.euler (ratPlace q)).natDegree = 2 from h,
      Finset.sum_range_succ, constant E h] using
      (E.eulerCompatible.good.monic (ratPlace q)).as_sum
  have : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have he : E.ap q / (q.val:ℂ) = -a := by
    rw [ap_eq, h, _root_.ite_eq_left rfl, ha]
    simp only [eval_add, eval_pow, eval_X, eval_C, eval_mul]
    field_simp
    ring
  rw [ha, he, map_neg]
  ring

theorem ap_of_one (h : E.degree q = 1) :
    E.ap q = 1 ∨ E.ap q = -1 := by
  have hq : (0:ℝ) < q.val := by exact_mod_cast q.prop.pos
  have hz : E.ap q / (q.val:ℂ) ∈ (E.euler (ratPlace q)).roots := by
    rw [mem_roots (E.eulerCompatible.good.monic _).ne_zero,
      IsRoot.def, euler_of_one E h]
    simp
  have hw := E.eulerCompatible.weight (ratPlace q) hz
  rw [norm_div, Complex.norm_natCast, Complex.norm_intCast,
    show (ratPlace q).q = q.val from rfl, div_eq_iff hq.ne', div_eq_iff hq.ne'] at hw
  rcases hw with hw|hw
  · exfalso
    apply q.prop.irrational_sqrt
    refine ⟨|(E.ap q : ℚ)|, ?_⟩
    push_cast
    rw [hw]
    rw [← div_eq_inv_mul, div_eq_iff (Real.sqrt_pos_of_pos hq).ne', Real.mul_self_sqrt hq.le]
  · rw [inv_mul_cancel₀ hq.ne', abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hw
    exact_mod_cast hw

variable (q)
open Modular

theorem pair : Blend.Pair q (E.ap q) (E.detCoeff q) := by
  have hd := degree_le E q
  by_cases h : E.degree q = 2
  · rw [detCoeff, _root_.ite_eq_left h]
    exact MatchFactor.pair (euler_of_two E h)
  rw [detCoeff, _root_.ite_eq_right h]
  refine ⟨E.ap q, 0, add_zero _, by simp, ?_, by rw [norm_zero]; positivity⟩
  have hq : (1:ℝ) ≤ q.val := by exact_mod_cast q.prop.pos
  refine le_trans ?_ (Real.one_le_rpow hq (by norm_num))
  by_cases h₀ : E.degree q = 0
  · simp [ap_of_zero E h₀]
  rcases ap_of_one E (show E.degree q = 1 by omega) with he|he <;> simp [he]

theorem ap_sq_lt : E.ap q ^ 2 < (4:ℤ) * q.val := by
  obtain ⟨x,y,hxy,-,hx,hy⟩ := pair E q
  have h := (norm_add_le x y).trans (add_le_add hx hy)
  rw [hxy, Complex.norm_intCast, ← two_mul, ← Real.sqrt_eq_rpow] at h
  refine Int.cast_lt (R := ℝ) |>.mp ?_
  push_cast
  rw [← sq_abs, show (4:ℝ) * q.val = (2 * √(q.val : ℝ))^2 by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring]
  gcongr
  apply h.lt_of_ne
  intro he
  exact q.prop.irrational_sqrt ⟨|(E.ap q : ℚ)|/2, by push_cast; rw [he]; ring⟩

theorem map_eulerPoly :
    (E.eulerPoly q).map (algebraMap ℤ ℂ) =
    (E.euler (ratPlace q)).reverse.comp (C (q.val:ℂ) * X) := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono ?_
  rintro x ⟨-,hx⟩
  change x ≠ 0 at hx
  rw [_root_.Set.mem_ofPred_eq, eval_comp, eval_mul, eval_C, eval_X]
  have hq : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have hne := inv_ne_zero (mul_ne_zero hq hx)
  let := invertibleOfNonzero hne
  have hr := eval₂_reverse_mul_pow (RingHom.id ℂ) (q.val * x)⁻¹ (E.euler (ratPlace q))
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at hr
  apply mul_right_cancel₀ (pow_ne_zero (E.degree q) hne)
  rw [degree, hr, ← degree]
  have h := degree_le E q
  interval_cases hd : E.degree q
  · simp [eulerPoly, detCoeff, hd, ap_of_zero E hd, euler_of_zero E hd]
  · simp [eulerPoly, detCoeff, hd, euler_of_one E hd]
    field_simp
  · simp [eulerPoly, detCoeff, hd, euler_of_two E hd]
    field_simp

theorem D_eq (s : ℂ) :
    E.euler.D (ratPlace q) (s - 1) = aeval ((q.val:ℂ) ^ (-s)) (E.eulerPoly q) := by
  have hq : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  rw [Euler.D, show Euler.q (ratPlace q) = q.val from rfl, aeval_def, ← eval_map,
    map_eulerPoly, eval_comp, eval_mul, eval_C, eval_X, neg_sub, sub_eq_add_neg,
    Complex.cpow_add _ _ hq, Complex.cpow_one]

theorem law : Blend.Law E.ap E.detCoeff E.an := by
  let P (a : ℕ → ℤ) : Prop :=
    a 0 = 0 ∧ a 1 = 1 ∧ ∀ (q : Primes) (n : ℕ),
      a (q.val * n) = E.ap q * a n -
        (if E.degree q = 2 ∧ q.val ∣ n then q.val * a (n / q.val) else 0)
  have h : P E.an := by
    apply Classical.epsilon_spec (p := P)
    obtain ⟨a,ha⟩ := Blend.exists_law (pair E)
    refine ⟨a, ha.zero, ha.one, fun q n => ?_⟩
    rw [ha.recu]
    by_cases hd : E.degree q = 2 <;> simp [detCoeff,hd]
  refine ⟨h.1,h.2.1,fun q n => ?_⟩
  rw [h.2.2]
  by_cases hd : E.degree q = 2 <;> simp [detCoeff,hd]

theorem hasSum_an {s : ℂ} (hs : 3/2 < s.re) :
    HasSum (fun n : ℕ => E.an n / (n:ℂ)^s) (E.L s) := by
  obtain ⟨z,hz,hp⟩ := (law E).euler (pair E) hs
  have he : (-1:ℝ)/2+1 < (s-1).re := by simp; linarith
  suffices z = E.L s by rw [← this]; exact hz
  apply hp.unique
  have eq :
      (fun q : Primes => (1 - E.ap q / (q.val:ℂ)^s +
        E.detCoeff q / ((q.val:ℂ)^s)^2)⁻¹) =
      (fun q => (E.euler.D (ratPlace q) (s-1))⁻¹) := by
    funext q
    simp [D_eq, eulerPoly, Complex.cpow_neg, div_eq_mul_inv]
  rw [eq]
  exact E.eulerCompatible.good.hasProd_L he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors
