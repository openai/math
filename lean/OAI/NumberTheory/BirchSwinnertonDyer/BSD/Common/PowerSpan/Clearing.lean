module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Filter MvPolynomial
open scoped Pointwise

namespace PowerSpan

variable {ι : Type*}
variable (K : Type*) [CommRing K]

section Basic

variable {B : Type*} [CommRing B] [Algebra K B]

abbrev hull (x : ι → B) : Submodule K B :=
  Submodule.span K (Set.range x)

lemma mem (x : ι → B) (i : ι) : x i ∈ hull K x :=
  Submodule.subset_span (Set.mem_range_self _)

lemma pow_hull (x : ι → B) (n : ℕ) :
    hull K x ^ n = hull K (fun w : Fin n → ι => ∏ i, x (w i)) := by
  rw [hull, Submodule.span_pow, hull]
  congr 1
  ext a
  rw [Set.mem_pow_iff_prod]
  constructor
  · rintro ⟨f,h,rfl⟩
    choose w hw using h
    exact ⟨w, by simp [hw]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨fun i => x (w i), fun i => ⟨_,rfl⟩,rfl⟩

lemma mul_hull {κ : Type*} (x : ι → B) (y : κ → B) :
    hull K x * hull K y = hull K (fun a : ι × κ => x a.1 * y a.2) := by
  rw [hull, hull, Submodule.span_mul_span, hull]
  congr 1
  ext a
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩

lemma mem_pow_iff (x : ι → B) (n : ℕ) (a : B) :
    a ∈ hull K x ^ n ↔
      ∃ p : MvPolynomial ι K, p.IsHomogeneous n ∧ aeval x p = a := by
  have : hull K x ^ n = (homogeneousSubmodule ι K n).map (aeval x).toLinearMap := by
    rw [← homogeneousSubmodule_one_pow, Submodule.map_pow,
      homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp,
      show (aeval (R := K) x).toLinearMap ∘ X = x from funext fun _ => aeval_X ..]
  rw [this]
  exact Submodule.mem_map

variable {K}

/-- Clear the coordinates one by one. In high degrees, coordinatewise clearing
implies actual membership. Proof: gather the homogeneous polynomials satisfying
the hypothesis and take a finite subset generating their ideal; each generator times
any monomial of sufficiently high degree satisfies the conclusion. -/
lemma eventually_clear [IsNoetherianRing K] [Finite ι] (x : ι → B) (T : Submodule K B) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ y ∈ hull K x ^ (d + n),
      (∀ i, ∃ k : ℕ, x i ^ k * y ∈ T * hull K x ^ (n + k)) →
      y ∈ T * hull K x ^ n := by
  let V := hull K x
  let S : Set (MvPolynomial ι K) := {p | ∃ n, p.IsHomogeneous (d+n) ∧
    ∀ i, ∃ k : ℕ, x i ^ k * aeval x p ∈ T * V ^ (n + k)}
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (IsNoetherian.noetherian (Ideal.span S))
  let P (p : MvPolynomial ι K) (n : ℕ) :=
    ∀ q, aeval x (homogeneousComponent (d+n) (q*p)) ∈ T * V ^ n
  suffices h : ∀ p ∈ S, ∀ᶠ n in atTop, P p n by

    filter_upwards [(eventually_all_finite t.finite_toSet).mpr (fun p hp => h p (ht hp))]
      with n hn y hy hy'
    obtain ⟨p,hp,rfl⟩ := (mem_pow_iff ..).mp hy
    have hpt : p ∈ Submodule.span (MvPolynomial ι K) (t : Set _) :=
      he ▸ Submodule.subset_span (show p ∈ S from ⟨n,hp,hy'⟩)
    have : P p n := Submodule.span_induction
      (p := fun p _ => P p n)
      (fun p hp => hn p hp)
      (fun q => by simp)
      (fun _ _ _ _ h h' q => by rw [mul_add, map_add, map_add]; exact add_mem (h q) (h' q))
      (fun c _ _ h q => by rw [smul_eq_mul, ← mul_assoc]; exact h _)
      hpt
    simpa only [one_mul, homogeneousComponent_eq_self hp] using this 1
  let : Fintype ι := Fintype.ofFinite ι
  rintro p ⟨m,hp,h⟩
  choose k hk using h
  filter_upwards [eventually_gt_atTop (m + ∑ i, k i)] with n hn q
  induction q using MvPolynomial.induction_on' with
  | add q r hq hr => rw [add_mul, map_add, map_add]; exact add_mem hq hr
  | monomial e c =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_monomial c rfl).mul hp)]
    split_ifs with he
    swap
    · rw [map_zero]; exact zero_mem _
    have : ∃ i, k i ≤ e i := by
      by_contra! hi
      have : e.degree ≤ ∑ i, k i := by rw [Finsupp.degree_eq_sum]; exact Finset.sum_le_sum fun i _ => (hi i).le
      omega
    obtain ⟨i,hi⟩ := this
    obtain ⟨e,rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
    rw [map_add, Finsupp.degree_single] at he
    have hm : monomial (Finsupp.single i (k i) + e) c = X i ^ k i * monomial e c := by
      rw [X_pow_eq_monomial, _root_.MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hm, mul_right_comm, map_mul, map_mul, map_pow, aeval_X,
      show n = m + k i + e.degree by omega, pow_add _ _ e.degree, ← mul_assoc]
    exact Submodule.mul_mem_mul (hk i) ((mem_pow_iff ..).mpr ⟨_, isHomogeneous_monomial _ rfl, rfl⟩)

end Basic

variable {E : Type*} [Field E] [Algebra K E]

/-- The subalgebra on a projective coordinate chart: concretely we use all
values whose denominator can be cleared by a power of this coordinate. -/
def chart (x : ι → E) (i : ι) : Subalgebra K E where
  carrier := {r | ∀ᶠ n : ℕ in atTop, x i ^ n * r ∈ hull K x ^ n}
  zero_mem' := Eventually.of_forall fun n => by simp
  one_mem' := Eventually.of_forall fun n => by
    rw [mul_one]; exact Submodule.pow_mem_pow _ (mem K x i) _
  add_mem' hr hs := (hr.and hs).mono fun n h => by rw [mul_add]; exact add_mem h.1 h.2
  mul_mem' hr hs := by
    obtain ⟨m, hm⟩ := hr.exists
    obtain ⟨k, hk⟩ := eventually_atTop.mp hs
    filter_upwards [eventually_ge_atTop (m+k)] with n hn
    obtain ⟨d,rfl⟩ := exists_add_of_le (show m ≤ n by omega)
    rw [pow_add, pow_add, mul_mul_mul_comm]
    exact Submodule.mul_mem_mul hm (hk d (by omega))
  algebraMap_mem' a := Eventually.of_forall fun n => by
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (mem K x i) _)

lemma chart_mem (x : ι → E) (i : ι) (h : x i ≠ 0) (j : ι) :
    (x i)⁻¹ * x j ∈ chart K x i := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ, pow_succ, mul_assoc, mul_inv_cancel_left₀ h]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (mem K x i) _) (mem K x j)

variable {K}

lemma clear_mem (x : ι → E) (i : ι) (n : ℕ) {y : E}
    (h : ((x i)⁻¹)^n * y ∈ chart K x i) :
    ∃ k : ℕ, x i ^ k * y ∈ hull K x ^ (n+k) := by
  by_cases hi : x i = 0
  · exact ⟨1, by simp [hi]⟩
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  refine ⟨m, ?_⟩
  convert hm (n + m) (by omega) using 1
  rw [pow_add, mul_comm (x i ^ n), mul_assoc, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hi)]

lemma clear_of_ideal {κ : Type*} (x : ι → E) (i : ι) (d n : ℕ)
    (t : κ → E) (y : E)
    (s : κ → chart K x i) (r : chart K x i)
    (hs : ∀ j, (s j : E) = ((x i)⁻¹)^d * t j)
    (hr : (r : E) = ((x i)⁻¹)^(d+n) * y)
    (h : r ∈ Ideal.span (Set.range s)) :
    ∃ k : ℕ, x i ^ k * y ∈ hull K t * hull K x ^ (n+k) := by
  by_cases hi : x i = 0
  · exact ⟨1, by simp [hi]⟩
  have h' : ∀ a : chart K x i, ∀ᶠ m : ℕ in atTop,
      x i ^ (d + m) * (a * r : E) ∈ hull K t * hull K x ^ m := by
    clear hr
    induction h using Submodule.span_induction with

    | mem r hr =>
      obtain ⟨j,rfl⟩ := hr
      intro a
      have ha : ∀ᶠ m : ℕ in atTop, x i ^ m * (a:E) ∈ hull K x ^ m := a.property
      filter_upwards [ha] with m hm
      rw [hs, pow_add, mul_comm (a:E), mul_mul_mul_comm, inv_pow,
        mul_inv_cancel_left₀ (pow_ne_zero _ hi)]
      exact Submodule.mul_mem_mul (mem K t j) hm
    | zero => intro; exact Eventually.of_forall fun m => by simp
    | add r r' _ _ h h' =>
      intro a
      filter_upwards [h a, h' a] with _ h h'
      simpa [mul_add] using add_mem h h'
    | smul c r _ h =>
      intro a
      simpa [mul_assoc] using h (a * c)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (h' 1)
  refine ⟨k, ?_⟩
  convert hk (n + k) (by omega) using 1
  rw [Subalgebra.coe_one, one_mul, hr, ← add_assoc, pow_add _ _ k, mul_comm (x i ^ (d+n)),
    mul_assoc, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hi)]

end PowerSpan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
