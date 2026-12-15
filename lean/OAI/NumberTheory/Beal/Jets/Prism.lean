module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Beal.Jets

variable (p : Nat.Primes) (E : Type) [Field E] [NumberField E]

scoped instance : Fact (Nat.Prime p) := ⟨p.prop⟩

/-- Shift and branch labels. -/
abbrev Slot := ℕ × (E →+* ℂ_[p])

/-- `A_inf ⊗ 𝓞 E` arithmetic data for local jets. -/
structure Prism where
  /-- Coefficient ring. -/
  R : Type
  [ring : CommRing R]
  /-- Arithmetic constants. -/
  of : 𝓞 E →+* R
  /-- Evaluation at each Frobenius shift and branch. -/
  ev : Slot p E → R →+* ℂ_[p]
  ev_of (i) (x : 𝓞 E) : ev i (of x) = i.2 x
  norm_ev_le_one (i) (x : R) : ‖ev i x‖ ≤ 1
  /-- Submonoid of Teichmüller representatives. -/
  isTeich : R → Prop
  teich_zero : isTeich 0
  teich_one : isTeich 1
  teich_mul {x y} : isTeich x → isTeich y → isTeich (x * y)
  teich_ne {x} : isTeich x → x ≠ 0 → ∀ i, ev i x ≠ 0
  teich_consistent {x} (hx : isTeich x) (s n : ℕ) (σ τ) :
    ev (s+n, τ) x = (ev (s, σ) x) ^ (p.val ^ n)
  /-- Choice of Teichmüller lift for elements of the closed unit ball. -/
  teich : ℕ → ℂ_[p] → R
  isTeich_teich (s x) : isTeich (teich s x)
  ev_teich (s σ x) : ‖x‖ ≤ 1 → ev (s, σ) (teich s x) = x
  /-- Shifted Fontaine kernel generator; prime factored by `eta`. -/
  xi : ℕ → R
  xi_def (s) : xi s = p.val - teich s p.val
  eta : Slot p E → R
  xi_eq_prod (s) : xi s = ∏ σ, eta (s, σ)
  xi_regular (s) : xi s ∈ nonZeroDivisors _
  ker (i x) : ev i x = 0 ↔ eta i ∣ x
  ev_eta_ne {i j} : i ≠ j → ev i (eta j) ≠ 0
  /-- First-order error. -/
  D : ℂ_[p] → ℂ_[p]
  D_zero : D 0 = 0
  D_add (x y) : ‖D (x+y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  D_mul (x y) : ‖D (x*y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
  /-- First-order comparison, cleared with a bracket killing denominators.
  The variable `x` can be a projective coordinate; `a,b` clear its arithmetic denominator. -/
  clear (i : Slot p E) (a b : 𝓞 E) (x z : ℂ_[p]) (hx : ‖x‖ ≤ 1)
      (hz : ‖z‖ ≤ 1) (h : ‖z * D x‖ ≤ 1)
      (he : i.2 b = i.2 a * x) :
    eta i ^ 2 ∣ teich i.1 z * of b -
      of a * (teich i.1 z * teich i.1 x + xi i.1 * teich i.1 (z * D x))
  /-- Discriminant ≤ squared product of contacts (in valuation notation). -/
  contact_discr [LinearOrder (E →+* ℂ_[p])] (s) :
    Real.log ‖(discr E : ℂ_[p])‖ ≥
      2 * ∑ σ, ∑ τ ∈ Finset.univ.filter (· < σ), Real.log ‖ev (s, σ) (eta (s, τ))‖
  contact_unram (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) {σ τ} (hne : σ ≠ τ) :
    ‖ev (s, σ) (eta (s, τ))‖ = 1
  contact_frob (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) (σ τ : E →+* ℂ_[p])
      (hf : ∀ x : 𝓞 E, ‖τ x - σ x ^ p.val‖ < 1) :
    ‖ev (s + 1, τ) (eta (s, σ))‖ = ‖(p.val : ℂ_[p])‖

attribute [instance] Prism.ring

namespace Prism

variable {p E} (P : Prism p E)

/-- The normalized valuation at a given slot. Defined as 0 at the kernel by convention. -/
def w (i : Slot p E) (x : P.R) : ℝ := -Real.log ‖P.ev i x‖ / p.val ^ i.1

lemma w_nonneg (i : Slot p E) (x : P.R) : 0 ≤ P.w i x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (P.norm_ev_le_one ..)))
    (by positivity)

@[simp] lemma w_one (i : Slot p E) : P.w i 1 = 0 := by
  simp [w]

lemma w_mul {i : Slot p E} {x y : P.R} (hx : P.ev i x ≠ 0) (hy : P.ev i y ≠ 0) :
    P.w i (x * y) = P.w i x + P.w i y := by
  unfold w
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
    neg_add, add_div]

@[simp] lemma w_pow (i : Slot p E) (x : P.R) (n : ℕ) :
    P.w i (x ^ n) = n * P.w i x := by
  unfold w
  rw [map_pow, norm_pow, Real.log_pow, ← mul_div_assoc, mul_neg]

lemma teich_w {x} (hx : P.isTeich x) (i j : Slot p E) :
    P.w i x = P.w j x := by
  obtain ⟨s,σ⟩ := i
  obtain ⟨n,τ⟩ := j
  unfold w
  dsimp
  rw [← zero_add s, ← zero_add n,
    P.teich_consistent hx _ _ σ, P.teich_consistent hx _ _ σ]
  simp
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  field_simp

lemma eta_dvd_xi (i : Slot p E) : P.eta i ∣ P.xi i.1 := by
  rw [P.xi_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.2)

lemma eta_regular (i : Slot p E) : P.eta i ∈ nonZeroDivisors _ := by
  obtain ⟨y, hy⟩ := P.eta_dvd_xi i
  have := P.xi_regular i.1
  rw [hy, mul_mem_nonZeroDivisors] at this
  exact this.1

@[simp] lemma ev_eta_self (i : Slot p E) : P.ev i (P.eta i) = 0 := (P.ker ..).mpr dvd_rfl

lemma eta_prime (i : Slot p E) : Prime (P.eta i) := by
  have : Nontrivial P.R := (P.ev i).domain_nontrivial
  refine ⟨nonZeroDivisors.ne_zero (P.eta_regular _), ?_, fun a b => ?_⟩
  · exact fun h => (h.map (P.ev i)).ne_zero (P.ev_eta_self _)
  · simp only [← P.ker, map_mul, mul_eq_zero]
    exact id

lemma teich_pow {x} (hx : P.isTeich x) (n : ℕ) : P.isTeich (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using P.teich_one
  | succ n ih => rw [pow_succ]; exact P.teich_mul ih hx

lemma teich_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (h : ∀ i ∈ s, P.isTeich (x i)) :
    P.isTeich (∏ i ∈ s, x i) :=
  Finset.prod_induction x P.isTeich (fun _ _ => P.teich_mul) P.teich_one h

lemma w_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (i)
    (h : ∀ j ∈ s, P.ev i (x j) ≠ 0) :
    P.w i (∏ j ∈ s, x j) = ∑ j ∈ s, P.w i (x j) := by
  unfold w
  rw [map_prod, norm_prod, Real.log_prod (fun j hj => norm_ne_zero_iff.mpr (h j hj)),
    ← Finset.sum_neg_distrib, Finset.sum_div]

/-- Clear a scalar simultaneously modulo powers of any selected branch parameters,
at controlled cost equal to the sum of its valuations there (with multiplicities). -/
lemma common_teich {ι : Type*} (s : Finset ι) (f : ι → Slot p E) (n : ℕ) (c : P.R)
    (h : ∀ i ∈ s, P.ev (f i) c ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      (∀ j, P.w j z = n * ∑ i ∈ s, P.w (f i) c) ∧
      (∏ i ∈ s, P.eta (f i)) ^ n ∣ z - c * b := by
  let t (i : ι) := P.teich (f i).1 (P.ev (f i) c)
  have tt i : P.isTeich (t i) := P.isTeich_teich ..
  have et i : P.ev (f i) (t i) = P.ev (f i) c :=
    P.ev_teich _ (f i).2 _ (P.norm_ev_le_one ..)
  have nt j i (hi : i ∈ s) : P.ev j (t i) ≠ 0 := by
    apply P.teich_ne (tt i)
    intro h0
    exact h i hi ((et i).symm.trans (by rw [h0, map_zero]))
  obtain ⟨b, hb⟩ : c ∣ (∏ i ∈ s, t i) ^ n - (∏ i ∈ s, (t i - c)) ^ n := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    simp [map_prod]
  refine ⟨(∏ i ∈ s, t i) ^ n, b, P.teich_pow (P.teich_prod s t (fun i _ => tt i)) _, ?_, ?_, ?_⟩
  · intro h0
    let i : Slot p E := (0, Classical.ofNonempty)
    have := congrArg (P.ev i) h0
    rw [map_pow, map_prod, map_zero] at this
    exact (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (nt i))) this
  · intro j
    rw [w_pow, P.w_prod s t j (nt j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.teich_w (tt i) j (f i)]
    simp [w, et]
  · rw [← hb, sub_sub_cancel]
    refine pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => ?_)) _
    rw [← P.ker, map_sub, et, sub_self]

open scoped Classical

/-- Product of all shifted branch parameters at that shift except one. -/
def coeta (i : Slot p E) : P.R := ∏ τ ∈ Finset.univ.erase i.2, P.eta (i.1, τ)

lemma coeta_mul (i) : P.coeta i * P.eta i = P.xi i.1 := by
  rw [mul_comm, P.xi_eq_prod]
  exact Finset.mul_prod_erase _ (fun τ => P.eta (i.1, τ)) (Finset.mem_univ i.2)

lemma ev_coeta_self (i) : P.ev i (P.coeta i) ≠ 0 := by
  rw [coeta, map_prod, Finset.prod_ne_zero_iff]
  intro τ hτ
  refine P.ev_eta_ne fun h => (Finset.mem_erase.mp hτ).1 ?_
  exact (congrArg Prod.snd h).symm

lemma ev_coeta_other {σ τ : E →+* ℂ_[p]} (h : σ ≠ τ) (s) :
    P.ev (s, σ) (P.coeta (s, τ)) = 0 := by
  rw [P.ker]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

/-- A Bézout certificate up to Teichmüller loss, for recombining jets. -/
lemma bezout (s : ℕ) (c : P.R) (hc : ∀ σ, P.ev (s, σ) c ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      P.xi s ^ n ∣ z - ∑ σ, P.coeta (s, σ) ^ n * c * b := by
  let x := ∑ σ, P.coeta (s, σ) ^ n * c
  have hx σ : P.ev (s, σ) x ≠ 0 := by
    unfold x
    rw [map_sum, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
    · rw [map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ (P.ev_coeta_self _)) (hc _)
    · rintro τ _ h
      rw [map_mul, map_pow, P.ev_coeta_other (Ne.symm h), zero_pow hn, zero_mul]
  obtain ⟨z, b, hz, hnz, _, hd⟩ := P.common_teich Finset.univ (fun σ => (s, σ)) n x (fun σ _ => hx σ)
  refine ⟨z, b, hz, hnz, ?_⟩
  rw [P.xi_eq_prod, ← Finset.sum_mul]
  exact hd

end Prism
end OAI.NumberTheory.Beal.Jets
