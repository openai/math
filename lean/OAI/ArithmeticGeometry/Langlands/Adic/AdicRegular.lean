module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Exactness

/-!
# A completeness lemma for quotients by a regular element

If R is p-adically complete separated, p regular, and ξ is regular mod p,
then R/(ξ) is p-adically complete separated, p regular.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Adic

variable {R S : Type*} [CommRing R] [CommRing S]

lemma isHausdorff_iff_dvd (p : R) : IsHausdorff (Ideal.span {p}) R ↔
    ∀ x, (∀ n : ℕ, p^n ∣ x) → x = 0 := by
  simp only [isHausdorff_iff, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    SModEq.zero, Ideal.mem_span_singleton]

lemma isPrecomplete_iff_dvd (p : R) : IsPrecomplete (Ideal.span {p}) R ↔
    ∀ f : ℕ → R, (∀ {m n}, m ≤ n → p^m ∣ f m - f n) →
      ∃ l, ∀ n, p^n ∣ f n - l := by
  simp only [isPrecomplete_iff, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    SModEq.sub_mem, Ideal.mem_span_singleton]

lemma isPrecomplete_map (I : Ideal R) [IsPrecomplete I R]
    (f : R →+* S) (hf : Function.Surjective f) :
    IsPrecomplete (I.map f) S := by
  let := f.toAlgebra
  change IsPrecomplete (I.map (algebraMap R S)) S
  rw [IsPrecomplete.map_algebraMap_iff, ← AdicCompletion.of_surjective_iff]
  intro y
  obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective I (f := Algebra.linearMap R S) hf y
  obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective I R x
  exact ⟨f x, by rw [AdicCompletion.map_of]; rfl⟩

/-- A regular sequence `p, ξ` without any properness condition. -/
structure RegularPair (p ξ : R) : Prop where
  regular : IsRegular p
  dvd_of_mul : ∀ x, p ∣ ξ * x → p ∣ x

variable {p ξ : R}

namespace RegularPair

lemma dvd_swap (h : RegularPair p ξ) (x : R) (hx : ξ ∣ p * x) : ξ ∣ x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, rfl⟩ := h.dvd_of_mul y (by rw [← hy]; exact dvd_mul_right _ _)
  rw [mul_left_comm ξ p] at hy
  exact ⟨z, h.regular.left hy⟩

lemma pow_dvd_of_mul (h : RegularPair p ξ) (n : ℕ) (x : R) (hx : p^n ∣ ξ * x) :
    p^n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ'] at hx ⊢
    obtain ⟨y, rfl⟩ := h.dvd_of_mul x ((dvd_mul_right _ _).trans hx)
    apply mul_dvd_mul_left
    apply ih
    obtain ⟨z, hz⟩ := hx
    rw [mul_left_comm ξ p, mul_assoc] at hz
    exact ⟨z, h.regular.left hz⟩

lemma regular_quotient (h : RegularPair p ξ)
    (f : R →+* S) (hf : Function.Surjective f) (ker : ∀ x, f x = 0 ↔ ξ ∣ x) :
    IsRegular (f p) := by
  rw [Commute.isRegular_iff (fun _ => mul_comm ..), isLeftRegular_iff_right_eq_zero_of_mul]
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_mul, ker, ker]
  exact h.dvd_swap x

lemma swap (h : RegularPair p ξ) [hs : IsHausdorff (Ideal.span {p}) R] :
    RegularPair ξ p := by
  refine ⟨?_, h.dvd_swap⟩
  rw [Commute.isRegular_iff (fun _ => mul_comm ..), isLeftRegular_iff_right_eq_zero_of_mul]
  exact fun x hx => (isHausdorff_iff_dvd p).mp hs x fun n =>
    h.pow_dvd_of_mul n x (hx.symm ▸ dvd_zero _)

variable [IsAdicComplete (Ideal.span {p}) R]

lemma dvd_of_approx (h : RegularPair p ξ) (x : R)
    (hx : ∀ n : ℕ, ∃ z, p^n ∣ x - ξ * z) : ξ ∣ x := by
  choose z hz using hx
  have compat {m n : ℕ} (hmn : m ≤ n) : p^m ∣ z m - z n := by
    apply h.pow_dvd_of_mul
    rw [mul_sub, ← sub_sub_sub_cancel_left _ _ x]
    exact dvd_sub ((pow_dvd_pow p hmn).trans (hz n)) (hz m)
  obtain ⟨y, hy⟩ := (isPrecomplete_iff_dvd p).mp inferInstance z compat
  refine ⟨y, sub_eq_zero.mp ((isHausdorff_iff_dvd p).mp inferInstance _ fun n => ?_)⟩
  rw [← sub_add_sub_cancel x (ξ * z n), ← mul_sub]
  exact dvd_add (hz n) (dvd_mul_of_dvd_right (hy n) _)

theorem complete_quotient (h : RegularPair p ξ)
    (f : R →+* S) (hf : Function.Surjective f) (ker : ∀ x, f x = 0 ↔ ξ ∣ x) :
    IsAdicComplete (Ideal.span {f p}) S := by
  have : IsPrecomplete (Ideal.span {f p}) S := by
    simpa only [Ideal.map_span, Set.image_singleton] using isPrecomplete_map (Ideal.span {p}) f hf
  rw [isAdicComplete_iff, and_iff_left this, isHausdorff_iff_dvd]
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  rw [ker]
  apply h.dvd_of_approx
  intro n
  obtain ⟨y, hy⟩ := hy n
  obtain ⟨y, rfl⟩ := hf y
  rw [← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub, ker] at hy
  obtain ⟨z, hz⟩ := hy
  exact ⟨z, y, sub_eq_iff_comm.mp hz⟩

end RegularPair

lemma exists_pow_mul_not_dvd (p : R) [hs : IsHausdorff (Ideal.span {p}) R]
    (x : R) (hx : x ≠ 0) : ∃ (n : ℕ) (y : R), x = p^n * y ∧ ¬ p ∣ y := by
  classical
  have he : ∃ n : ℕ, ¬ p^n ∣ x := by
    by_contra! h
    exact hx ((isHausdorff_iff_dvd p).mp hs x h)
  have hh := Nat.find_spec he
  cases eq : Nat.find he with
  | zero => exfalso; exact hh (by rw [eq, pow_zero]; exact one_dvd _)
  | succ n =>
    obtain ⟨y, rfl⟩ := not_not.mp (Nat.find_min he (m := n) (by omega))
    rw [eq, pow_succ] at hh
    exact ⟨n,y,rfl, fun h => hh (mul_dvd_mul_left _ h)⟩

end OAI.ArithmeticGeometry.Langlands.Adic
