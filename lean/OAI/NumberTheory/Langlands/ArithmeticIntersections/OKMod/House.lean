module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod
public import Mathlib.NumberTheory.NumberField.House

/-!
# Archimedean bound on representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod

open NumberField Module

variable (K : Type) [Field K] [NumberField K]

/-- A house bound using the integral basis. -/
def repBound : ℝ := ∑ i, house (RingOfIntegers.basis K i : K)

lemma repBound_nonneg : 0 ≤ repBound K :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

lemma house_le (x : 𝓞 K) {A : ℝ} (h : ∀ i, |(coord K x i : ℝ)| ≤ A) :
    house (x : K) ≤ A * repBound K := by
  let b := RingOfIntegers.basis K
  have hx : ∑ i, ((coord K x i : ℤ) : K) * b i = (x : K) := by
    have : ∑ i, coord K x i • b i = x := b.sum_repr x
    have := congrArg (algebraMap (𝓞 K) K) this
    simp only [map_sum, map_zsmul] at this
    simp only [zsmul_eq_mul] at this
    exact this
  rw [← hx, repBound, Finset.mul_sum]
  refine le_trans (house_sum_le_sum_house _ _) ?_
  refine Finset.sum_le_sum fun i _ => le_trans (house_mul_le _ _) ?_
  rw [house_intCast, Int.cast_abs]
  exact mul_le_mul_of_nonneg_right (h i) (house_nonneg _)

variable {K} {n : ℕ+}

theorem house_rep (x : OKMod K n) :
    house (x.rep : K) ≤ n * repBound K := by
  refine house_le K _ fun i => ?_
  obtain ⟨h₁,h₂⟩ := x.rep_bound i
  have h : |coord K x.rep i| ≤ ((n : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  exact_mod_cast h

theorem le_house_of_ne_zero {x : 𝓞 K} (h : mk K n x = 0) (hne : x ≠ 0) :
    (n : ℝ) ≤ house (x : K) := by
  rcases mk_eq_zero.mp h with ⟨y, rfl⟩
  have hy : (y : K) ≠ 0 := by
    intro hy
    have : y = 0 := Subtype.ext hy
    exact hne (by rw [this, mul_zero])
  change (n : ℝ) ≤ house (algebraMap (𝓞 K) K _)
  rw [map_mul, map_natCast, house_nat_mul]
  exact le_mul_of_one_le_right (by positivity) (one_le_house_of_isIntegral y.property hy)

theorem injOn_house (n : ℕ+) :
    Set.InjOn (mk K n) {x | house (x : K) < n / 2} := by
  intro x hx y hy h
  by_contra hne
  have hz := le_house_of_ne_zero
    (mk_eq_zero.mpr (mk_eq_mk.mp h)) (sub_ne_zero.mpr hne)
  have : house (-(y : K)) = house (y : K) := by simp [house]
  have hz' : house ((x : K) + -(y : K)) < n :=
    lt_of_le_of_lt (house_add_le _ _) (by rw [this]; exact add_halves (n : ℝ) ▸ add_lt_add hx hy)
  change (n : ℝ) ≤ house ((x : K) - y) at hz
  rw [sub_eq_add_neg] at hz
  exact hz'.not_ge hz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod
