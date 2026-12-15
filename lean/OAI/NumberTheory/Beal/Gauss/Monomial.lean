module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
## Monomials
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

variable {ν A B : Type}

/-- Pairing of an exponent vector with weights or log radii. -/
def wt (d : ν →₀ ℕ) : (ν → ℝ) →ₗ[ℝ] ℝ where
  toFun w := d.sum fun j n => n * w j
  map_add' w z := by simp only [Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum,
      mul_left_comm c]

@[fun_prop] theorem continuous_wt (d : ν →₀ ℕ) : Continuous (wt d) := by
  change Continuous fun w : ν → ℝ => ∑ j ∈ d.support, (d j : ℝ) * w j
  fun_prop

def mon [CommMonoid A] (d : ν →₀ ℕ) (x : ν → A) : A :=
  d.prod fun j n => x j ^ n

theorem mon_mul [CommMonoid A] (d : ν →₀ ℕ) (x y : ν → A) :
    mon d (x*y) = mon d x * mon d y := by
  simp only [mon, Finsupp.prod, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem mon_map [CommMonoid A] [CommMonoid B] (d : ν →₀ ℕ) (x : ν → A)
    {F : Type*} [FunLike F A B] [MonoidHomClass F A B] (f : F) :
    f (mon d x) = mon d (f ∘ x) := by
  simp only [mon, Finsupp.prod, Function.comp_apply, map_prod, map_pow]

theorem mon_exp (d : ν →₀ ℕ) (w : ν → ℝ) :
    mon d (Real.exp ∘ w) = Real.exp (wt d w) := by
  simp [mon, Finsupp.prod, wt, Finsupp.sum, Real.exp_sum, Real.exp_nat_mul]

theorem mon_radius [CommMonoid A] {F : Type*} [FunLike F A ℝ] [MonoidHomClass F A ℝ]
    {f : F} {x : ν → A} {w : ν → ℝ} (h : ∀ j, f (x j) = Real.exp (w j)) (d : ν →₀ ℕ) :
    f (mon d x) = Real.exp (wt d w) := by
  rw [mon_map, show f ∘ x = Real.exp ∘ w from funext h, mon_exp]

open MvPolynomial
variable [CommSemiring A] [CommSemiring B]

theorem expand {P : MvPolynomial ν A} {D : Finset (ν →₀ ℕ)}
    (h : P.support ⊆ D) (f : A →+* B) (x : ν → B) :
    eval₂Hom f x P = ∑ d : D, mon d.val x * f (P.coeff d.val) := by
  change eval₂ _ _ _ = _
  rw [eval₂_eq, Finset.sum_subset h _, ← Finset.sum_attach]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro d _ hd
    simp [not_not.mp (mt mem_support_iff.mpr hd)]

end OAI.NumberTheory.Beal.Gauss
