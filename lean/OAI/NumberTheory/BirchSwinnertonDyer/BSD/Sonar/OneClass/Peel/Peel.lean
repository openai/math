module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Peeling weights

After extending the point-count identity on one class by density, we use
it at powers of each good Frobenius there (away from the coefficient
prime). This argument extracts the
whole eigenvalue list, even when initially the dimensions can differ.

We work with Tate modules rather than cohomology, hence a prefactor.
Fix the progression n = 1 + hk. Expand the determinant in the algebra
with basis the exponential sequences [z] = (k ↦ z^k). Also evaluate by
sending [z] to the magnitude of z raised to various powers. By purity
this tests according to exterior degree, so recovers all coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

namespace Peel

open MonoidAlgebra Polynomial

def atPower (k : ℕ) : ℂ[ℂ] →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift _ _ _ (powMonoidHom k)

lemma ext_power {x y : ℂ[ℂ]} (h : ∀ k, atPower k x = atPower k y) : x = y := by
  let v (z : ℂ) : Multiplicative ℕ →* ℂ :=
    { toFun := fun k => z ^ k.toAdd
      map_mul' := fun _ _ => pow_add .., map_one' := pow_zero z }
  have hv : Function.Injective v := by
    intro z w e
    simpa [v] using DFunLike.congr_fun e (Multiplicative.ofAdd 1)
  have ind : LinearIndependent ℂ (fun z : ℂ => fun k : ℕ => z ^ k) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp v hv
  refine MonoidAlgebra.ext (ind ?_)
  funext k
  simpa only [atPower, lift_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, powMonoidHom_apply] using h k

def atMagnitude (k : ℕ) : ℂ[ℂ] →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift _ _ _
    { toFun := fun z => (‖z‖ : ℂ) ^ k
      map_one' := by simp
      map_mul' := by simp [mul_pow] }

variable (y : ℝ) (h : ℕ) (s : Multiset ℂ)

def expansion : ℂ[ℂ] :=
  (s.map fun z : ℂ =>
    single ((y : ℂ) ^ h) (y : ℂ) - single ((y * z) ^ h) (y * z)).prod

lemma read {f : ℂ →* ℂ} {g : ℂ → ℂ} {u : ℂ}
    (hf : ∀ z ∈ s, y * f ((y : ℂ) ^ h) - (y * z) * f ((y * z) ^ h) = u * g z) :
    MonoidAlgebra.lift ℂ ℂ ℂ f (expansion y h s) = u ^ s.card * (s.map g).prod := by
  rw [expansion, map_multiset_prod, Multiset.map_map, ← Multiset.prod_replicate _ u,
    ← Multiset.map_const s u, ← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro z hz
  simpa using hf z hz

def count (n : ℕ) : ℂ :=
  ((y : ℂ) ^ n) ^ s.card * (s.map fun z => 1 - z ^ n).prod

lemma read_count (k : ℕ) :
    atPower k (expansion y h s) = count y s (1 + h * k) := by
  apply read
  intro z _
  simp only [powMonoidHom_apply, pow_add, pow_one, ← pow_mul, mul_pow]
  ring

def poly : ℂ[X] :=
  C ((y : ℂ) ^ s.card) * (s.map fun z => X - C z).prod

variable {y} (hy : 1 < y)
include hy

lemma roots_poly : (poly y s).roots = s := by
  rw [poly, roots_C_mul, roots_multiset_prod_X_sub_C]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hy).ne')

lemma read_poly (hs : ∀ z ∈ s, ‖z‖ = y⁻¹) (k : ℕ) :
    atMagnitude k (expansion y h s) = (poly y s).eval (y ^ (h * k) : ℂ) := by
  rw [poly, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  apply read
  intro z hz
  simp [hs z hz, Complex.norm_real, abs_of_pos (zero_lt_one.trans hy),
    mul_inv_cancel₀ (zero_lt_one.trans hy).ne', pow_mul, mul_sub]

theorem recover {h : ℕ} (hh : 0 < h) {s t : Multiset ℂ}
    (hs : ∀ z ∈ s, ‖z‖ = y⁻¹) (ht : ∀ z ∈ t, ‖z‖ = y⁻¹)
    (eq : ∀ k, count y s (1 + h * k) = count y t (1 + h * k)) : s = t := by
  have h1 : expansion y h s = expansion y h t :=
    ext_power fun k => by simpa only [read_count] using eq k
  have h2 : poly y s = poly y t := by
    have hi := (Set.infinite_range_of_injective <|
      Complex.ofReal_injective.comp <|
      (pow_right_strictMono₀ (one_lt_pow₀ hy hh.ne')).injective)
    refine eq_of_infinite_eval_eq _ _ (hi.mono ?_)
    rintro _ ⟨k, rfl⟩
    simp only [Function.comp_apply, ← pow_mul, Complex.ofReal_pow, _root_.Set.mem_ofPred_eq]
    rw [← read_poly _ _ hy hs, ← read_poly _ _ hy ht, h1]
  simpa only [roots_poly _ hy] using congrArg Polynomial.roots h2

end Peel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
