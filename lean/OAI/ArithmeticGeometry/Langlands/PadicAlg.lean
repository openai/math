module

public import OAI.NumberTheory.Langlands.UnitBall
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Normed.Algebra.Basic

import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Norm and divisibility over the p-adics
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.PadicAlg

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]

lemma norm_pow_mul (n : ℕ) (x : A) :
    ‖(p : A)^n * x‖ = (p : ℝ)⁻¹ ^ n * ‖x‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] A), ← map_pow, ← Algebra.smul_def,
    norm_smul, norm_pow, Padic.norm_p]

lemma norm_p_mul (x : A) : ‖(p : A) * x‖ = (p : ℝ)⁻¹ * ‖x‖ := by
  simpa using norm_pow_mul (p := p) 1 x

lemma p_isUnit : IsUnit (p : A) := by
  rw [← map_natCast (algebraMap ℚ_[p] A)]
  exact (isUnit_iff_ne_zero.mpr (NeZero.ne _)).map _

variable [NormOneClass A]

lemma norm_p : ‖(p : A)‖ = (p : ℝ)⁻¹ := by
  simpa using norm_p_mul (p := p) (1 : A)

variable [IsUltrametricDist A]

lemma pow_dvd (n : ℕ) (x : unitBall A) :
    (p : unitBall A)^n ∣ x ↔ ‖x‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  constructor
  · rintro ⟨y, rfl⟩
    change ‖(p : A)^n * y.val‖ ≤ _
    rw [norm_pow_mul]
    exact mul_le_of_le_one_right (by positivity) y.2
  · intro hx
    obtain ⟨y, hy⟩ := show (p : A)^n ∣ x.val from (p_isUnit.pow n).dvd
    change ‖x.val‖ ≤ _ at hx
    rw [hy, norm_pow_mul] at hx
    have : ‖y‖ ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < (p : ℝ)⁻¹ ^ n by positivity)
      rwa [mul_one]
    exact ⟨⟨y,this⟩, Subtype.ext hy⟩

lemma p_dvd (x : unitBall A) : (p : unitBall A) ∣ x ↔ ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using pow_dvd (p := p) 1 x

lemma sep {x : unitBall A} (h : ∀ n : ℕ, (p : unitBall A)^n ∣ x) : x = 0 := by
  by_contra hx
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) (inv_lt_one_of_one_lt₀ hp)
  exact hn.not_ge ((pow_dvd n x).mp (h n))


lemma hom_unique (f g : ℤ_[p] →+* unitBall A) : f = g := by
  refine RingHom.ext fun x => sub_eq_zero.mp (sep (p := p) fun n => ?_)
  have h (k : ℤ_[p] →+* unitBall A) :
      (p : unitBall A)^n ∣ k x - x.appr n := by
    simpa using map_dvd k (Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x))
  simpa using dvd_sub (h f) (h g)

lemma coe_hom (f : ℤ_[p] →+* unitBall A) (x : ℤ_[p]) :
    (f x : A) = algebraMap ℚ_[p] A x := by
  let g := ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict
    (unitBall A) (fun y => by
      rw [mem_unitBall, RingHom.comp_apply, norm_algebraMap, norm_one, mul_one]
      exact y.2)
  rw [hom_unique f g]
  rfl

end OAI.ArithmeticGeometry.Langlands.PadicAlg
