module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Move
public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Room
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Swapper

/-!
# Certificate orbit as a room
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Equiv (Perm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bar (r : Ruler E) : Bar E where
  f x := r.s 1 x ^ 2 / 2
  nn _ := by positivity
  scale t x ht := by rw [r.smul _ _ _ ht]; ring
  C := r.C
  cnn := r.cp.le

theorem definite (r : Ruler E) (x : E) (h : (bar r).f x = 0) : x = 0 := by
  have : r.s 1 x = 0 := by simpa [bar] using h
  simpa [this] using r.lower x

private theorem s_nn (r : Ruler E) (x : E) : 0 ≤ r.s 1 x :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (r.lower x)) r.cp

private theorem target (r : Ruler E) (n : ℕ) (x : E) :
    √(4^n * (2 * (bar r).f x)) = r.s (4^n) x := by
  induction n with
  | zero =>
    simp only [bar,pow_zero,one_mul]
    rw [mul_div_cancel₀ _ (by norm_num), Real.sqrt_sq (s_nn r x)]
  | succ n ih =>
    rw [pow_succ', mul_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), ih, pow_succ', r.quad]
    have : √(4:ℝ) = 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C} {r : Ruler E} {I : Type} [Fintype I] {y : I → E} {ε : ℝ} {n : ℕ}
  {G : Finset (Lock n I)} {A : Row C} {x : S (A.reps (Word n I))}
  (h : Cert S r y ε G 1 A x)


include h in
private theorem bound (σ τ : Perm I) :
    dist (imagePt S x σ) (imagePt S x τ) ≤ r.C * √(energy (profileOf y σ τ)) + ε := by
  rw [← S.dist_gate (move n σ),imagePt,imagePt,slide_twice,slide_twice,mul_inv_cancel,slide_one]
  have H := h.dist_le (σ * τ⁻¹)
  rw [div_one, travel, finsum_eq_sum_of_fintype, ← Equiv.sum_comp τ] at H
  rw [profileOf, energy, mass, map_hist]
  change _ ≤ _ * √(∑ i, ‖y (τ i) - y (σ i)‖^2) + ε
  simpa using H

def chamber (h : Cert S r y ε G 1 A x) : Room (bar r) where
  I := I
  y := y
  e := ε
  X := S (A.reps (Word n I))
  pt := imagePt S x
  invari σ τ ρ := by rw [image_mul,image_mul,S.dist_gate]
  bound := by exact bound h
  swaps a b k hab := by
    obtain ⟨σ,t,he,ht,hσ,hp,hc⟩ := swapper y a b _ hab
    refine ⟨1,σ,t,he,ht,?_⟩
    by_cases e : a = b
    · subst b
      have ef : (bar r).f (a-a) = 0 := by
        have hz := r.upper 0
        rw [norm_zero,mul_zero] at hz
        simp [bar, le_antisymm hz (s_nn r 0)]
      have stay : ∀ i, y (σ i) = y i := by
        intro i
        by_cases hi : σ i = i
        · rw [hi]
        · rcases hp i hi with h'|h' <;> rw [h'.1,h'.2]
      rw [ef, mul_zero,mul_zero,Real.sqrt_zero,sub_zero,abs_of_nonneg dist_nonneg]
      simpa [profileOf,stay,hist] using bound h 1 σ
    · have einv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (Equiv.ext hσ)
      rw [target,imagePt,imagePt,inv_one,slide_one,einv]
      simpa using h.swaps σ (4^k) a b ⟨hσ,e,hp,hc e,by positivity⟩

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
