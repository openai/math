module
public import OAI.NumberTheory.BSD.C02.Fiscal.Cash

/-!
# Elementary identities for matrix coefficients

Crucially, we can remove both matrices by a single operation on the row index alone.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill

open NumberField
open scoped Classical

namespace Ribbon
variable {K : Type} [Field K]
variable {I X : Slot} (g : Comb K I) (h : Comb K (I * X))

/-- Coefficient for symbol x and column i, row j. -/
def val (x : X) (i : g.col) (j : h.col) : K :=
  ∑ k, g.mat k i * h.mat (k,x) j

def inv (x : X) (i : g.col) (j : h.col) : K :=
  ∑ k, h.inv j (k,x) * g.inv i k

lemma val_mul_inv (x y : X) (i i' : g.col) :
    ∑ j, val g h x i j * inv g h y i' j =
      if i = i' ∧ x = y then 1 else 0 := by
  let : DecidableEq (I * X : Slot) := inferInstanceAs (DecidableEq (I × X))
  have hg : ∑ k, g.mat k i * g.inv i' k = if i = i' then 1 else 0 := by
    simp_rw [mul_comm (g.mat ..)]
    rw [← Matrix.mul_apply, g.left, Matrix.one_apply, eq_comm (a := i')]
  have hh (k m : I) :
      ∑ j, (g.mat k i * h.mat (k,x) j) * (h.inv j (m,y) * g.inv i' m)
       = if k = m ∧ x = y then g.mat k i * g.inv i' m else 0 := by
    simp_rw [mul_assoc (g.mat ..), ← Finset.mul_sum,
      ← mul_assoc (h.mat ..), ← Finset.sum_mul]
    rw [← Matrix.mul_apply, h.right, Matrix.one_apply]
    by_cases he : (k,x) = (m,y)
    · rw [ite_eq_left he, ite_eq_left (Prod.mk.inj he), one_mul]
    · rw [ite_eq_right he, ite_eq_right (fun h => he (Prod.ext h.1 h.2)), zero_mul, mul_zero]
  simp_rw [val, inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  simp_rw [hh]
  by_cases he : x = y
  · simpa [he] using hg
  · simp [he]

end Ribbon

namespace Cash

variable {K : Type} [Field K] (w : Cash K) (t : ℕ+)

def inverse (x : w.X) (i : (w.g t).col) (j : (w.h t).col) : K :=
  ∑ k, ((w.h t).inv j (k,x) : K) * ((w.g t).inv i k : K)

lemma inverse_integral (x : w.X) (i : (w.g t).col) (j : (w.h t).col) :
    IsIntegral ℤ (w.inverse t x i j) :=
  IsIntegral.sum _ (fun k _ => IsIntegral.mul (isIntegral_intCast _) ((w.g t).inv i k).property)

lemma coeff_mul_inverse (x y : w.X) (i i' : (w.g t).col) :
    ∑ j, w.coeff t x i j * w.inverse t y i' j =
      if i = i' ∧ x = y then 1 else 0 :=
  Ribbon.val_mul_inv ((w.g t).map (algebraMap (𝓞 K) K))
    ((w.h t).map (algebraMap ℤ K)) x y i i'

lemma exists_coeff (x : w.X) (i : (w.g t).col) : ∃ j, w.coeff t x i j ≠ 0 := by
  by_contra! h
  simpa [h] using w.coeff_mul_inverse t x x i i

end Cash

end OAI.NumberTheory.BSD.C02.Mill
