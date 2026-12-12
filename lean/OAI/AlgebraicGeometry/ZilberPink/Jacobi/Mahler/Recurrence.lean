module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler.Algebraicity
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Controlling the coefficient ring
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler

open PowerSeries Filter

variable {F K : Type} [Field F]

def Over (R : Subring F) (f : F⟦X⟧) := ∀ n, coeff n f ∈ R

variable {R : Subring F} {f g : F⟦X⟧}

lemma over_C {a} (h : a ∈ R) : Over R (C a) := by
  intro n
  rw [coeff_C]
  split <;> simp [h]

lemma Over.mul (a : Over R f) (b : Over R g) : Over R (f*g) := by
  intro n; rw [coeff_mul]; exact R.sum_mem fun _ _ => R.mul_mem (a _) (b _)

lemma Over.add (a : Over R f) (b : Over R g) : Over R (f+g) := by
  intro n; rw [map_add]; exact R.add_mem (a _) (b _)

lemma Over.sub (a : Over R f) (b : Over R g) : Over R (f-g) := by
  intro n; rw [map_sub]; exact R.sub_mem (a _) (b _)

lemma Over.fourth (a : Over R f) : Over R (fourth f) := by
  intro n
  rw [Mahler.fourth, coeff_expand]
  split <;> simp [a _]

lemma coeff_at (f g : F⟦X⟧) :
    coeff f.order.toNat (f*g) = lead f * constantCoeff g := by
  nth_rw 2 [← X_pow_order_mul_divXPowOrder (f:=f)]
  rw [mul_assoc]
  have := coeff_X_pow_mul (f.divXPowOrder*g) f.order.toNat 0
  simpa [lead, constantCoeff_divXPowOrder] using this

lemma force (P : F⟦X⟧ → F⟦X⟧) (ok : ∀ g, Over R g → Over R (P g))
    {d : F⟦X⟧} (ne : d ≠ 0) (inv : (lead d)⁻¹ ∈ R)
    (b : ℕ) (init : ∀ n ≤ b, coeff n f ∈ R)
    (shift : ∀ n > b, ∀ u, ∃ l r, d.order.toNat + n < l ∧
      P (f + X^n * u) = X^n * (d*u) + X^l * r) :
    Over R f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n b with le|gt
    · exact init _ le
    let u := -mk fun i => coeff (i+n) f
    have t : Over R (f + X^n * u) := by
      unfold u
      rw [mul_neg, ← sub_eq_add_neg,
        sub_eq_iff_eq_add'.mpr (eq_X_pow_mul_shift_add_trunc n f)]
      intro i
      rw [Polynomial.coeff_coe,coeff_trunc]
      split; exact ih _ ‹_›; exact R.zero_mem
    obtain ⟨l,r,hl,e⟩ := shift n gt u
    have m := ok _ t (d.order.toNat + n)
    rw [e,map_add,coeff_X_pow_mul,coeff_at, coeff_X_pow_mul'] at m
    rw [ite_eq_right hl.not_ge,add_zero] at m
    have := R.mul_mem inv m
    unfold u at this
    rwa [inv_mul_cancel_left₀ (lead_ne.mpr ne),map_neg,← coeff_zero_eq_constantCoeff,
      coeff_mk,zero_add,neg_mem_iff] at this

variable (K) [Field K] [Algebra K F]

def Absorbs (L : Filter (Subring F)) :=
  ∀ ⦃a : F⦄, IsAlgebraic K a → ∀ᶠ R in L, a ∈ R

/-- Coefficients are controlled by finitely many algebraic numbers over K. -/
def Tidy (f : F⟦X⟧) := ∀ ⦃L⦄, Absorbs K L → ∀ᶠ R in L, Over R f

lemma absorbs_alg : Absorbs K (pure (algebraicClosure K F).toSubalgebra.toSubring) :=
  fun _ h => eventually_pure.mpr (mem_algebraicClosure_iff.mpr h)

variable {K}

lemma Tidy.alg (h : Tidy K f) (n) : IsAlgebraic K (coeff n f) :=
  mem_algebraicClosure_iff.mp (eventually_pure.mp (h (absorbs_alg K)) n)

lemma tidy_C {a : F} (h : IsAlgebraic K a) : Tidy K (C a) :=
  fun _ abs => (abs h).mono fun _ => over_C

lemma Tidy.mul (hf : Tidy K f) (hg : Tidy K g) : Tidy K (f*g) :=
  fun _ h => (hf h).mp ((hg h).mono fun _ b a => a.mul b)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler
