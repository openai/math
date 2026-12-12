module

public import OAI.NumberTheory.EffectiveVojta.Transfer.PolynomialFamilies

/-!
# Small perturbations independent over the small field

For each positive standard integer `N`, construct infinitely many
integral elements of height at most `H / N` that are algebraically
independent over the subfield of elements of height `o(H)`.

Choose rationally independent values of a rescaled logarithmic
absolute value at one prime. Each nonzero monomial with coefficients
in the small field then has a distinct value.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

/-- Extra laws used to finish going from integers to rationals. -/
class Finishing (M : ManySortedModel C) [M.Basic] : Prop extends AuxiliaryLaws M where
  exists_st (r : ℝ) : ∃ x : M.R, Limited x ∧ st x = r
  integer {x : M.Z} : Limited (M.ofInt x : M.R) → ∃ z : ℤ, x = z

variable (h : Unlimited H) {N : ℕ} (hN : 0 < N)

def Noise (H : M.R) (N : ℕ) (x : M.Q) : Prop :=
  x ≠ 0 ∧ Whole x ∧ M.height x ≤ H / N

include hN

theorem Noise.modest {x} (hx : Noise H N x) : x ∈ M.modestField .rat h :=
  (Modest.self h.nonneg).of_le (M.height_nonneg _)
    (hx.2.2.trans (div_le_self h.nonneg (Nat.one_le_cast.mpr hN)))

theorem noise [Finishing M] : ∃ u : ℕ → M.Q, (∀ i, Noise H N (u i)) ∧
    AlgebraicIndependent (small h) u := by
  obtain ⟨v, hv, hg⟩ := AuxiliaryLaws.grid (M := M)
  have mods (x) (hx : x ∈ M.modestField .rat h) : Modest H (M.logAbs x v) :=
    (show Modest H (M.height x) from hx).of_abs_le ((v.abs_logAbs_rat_le x).trans (le_abs_self _))

  let σ := fun x => st (M.logAbs x v / H)
  have hab : -(N : ℝ)⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
  refine exists_independent_of_slopes v.abv (v.isNonarchimedean hv)
    (M.modestField .rat h) ?_ σ ?_ ?_ ?_ _ hab ?_
  · intro z; exact (show Little H (M.height z.val) from z.property).modest
  · intro x y he
    simp only [σ, logAbs_apply, he]
  · intro z
    exact ((show Little H (M.height z.val) from z.property).of_abs_le
      ((v.abs_logAbs_rat_le z.val).trans (le_abs_self _))).st_div_eq_zero
  · intro x hx y hy hx0 hy0
    unfold σ
    rw [M.logAbs_mul hx0 hy0, Cost.add_apply, add_div]
    exact (mods x hx).limited_div.st_add (mods y hy).limited_div

  -- Achieve any slope in the interval.
  intro r hr
  obtain ⟨t, ht, et⟩ := Finishing.exists_st (M := M) (-r)
  have hinv : Limited (N : M.R)⁻¹ :=
    limited_inv_of_st_ne (by rw [st_natCast]; positivity)
  have ht0 : 0 < t := Limited.zero.lt ht (by rw [et, st_zero]; exact neg_pos.mpr hr.2)
  have htN : t < (N : M.R)⁻¹ :=
    ht.lt hinv (by rw [et, st_inv, st_natCast]; exact neg_lt.mp hr.1)
  obtain ⟨x, hxw, hx0, hxh, hxe⟩ := hg (H * t) (mul_nonneg h.nonneg ht0.le)
  have hn : Noise H N x := by
    refine ⟨hx0, hxw, hxh.trans ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left htN.le h.nonneg
  refine ⟨x, hn.modest h hN, hx0, hn, ?_⟩
  have hl : Little H (H * t + M.logAbs x v) :=
    (Limited.one.little h).of_abs_le (hxe.trans (le_abs_self _))
  have e := hl.st_div_eq_zero
  rw [add_div, mul_div_cancel_left₀ _ h.pos.ne',
    ht.st_add (mods x (hn.modest h hN)).limited_div, et] at e
  exact (neg_add_eq_zero.mp e).symm

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
