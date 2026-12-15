module

public import OAI.NumberTheory.Beal.ReducedPowers
import Mathlib.NumberTheory.FLT.Three
import OAI.NumberTheory.Beal.Eisenstein.Case334
import OAI.NumberTheory.Beal.QuarticCube.Plus
import OAI.NumberTheory.Beal.QuarticCube.Minus

/-! # The first three signatures -/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal

private lemma nz {a n : ℕ} (h : 0 < a^n) (hn : n ≠ 0) : a ≠ 0 := by
  rintro rfl
  simp [hn] at h

public theorem exclude333 : Exclude 3 3 3 := by
  intro a b c h
  have ha := nz h.a_pos (by decide)
  have hb := nz h.b_pos (by decide)
  have hc := nz h.c_pos (by decide)
  rcases h.eqn with e | e | e
  · exact fermatLastTheoremThree b c a hb hc ha e.symm
  · exact fermatLastTheoremThree a c b ha hc hb e.symm
  · exact fermatLastTheoremThree a b c ha hb hc e.symm

private lemma ipos {a n : ℕ} (h : 0 < a^n) (hn : n ≠ 0) : (0:ℤ) < a := by
  have := nz h hn
  omega

private lemma cop {a b n : ℕ} (h : (a^n).Coprime (b^n)) (hn : 0 < n) :
    IsCoprime (a:ℤ) (b:ℤ) := by
  rw [Nat.coprime_pow_left_iff hn, Nat.coprime_pow_right_iff hn] at h
  exact h.isCoprime

public theorem exclude334 : Exclude 3 3 4 := by
  intro a b c h
  have ha := (ipos h.a_pos (by decide)).ne'
  have hb := (ipos h.b_pos (by decide)).ne'
  have hc := ipos h.c_pos (by decide)
  have hab := cop h.ab (by decide)
  rcases h.eqn with e | e | e
  · apply Eisenstein.no_334 ha (neg_ne_zero.mpr hb) hab.neg_right hc
    linear_combination (norm := (push_cast; ring)) congrArg (Nat.cast (R:=ℤ)) e
  · apply Eisenstein.no_334 hb (neg_ne_zero.mpr ha) hab.symm.neg_right hc
    linear_combination (norm := (push_cast; ring)) congrArg (Nat.cast (R:=ℤ)) e
  · exact Eisenstein.no_334 ha hb hab hc (by exact_mod_cast e.symm)

public theorem exclude344 : Exclude 3 4 4 := by
  intro a b c h
  have ha := (ipos h.a_pos (by decide)).ne'
  have hb := (ipos h.b_pos (by decide)).ne'
  have hc := (ipos h.c_pos (by decide)).ne'
  have hbc := cop h.bc (by decide)
  rcases h.eqn with e | e | e
  · exact QuarticCube.plus (z:=a) hb hc hbc (by exact_mod_cast e.symm)
  · exact QuarticCube.minus hb hc ha hbc (sub_eq_iff_eq_add.mpr (by exact_mod_cast e))
  · exact QuarticCube.minus hc hb ha hbc.symm (sub_eq_iff_eq_add.mpr (by exact_mod_cast e))

end OAI.NumberTheory.Beal
