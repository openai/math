module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Debit (real negative degree of a rational cut)

Used in P8 winding and grid readings. Use on rational cuts;
else the value is zero. On neutral bundles this agrees with
the real version of `height`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} {A : R.Bundle}

def debit (A : R.Bundle) (x : A.Cut) : ℝ := -(A.d x).toReal

variable {x y : A.Cut}

lemma debit_bot (A : R.Bundle) : A.debit ⊥ = 0 := by simp [debit]

lemma Rational.debit_d (hx : A.Rational x) :
    A.d x = ((-A.debit x : ℝ) : EReal) := by
  rw [debit, neg_neg, EReal.coe_toReal (A.d_ne_top x) (d_ne_bot.mpr hx)]

lemma Rational.debit_uncross (hx : A.Rational x) (hy : A.Rational y) :
    A.debit (x ⊔ y) + A.debit (x ⊓ y) ≤ A.debit x + A.debit y := by
  have h := A.d_add_d_le x y
  rwa [hx.debit_d, hy.debit_d, (hx.sup hy).debit_d, (hx.inf hy).debit_d,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← neg_add, ← neg_add, neg_le_neg_iff] at h

lemma debit_bound_iff (x : A.Cut) (c : ℝ) :
    A.Rational x ∧ A.debit x ≤ c ↔ ((-c : ℝ) : EReal) ≤ A.d x := by
  by_cases hx : A.Rational x
  · rw [hx.debit_d, EReal.coe_le_coe_iff, neg_le_neg_iff, and_iff_right hx]
  · simp [hx, d_eq_bot.mpr hx]

lemma Neutral.debit_eq (h : A.Neutral) (x : A.Cut) :
    A.debit x = (A.height x).toReal := by
  rw [debit, ← h.neg_height]
  simp

lemma Neutral.debit_nonneg (h : A.Neutral) (x : A.Cut) :
    0 ≤ A.debit x := by rw [h.debit_eq]; exact ENNReal.toReal_nonneg

lemma Rational.debit_recovers (hx : A.Rational x) (h : A.Neutral) :
    A.height x = ENNReal.ofReal (A.debit x) := by
  rw [h.debit_eq, ENNReal.ofReal_toReal ((A.height_ne_top_iff _).mpr (d_ne_bot.mpr hx))]

open Filter
open scoped Topology

lemma debit_limit [R.Coherent] {ι : Type*} {l : Filter ι} [l.NeBot]
    {z : ι → A.Cut} (hz : Tendsto z l (𝓝 x))
    {a : ι → ℝ} {c} (ha : Tendsto a l (𝓝 c))
    (h : ∀ᶠ i in l, A.Rational (z i) ∧ A.debit (z i) ≤ a i) :
    A.Rational x ∧ A.debit x ≤ c := by
  simp only [debit_bound_iff] at h ⊢
  by_contra! hn
  obtain ⟨r,hr,hr'⟩ := exists_between hn
  have h₁ : ∀ᶠ i in l, A.d (z i) < r := hz.eventually (Coherent.usc A x r hr)
  have h₂ : ∀ᶠ i in l, r < ((-a i : ℝ) : EReal) :=
    (((continuous_coe_real_ereal.tendsto _).comp ha.neg).eventually (lt_mem_nhds hr'))
  obtain ⟨_,hle,hlt,hgt⟩ := (h.and (h₁.and h₂)).exists
  exact hgt.not_ge (hle.trans hlt.le)

lemma rational_iSup_finite [R.Coherent] {ι : Type*} [Finite ι] {x : ι → A.Cut}
    (h : ∀ i, A.Rational (x i)) : A.Rational (⨆ i, x i) := by
  cases nonempty_fintype ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction A.rational_bot (fun _ ha _ hb => ha.sup hb) (fun i _ => h i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
