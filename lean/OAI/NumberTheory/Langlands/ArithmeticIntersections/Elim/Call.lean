module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Independence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Best
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.Probability.Langlands.CallConvolution

/-!
# The convolution upper bound

For a cut on the product, consider two measures: the slope law of
the left factor (pivot), and the measure of those slopes inside
the cut. The bill of a slab is bounded above, for every rate r,
by profit(r) times the first measure plus r times the second.
Here the profit is that of the right factor. This uses that
children reach the ceiling and so have the same profits.

Thus when estimating total expected returns at t we can change
rates along the slope x, using r = t−x, by fine subdivision
and Lipschitz continuity. This gives the convolution bound for
syntactic tilts.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
open MeasureTheory

section Slabs
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {f g cost : ℝ → ℝ} {L : ℝ}

private theorem allowance_integral (hf : Integrable f μ) (hc : Integrable cost μ)
    (hL : 0 < L) (hl : ∀ x y, f y - f x ≤ L * |x - y|)
    (s : Slab) (y : ℝ) (hy : ∀ x ∈ s.bin, |x - y| ≤ cost x) :
    μ.real s.bin * f y ≤ ∫ x in s.bin, f x + L * cost x ∂μ := by
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const) (hf.add (hc.const_mul L)).integrableOn
    s.measurableSet_bin ?_
  exact fun x hx => sub_le_iff_le_add'.mp
    ((hl x y).trans (mul_le_mul_of_nonneg_left (hy x hx) hL.le))

private theorem slab_bound (hμ : Integrable id μ) (hν : Integrable id ν)
    (hf : Integrable f μ) (hg : Integrable g ν) (hL : 0 < L)
    (lf : ∀ x y, f y - f x ≤ L * |x - y|) (lg : ∀ x y, g y - g x ≤ L * |x - y|)
    (b : Slab → ℝ) (add : ∀ s t h, b (s.concat t h) = b s + b t)
    (le : ∀ s y, b s ≤ μ.real s.bin * f y + ν.real s.bin * g y) :
    b Slab.whole ≤ (∫ x, f x ∂μ) + ∫ x, g x ∂ν := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨a, ha⟩ := Slab.exists_allowance (hμ.add_measure hν) (div_pos he hL)
  have c₁ : Integrable a.cost μ := a.integrable.mono_measure (le_add_of_nonneg_right bot_le)
  have c₂ : Integrable a.cost ν := a.integrable.mono_measure (le_add_of_nonneg_left bot_le)
  have claim (s : Slab) : b s ≤ (∫ x in s.bin, f x + L * a.cost x ∂μ) +
      ∫ x in s.bin, g x + L * a.cost x ∂ν := by
    induction s using a.induction with
    | small s y hy =>
      exact (le s y).trans (add_le_add (allowance_integral hf c₁ hL lf s y hy)
        (allowance_integral hg c₂ hL lg s y hy))
    | add s t h ih jh =>
      rw [add, Slab.integral_concat, Slab.integral_concat, add_add_add_comm]
      · exact add_le_add ih jh
      · exact hg.add (c₂.const_mul L)
      · exact hf.add (c₁.const_mul L)
  apply (claim _).trans
  rw [Slab.bin_whole, setIntegral_univ, setIntegral_univ,
    integral_add hf (c₁.const_mul L), integral_add hg (c₂.const_mul L),
    integral_const_mul, integral_const_mul]
  rw [integral_add_measure c₁ c₂, le_div_iff₀ hL] at ha
  linarith only [ha]

end Slabs

namespace Ceiling

open Probability.Langlands

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type} {A B : C}
variable {Ω : Type 1} {W : Ω → WireSys C} [∀ t, (W t).Complete]
variable {T : ∀ t, Trial S I (W t)} {t : Ω} {b : Book (T t)}

variable (h : Ceiling T b.score) (o : Optimizable T)
include h o

section Pivot

variable (p : Pivot (T t) B) (hp : p.tilt.Uses b.Retained)
variable (x : S.sym A) (J : CutTilt (Ref S I A))
variable (z : (W t).pred (B ⊗ₒ A)) (hz : (T t).price.Rational z)

include hp hz

private theorem bill_rate {d : p.Budget} (hd : Funded T d) (s : Slab) (r : ℝ) :
    d.bill x (J.refMap b.read) z s ≤
      p.mass s * ((T t).price.tilt x (J.refMap b.read)).profit r + p.bin s z * r := by
  rcases (p.mass_nonneg s).eq_or_lt with hs | hs
  · rw [p.bin_zero _ _ hs.symm, ← hs, zero_mul, zero_mul, add_zero]
    exact d.bill_null _ _ _ _ hz hs.symm
  obtain ⟨t', ⟨c⟩⟩ := hd s hs
  have eq := h.child_score o p hp hd hs c
  rw [h.optimal.eq_profit (h.best eq) eq.symm x J,
    ← c.rank z hz, mul_right_comm _ _ r, mul_assoc, ← mul_add]
  exact (c.bill_le b x J z hz).trans (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add.mp ((c.rational z hz).le_profit ..)) hs.le)

private theorem bill_whole {d : p.Budget} (hd : Funded T d) (r : ℝ) :
    d.bill x (J.refMap b.read) z Slab.whole ≤
      callPayoff (p.slope.law ∗ ((T t).price.tilt x (J.refMap b.read)).hn.law) r +
        (rk z * r - p.pair z) := by
  let D := (T t).price.tilt x (J.refMap b.read)
  have hh : callPayoff D.hn.law = D.profit :=
    funext fun a => (D.profit_eq_callPayoff a).symm
  have hf : Integrable (fun y => D.profit (r-y)) p.slope.law := by
    rw [← hh]
    exact integrable_callPayoff_sub D.hn_l1 p.l1 r
  have hg : Integrable (fun y => r-y) (p.cut z) :=
    (integrable_const r).sub (p.integrable_cut z)
  have he : rk z * r - p.pair z = ∫ y, r-y ∂(p.cut z) := by
    rw [integral_sub (integrable_const r) (p.integrable_cut z), integral_const,
      smul_eq_mul, p.pair_eq, Pivot.cut, Score.cutLaw_real_univ]
  rw [Measure.conv_comm, callPayoff_conv D.hn_l1 p.l1, hh, he]
  have hL : 0 < (W t).mass A + 1 := add_pos_of_nonneg_of_pos ((W t).mass_nonneg A) one_pos
  refine slab_bound p.l1 (p.integrable_cut z) hf hg hL ?_ ?_ _ (d.bill_concat _ _ _) ?_
  · intro a b
    have hab := D.abs_profit_sub_le (r-b) (r-a)
    rw [sub_sub_sub_cancel_left, (W t).rk_top, mul_comm] at hab
    exact (le_abs_self _).trans (hab.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)))
  · intro a b
    linarith only [le_abs_self (a-b), mul_nonneg ((W t).mass_nonneg A) (abs_nonneg (a-b))]
  · intro s y
    rw [← p.mass_eq, ← p.bin_eq]
    exact h.bill_rate o p hp x J z hz hd s (r-y)

omit hz in
private theorem pivot_upper :
    (T t).price.Upper p.label x p.tilt (J.refMap b.read) := by
  obtain ⟨d, hd⟩ := h.exists_funded o p hp
  let y := S.tensor p.label x
  let K := p.tilt.refMap ((W t).ten.cyl A) ++
    (J.refMap b.read).refMap ((W t).ten.lcyl B)
  intro r
  let z := ((T t).price.tilt y K).hn.ge r
  have hz := (T t).price.rational_hn_ge y K r
  have hb := (d.le_bill x (J.refMap b.read) z hz).trans (h.bill_whole o p hp x J z hz hd r)
  rw [← add_sub_assoc, sub_le_sub_iff_right, mul_comm (rk z), ← sub_le_iff_le_add] at hb
  rw [(T t).price.profit_eq]
  exact hb

end Pivot

/-- Convolution upper bound with both tilts syntactic. -/
public theorem upper_read (y : S.sym B) (x : S.sym A)
    (K : CutTilt (Ref S I B)) (J : CutTilt (Ref S I A)) :
    (T t).price.Upper y x (K.refMap b.read) (J.refMap b.read) := by
  rcases ((W t).mass_nonneg B).eq_or_lt with hz | hm
  · -- Zero mass.
    intro r
    rw [(T t).price.profit_eq]
    have bot (D : Degree ((W t).pred (B ⊗ₒ A))) : D.hn.ge r = ⊥ := by
      symm
      refine eq_of_le_of_rk_ge bot_le (((W t).rk_le_mass _).trans ?_)
      rw [(W t).mass_tensor, ← hz, zero_mul, (W t).rk_bot]
    rw [bot, Pricing.pay_bot, CutTilt.bonus_bot, (W t).rk_bot, mul_zero, sub_zero, add_zero]
    exact integral_nonneg fun _ => le_max_right _ _
  · let p : Pivot (T t) B := ⟨y, K.refMap b.read, (CutTilt.uses_refMap ..).mpr
      (fun r _ => b.mem_read r.2), hm⟩
    have hp : p.tilt.Uses b.Retained :=
      (CutTilt.uses_refMap ..).mpr fun r _ => h.optimal.retained_read r.2
    exact h.pivot_upper o p hp x J

end Ceiling
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
