module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Mix

/-!
# Thinning: fractional trades by Bernoulli successive replacement
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


namespace Trade

variable [Coherent R]
  {n : ℕ} {z : (V.tensor T).Cut} {q a : ℝ}

/-- Both Bernoulli outcomes have potential ≥ b; so has their mean trade,
less an error. The quote term is taken at the mean trade, so cancels. -/
lemma bern {g h : Trade V T} (hg : Fit g) (hh : Fit h) (hs : Fit (g+h))
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ha : cost h < a) {b : ℝ}
    (p : b ≤ potential n z a g) (r : b ≤ potential n z a (g+h)) :
    Fit (g + q • h) ∧
      b - 2 * q * noise V T n * cost h ≤ potential n z a (g + q • h) := by
  let x := g + q • h
  have hc := hh.xl.nn
  have hi := sub_nonneg.mpr hq'
  have hx : Fit x := by
    have m := hg.mix hs hi hq (sub_add_cancel _ _)
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at m
    exact m
  refine ⟨hx,?_⟩
  have e₀ : x + -(q • h) = g := add_neg_cancel_right ..
  have d₀ := hx.rise n z (h := -(q • h))
    (by rw [e₀]; exact hg)
    (by rw [map_neg,map_smul]; exact (hh.xl.smul hq).neg)
    (by rw [map_neg,map_smul]; exact (hh.xr.smul hq).neg)
    ((mul_le_of_le_one_left hc hq').trans_lt ha)
  have e₁ : x + (1-q) • h = g+h := by
    rw [show x = g + q • h from rfl, add_assoc, ← add_smul, add_sub_cancel, one_smul]
  have d₁ := hx.rise n z (h := (1-q) • h)
    (by rw [e₁]; exact hs)
    (by rw [map_smul]; exact hh.xl.smul hi)
    (by rw [map_smul]; exact hh.xr.smul hi)
    ((mul_le_of_le_one_left hc (sub_le_self _ hq)).trans_lt ha)
  rw [e₀, map_neg, map_smul, smul_eq_mul] at d₀
  rw [e₁, map_smul, smul_eq_mul] at d₁
  have h₀ := mul_le_mul_of_nonneg_left ((sub_le_sub_right p _).trans d₀) hi
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_sub_right r _).trans d₁) hq
  change _ ≤ potential n z a x
  linarith only [h₀,h₁,
    mul_nonneg (mul_nonneg (sq_nonneg q) (noise_nn (V := V) (T := T) n)) hc]

variable {ι : Type} (F : ι → Trade V T) (ok : ∀ s : Finset ι, OK (∑ i ∈ s, F i))
include ok

/-- Offers at indices in `t` exercised; those in `s` exercised fractionally. -/
lemma fractional
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : Paid z) (hn : 0 < n) (ha : 0 ≤ a)
    (s : Finset ι) (cheap : ∀ i ∈ s, cost (F i) < a)
    (t : Finset ι) (disj : Disjoint s t) :
    Fit (∑ i ∈ t, F i + q • ∑ i ∈ s, F i) ∧
      -(fee z + 4 * n * V.rank * T.rank * a) -
        2 * q * noise V T n * cost (∑ i ∈ s, F i) ≤
      potential n z a (∑ i ∈ t, F i + q • ∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [Finset.sum_empty, smul_zero, add_zero, map_zero, mul_zero, sub_zero]
    exact ⟨(ok t).toFit, (ok t).floor n z hz hn ha⟩
  | @insert i s hi ih =>
    rw [Finset.disjoint_insert_left] at disj
    rw [Finset.forall_mem_insert] at cheap
    have l := ih cheap.2 t disj.2
    have r := ih cheap.2 (insert i t) (Finset.disjoint_insert_right.mpr ⟨hi,disj.2⟩)
    rw [Finset.sum_insert disj.1, add_assoc, add_comm (F i)] at r
    have h : Fit (F i) := by simpa using (ok {i}).toFit
    rw [Finset.sum_insert hi, add_comm (F i), smul_add, ← add_assoc, map_add,
      mul_add, ← sub_sub]
    exact bern l.1 h r.1 hq hq' cheap.1 l.2 r.2

lemma finite_quote (hv : V.Neutral) (ht : T.Neutral)
    (hq : 0 < q) (hq' : q ≤ 1) (hz : Paid z) (hn : 0 < n) (ha : 0 ≤ a)
    (thin : fee z + 4 * n * V.rank * T.rank * a ≤ q^2)
    (s : Finset ι) (cheap : ∀ i ∈ s, cost (F i) < a) :
    ∃ (x : ℕ → V.Cut) (y : ℕ → T.Cut),
      (∀ i, Paid (x i) ∧ fee (x i) ≤ q * cost (∑ j ∈ s, F j) * V.rank) ∧
      (∀ i, Paid (y i) ∧ fee (y i) ≤ q * cost (∑ j ∈ s, F j) * T.rank) ∧
      quote n z x y (∑ j ∈ s, F j) ≤ 2 * noise V T n * cost (∑ j ∈ s, F j) + q := by
  have fl := fractional F ok hq.le hq' hz hn ha s cheap ∅ (by simp)
  rw [Finset.sum_empty, zero_add] at fl
  obtain ⟨g,p⟩ := fl
  set t := q • ∑ j ∈ s, F j
  rw [← smul_eq_mul (a := q), ← map_smul]
  refine ⟨picks a (left t), picks a (right t), ?_, ?_, ?_⟩
  · exact fun i => ⟨(g.vl.best _).1, (g.vl.best _).cost (by positivity) g.xl⟩
  · exact fun i => ⟨(g.vr.best _).1, (g.vr.best _).cost (by positivity) g.xr⟩
  · apply le_of_mul_le_mul_left _ hq
    rw [← smul_eq_mul, ← map_smul]
    refine (quote_self n z hv ht ha t).trans ?_
    linarith only [p,thin]

end Trade

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
