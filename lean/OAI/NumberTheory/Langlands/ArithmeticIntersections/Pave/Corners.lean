module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Topology.UnitInterval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Lattice

/-!
# Box ranks from corner ranks

In a cube with a pair of opposing flags per axis, product *lower*
bounds on corner ranks suffice to compute the rank of any rectangular
cell. (A corner has at most one restriction per axis.)

Proof: condition on a prefix or suffix on the first axis, apply induction
to compute all conditional cell ranks for the remaining axes, then
take a subinterval on the first axis as well.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

open Set Function unitInterval
open Finset hiding Icc

variable {ι L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

-- One-axis observation.
private lemma pair
    (z : L) (p q : I → L)
    (hp : ∀ t, p t ≤ z) (hq : ∀ t, q t ≤ z)
    (mono : Monotone p) (op : ∀ t, Disjoint (p t) (q t))
    (lp : ∀ t : I, rk z * (t : ℝ) ≤ rk (p t)) (lq : ∀ t : I, rk z * (1 - (t : ℝ)) ≤ rk (q t))
    (a b : I) :
    rk (p b ⊓ q a) = rk z * max ((b : ℝ) - a) 0 := by
  rcases le_total b a with h|h
  · rw [(Disjoint.mono_left (mono h) (op a)).eq_bot,
      max_eq_right (sub_nonpos.mpr (Subtype.coe_le_coe.mpr h))]
    simp
  have both (t : I) :
      rk (p t) = rk z * t ∧ rk (q t) = rk z * (1 - t) ∧ rk (p t ⊔ q t) = rk z := by
    have le := rk_mono (sup_le (hp t) (hq t))
    have add := rk_sup_add_rk_inf (p t) (q t)
    rw [(op t).eq_bot, rk_bot] at add
    constructor
    · linarith [lp t, lq t]
    constructor <;> linarith [lp t, lq t]
  have full : rk (p b ⊔ q a) = rk z :=
    le_antisymm (rk_mono (sup_le (hp _) (hq _))) <|
      (both a).2.2.ge.trans (rk_mono (sup_le_sup (mono h) le_rfl))
  have add := rk_sup_add_rk_inf (p b) (q a)
  rw [full, (both b).1, (both a).2.1] at add
  rw [max_eq_left (sub_nonneg.mpr (Subtype.coe_le_coe.mpr h))]
  linarith

private def len (a b : I) : ℝ := max (b - (a : ℝ)) 0
@[simp] private lemma len_zero (b : I) : len 0 b = b := by
  simpa only [len, Icc.coe_zero, sub_zero] using max_eq_left b.2.1
@[simp] private lemma len_one (a : I) : len a 1 = 1 - a := by
  simpa only [len, Icc.coe_one] using max_eq_left (sub_nonneg.mpr a.2.2)

private lemma one
    (z : L) (p q : I → L)
    (mono : Monotone p) (op : ∀ t, Disjoint (p t) (q t))
    (lower : ∀ a b, a = 0 ∨ b = 1 → rk z * len a b ≤ rk (z ⊓ (p b ⊓ q a)))
    (a b : I) :
    rk (z ⊓ (p b ⊓ q a)) = rk z * len a b := by
  rw [show z ⊓ (p b ⊓ q a) = (z ⊓ p b) ⊓ (z ⊓ q a) by rw [inf_inf_inf_comm, inf_idem]]
  refine pair z (fun t => z ⊓ p t) (fun t => z ⊓ q t) (fun _ => inf_le_left)
    (fun _ => inf_le_left) (fun _ _ h => inf_le_inf_left _ (mono h))
    (fun t => (op t).mono inf_le_right inf_le_right) ?_ ?_ a b
  · intro t
    rw [← len_zero t]
    exact (lower 0 t (.inl rfl)).trans (rk_mono (inf_le_inf_left _ inf_le_left))
  · intro t
    rw [← len_one t]
    exact (lower t 1 (.inr rfl)).trans (rk_mono (inf_le_inf_left _ inf_le_right))

private lemma main (u : Finset ι) (z : L) (p q : ι → I → L)
    (mono : ∀ i, Monotone (p i)) (op : ∀ i t, Disjoint (p i t) (q i t))
    (lower : ∀ a b : ι → I, (∀ i, a i = 0 ∨ b i = 1) →
      rk z * ∏ i ∈ u, len (a i) (b i) ≤ rk (z ⊓ u.inf fun i => p i (b i) ⊓ q i (a i)))
    (a b : ι → I) :
    rk (z ⊓ u.inf fun i => p i (b i) ⊓ q i (a i)) = rk z * ∏ i ∈ u, len (a i) (b i) := by
  classical
  induction u using Finset.induction_on generalizing z with
  | empty => simp
  | @insert i u hi ih =>
    have hlow (l r : I) (h : l = 0 ∨ r = 1)
        (a' b' : ι → I) (h' : ∀ i, a' i = 0 ∨ b' i = 1) :
        (rk z * len l r) * ∏ j ∈ u, len (a' j) (b' j) ≤
        rk ((z ⊓ (p i r ⊓ q i l)) ⊓ u.inf fun j => p j (b' j) ⊓ q j (a' j)) := by
      specialize lower (update a' i l) (update b' i r) (by
        intro j
        by_cases hj : j = i
        · simpa only [hj, update_self]
        · simpa only [update_of_ne hj] using h' j)
      rw [prod_insert hi, inf_insert, update_self, update_self] at lower
      rw [mul_assoc, inf_assoc]
      convert lower using 1
      · congr 2
        apply Finset.prod_congr rfl
        intro j hj
        have ne : j ≠ i := ne_of_mem_of_not_mem hj hi
        simp [ne]
      · congr 3
        apply Finset.inf_congr rfl
        intro j hj
        have ne : j ≠ i := ne_of_mem_of_not_mem hj hi
        simp [ne]
    have first (l r : I) : rk (z ⊓ (p i r ⊓ q i l)) = rk z * len l r := by
      refine one z _ _ (mono i) (op i) (fun l r h => ?_) l r
      simpa using (hlow l r h 0 1 (fun _ => .inl rfl)).trans (rk_mono inf_le_left)
    have tail := ih z (by
      intro a' b' h'
      simpa using (hlow 0 1 (.inl rfl) a' b' h').trans (rk_mono (inf_le_inf inf_le_left le_rfl)))
    rw [inf_insert, prod_insert hi, inf_comm (p i _ ⊓ q i _), ← inf_assoc,
      mul_comm (len ..), ← mul_assoc, ← tail]
    refine one _ _ _ (mono i) (op i) (fun l r h => ?_) _ _
    have e := ih (z ⊓ (p i r ⊓ q i l)) (by
      intro a' b' h'
      rw [first]
      exact hlow _ _ h _ _ h')
    rw [inf_assoc, inf_comm _ (p i r ⊓ q i l), ← inf_assoc, e, first, tail, mul_right_comm]

public theorem rk_box_of_corners [Fintype ι] (z : L) (p q : ι → ℝ → L)
    (mono : ∀ i, MonotoneOn (p i) (Icc 0 1))
    (op : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (p i t) (q i t))
    (lower : ∀ a b : ι → ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → (∀ i, a i = 0 ∨ b i = 1) →
      rk z * ∏ i, max (b i - a i) 0 ≤ rk (z ⊓ ⨅ i, (p i (b i) ⊓ q i (a i))))
    {a b : ι → ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    rk (z ⊓ ⨅ i, (p i (b i) ⊓ q i (a i))) = rk z * ∏ i, max (b i - a i) 0 := by
  rw [← Finset.inf_univ_eq_iInf]
  refine main Finset.univ z (fun i t => p i t) (fun i t => q i t)
    (fun i x y h => mono i x.2 y.2 h) (fun i t => op i _ t.2)
    ?_ (fun i => ⟨a i, ha.1 i, ha.2 i⟩) (fun i => ⟨b i, hb.1 i, hb.2 i⟩)
  intro a b h
  rw [Finset.inf_univ_eq_iInf]
  exact lower (fun i => a i) (fun i => b i)
    ⟨fun i => (a i).2.1, fun i => (a i).2.2⟩ ⟨fun i => (b i).2.1, fun i => (b i).2.2⟩
    (fun i => (h i).imp (congrArg _) (congrArg _))

/-- Version with families of flags. The cuts all end at `z`.
Have a product lower bound for any selection using one site per axis.
Then we get the rank rule in coordinates using two sites on each axis,
provided that their flags are opposite. -/
public theorem rk_cell_of_lower {S : Type} [Fintype ι] (z : L)
    (jet : ι → S → ℝ → L)
    (mono : ∀ i s, MonotoneOn (jet i s) (Icc 0 1))
    (one : ∀ i s, jet i s 1 = z)
    (lower : ∀ s : ι → S, ∀ y ∈ Icc (0 : ι → ℝ) 1,
      rk z * (∏ i, y i) ≤ rk (z ⊓ ⨅ i, jet i (s i) (y i)))
    (s t : ι → S) (op : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      Disjoint (jet i (s i) u) (jet i (t i) (1 - u)))
    {a b : ι → ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    rk (z ⊓ ⨅ i, (jet i (s i) (b i) ⊓ jet i (t i) (1 - a i))) =
      rk z * ∏ i, max (b i - a i) 0 := by
  refine rk_box_of_corners z (fun i => jet i (s i))
    (fun i u => jet i (t i) (1 - u)) (fun i => mono _ _) op ?_ ha hb
  intro a b ha hb h
  let v i := if a i = 0 then s i else t i
  let y i := max (b i - a i) 0
  have hy : y ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun _ => le_max_right .., fun i =>
      max_le ((sub_le_self _ (ha.1 i)).trans (hb.2 i)) zero_le_one⟩
  refine (lower v y hy).trans <| rk_mono ?_
  refine le_inf inf_le_left <| le_iInf fun i => ?_
  let z' := z ⊓ ⨅ i, jet i (v i) (y i)
  have h1 : z' ≤ jet i (v i) (y i) := inf_le_right.trans (iInf_le _ _)
  have h2 : z' ≤ z := inf_le_left
  by_cases hi : a i = 0
  · rw [hi, sub_zero, one]
    refine le_inf ?_ h2
    simpa only [v, y, ite_eq_left hi, hi, sub_zero, max_eq_left (show 0 ≤ b i from hb.1 i)] using h1
  · have e := (h i).resolve_left hi
    rw [e, one]
    refine le_inf h2 ?_
    simpa only [v, y, ite_eq_right hi, e, max_eq_left (show 0 ≤ 1 - a i from sub_nonneg.mpr (ha.2 i))] using h1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
