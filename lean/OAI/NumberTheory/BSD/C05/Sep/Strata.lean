module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Stratified sampling with a deletion bound

Select one position independently in each group of size h.
A leave-one argument compares sums over all positions with sums over
the selection, even for summands allowed to depend on the selection
at a controlled cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep.Strata
open Finset
open scoped BigOperators

variable {P G H : Type} [Fintype G] (e : G × H ≃ P)

/-- Embedding of selected positions. -/
def pick (ω : G → H) : G ↪ P where
  toFun g := e (g, ω g)
  inj' _ _ h := congrArg Prod.fst (e.injective h)

/-- Set of selected positions. -/
def sample (ω : G → H) : Finset P := univ.map (pick e ω)

set_option backward.isDefEq.respectTransparency false in
lemma mem_sample (ω : G → H) (i : P) :
    i ∈ sample e ω ↔ ∃ g, e (g, ω g) = i := by
  simp [sample, pick]

lemma pick_mem (ω : G → H) (g : G) :
    e (g, ω g) ∈ sample e ω :=
  (mem_sample ..).mpr ⟨_, rfl⟩

lemma sum_sample {M : Type*} [AddCommMonoid M] (ω : G → H) (f : P → M) :
    ∑ i ∈ sample e ω, f i = ∑ g, f (e (g, ω g)) :=
  sum_map _ (pick e ω) f

variable [DecidableEq G] [DecidableEq P]

private def drop (g : G) (ω : G → H) : Finset P :=
  (sample e ω).erase (e (g, ω g))

omit [DecidableEq G] in
private lemma mem_drop (g : G) (ω : G → H) (i : P) :
    i ∈ drop e g ω ↔ ∃ k, k ≠ g ∧ e (k, ω k) = i := by
  rw [drop, mem_erase, mem_sample]
  constructor
  · rintro ⟨hne, k, rfl⟩
    exact ⟨k, by rintro rfl; exact hne rfl, rfl⟩
  · rintro ⟨k, hne, rfl⟩
    exact ⟨fun h => hne (congrArg Prod.fst (e.injective h)), k, rfl⟩

private lemma drop_update (g : G) (ω : G → H) (h : H) :
    drop e g (Function.update ω g h) = drop e g ω := by
  ext
  simp only [mem_drop]
  refine exists_congr (fun _ => and_congr_right (fun hne => ?_))
  rw [Function.update_of_ne hne]

variable [Fintype H] [Nonempty H]

open EllipticRank.Inv.Palette in
private lemma expect_drop (g : G) (f : Finset P → H → ℝ) :
    𝔼 ω, 𝔼 h, f (drop e g ω) h = 𝔼 ω, f (drop e g ω) (ω g) := by
  symm
  rw [expect_update _ g]
  simp only [drop_update, Function.update_self]

variable (f cost : Finset P → P → ℝ)

private lemma group (hdel : ∀ t i, i ∈ t → ∀ j, |f t j - f (t.erase i) j| ≤ cost t i)
    (g : G) :
    𝔼 ω, 𝔼 h, f (sample e ω) (e (g, h)) ≤
      𝔼 ω, (f (sample e ω) (e (g, ω g)) + 2 * cost (sample e ω) (e (g, ω g))) := by
  have hc (ω : G → H) (j : P) :
      |f (sample e ω) j - f (drop e g ω) j| ≤ cost (sample e ω) (e (g, ω g)) :=
    hdel _ _ (pick_mem ..) _
  calc
    _ ≤ 𝔼 ω, 𝔼 h, (f (drop e g ω) (e (g, h)) + cost (sample e ω) (e (g, ω g))) :=
      expect_le_expect (fun ω _ => expect_le_expect (fun h _ => by cash only [hc ω (e (g, h))]))
    _ ≤ _ := by
      simp only [expect_add_distrib, Fintype.expect_const]
      rw [expect_drop e g (fun t h => f t (e (g, h))),
        ← expect_add_distrib, ← expect_add_distrib]
      exact expect_le_expect (fun ω _ => by cash only [hc ω (e (g, ω g))])

lemma leave_one [Fintype P] (C : ℝ)
    (hdel : ∀ t i, i ∈ t → ∀ j, |f t j - f (t.erase i) j| ≤ cost t i)
    (hb : ∀ t, ∑ i ∈ t, cost t i ≤ C) :
    (𝔼 ω, ∑ i, f (sample e ω) i) / Fintype.card H ≤
      (𝔼 ω, ∑ i ∈ sample e ω, f (sample e ω) i) + 2 * C := by
  have hsplit (t : Finset P) :
      (∑ i, f t i) / Fintype.card H = ∑ g, 𝔼 h, f t (e (g,h)) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Fintype.expect_eq_sum_div_card, sum_div]
  simp only [expect_div, hsplit]
  rw [expect_sum_comm]
  refine (sum_le_sum (fun g _ => group e f cost hdel g)).trans ?_
  rw [← expect_sum_comm]
  have hb' := expect_le univ_nonempty (fun ω _ => hb (sample e ω))
  simp only [sum_add_distrib, ← mul_sum, expect_add_distrib, ← mul_expect, sum_sample] at *
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb' (by norm_num))

end OAI.NumberTheory.BSD.Sep.Strata
