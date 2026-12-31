module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstIndex
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Slot bookkeeping along a radix

This part of the height argument works for arbitrary cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open OrdFrame Mixed

variable {o : OrdFrame} {T : PlaceTower}
  (M : Machine o T) {F : GField} {m : o.Axes} {U V : o.Width} {i : Ix} {n : ℕ}

lemma h_nonneg {X} (x : Sb (M.gen X)) : 0 ≤ M.h x :=
  EReal.neg_nonneg.mpr ((M.flat 0).d_nonpos _ _)

lemma win_kernel (h : Hop U.w V.w i) (v : FinPlace (T.K n)) (a b : ℝ) :
    (((M.win n v).map (rad F m U V i)).seg a b).ker =
      M.sp n v (M.index F m U i) a b := by
  rw [← M.rad_ker h]
  exact ((M.flat n).strict (rad F m U V i) |>.sp_ker v a b).symm

/-- Local loss to an index kernel. -/
def debit (x : M.Slab F m U) (i : Ix) (v : FinPlace (T.K n)) (a b : ℝ) :=
  rk (M.sp n v x a b ⊓ M.sp n v (M.index F m U i) a b)

lemma debit_nonneg (x : M.Slab F m U) (i : Ix) (v : FinPlace (T.K n)) (a b : ℝ) :
    0 ≤ M.debit x i v a b :=
  rk_nonneg _

/-- An inspection of a radial pair `x,y` sharp in rank. -/
structure Journal (x : M.Slab F m U) (i : Ix) (y : M.Slab F m V) : Prop where
  hop : Hop U.w V.w i
  push : (M.gen.map (rad F m U V i)).push x = y
  rk_eq : rk x = rk y

namespace Journal

variable {M} {x : M.Slab F m U} {y : M.Slab F m V} (J : M.Journal x i y)
include J

lemma indep : x ⊓ M.index F m U i = ⊥ := by
  have h : rk ((M.gen.map (rad F m U V i)).push x) +
      rk (x ⊓ (M.gen.map (rad F m U V i)).ker) = rk x :=
    (len M.G).sb_push_add _ _
  rw [M.rad_ker J.hop, J.push, J.rk_eq] at h
  exact (eq_of_le_of_rk_ge bot_le (by rw [rk_bot, (add_eq_left.mp h)])).symm

lemma offset : M.d _ (x ⊔ M.index F m U i) = M.d _ y := by
  rw [← J.push, ← M.rad_ker J.hop, ← Mor.pull_push]
  exact (M.flat 0).d_pull (M.epic_rad J.hop) _

lemma budget (s : Finset (FinPlace (T.K n))) (a b : FinPlace (T.K n) → ℝ) :
    M.h y + ↑(∑ v ∈ s, v.toPlace.weight * M.debit x i v (a v) (b v)) ≤ M.h x := by
  have hbot (v : FinPlace (T.K n)) (t u : ℝ) :
      (len _).sb (M.sp n v (⊥ : M.Slab F m U) t u) = 0 :=
    by
      have e : M.sp n v (⊥ : M.Slab F m U) t u = ⊥ := (M.ar n).sp_bot v _ t u
      rw [e, Length.sb_bot]
  have h := M.angle n _ x (M.index F m U i) s a b
  rw [J.indep, J.offset, M.d_index, M.d_bot, add_zero, add_zero] at h
  simp_rw [hbot, sub_zero] at h
  have hh := EReal.neg_le_neg_iff.mpr h
  rw [EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))] at hh
  exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp hh

/-- Claim some fixed loss once on each sector over p; one additional
term may be debited on a sector away from p. -/
lemma claim_away (p : Nat.Primes) {s : ℝ}
    (claim : ∀ v : AbovePrime (T.K n) p, ∃ H, s ≤ M.debit x i v.1 0 H)
    (w : FinPlace (T.K n)) (hw : w.p ≠ p) (t : ℝ) :
    M.h y + ↑(w.toPlace.weight * M.debit x i w 0 t + s) ≤ M.h x := by
  classical
  let b (v : FinPlace (T.K n)) :=
    if h : v.p = p then (claim ⟨v,h⟩).choose else t
  have bw : b w = t := dite_eq_right hw
  refine le_trans ?_ (J.budget (insert w (FinPlace.placesOver _ p)) (fun _ => 0) b)
  rw [Finset.sum_insert ((w.mem_placesOver p).not.mpr hw), bw]
  refine add_le_add_right (EReal.coe_le_coe ?_) _
  refine add_le_add_right ?_ _
  calc
    s = ∑ v ∈ FinPlace.placesOver (T.K n) p, v.toPlace.weight * s := by
      rw [← Finset.sum_mul, FinPlace.sum_weight_placesOver, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ v.toPlace.weight_pos.le
      dsimp only [b]
      rw [dite_eq_left ((v.mem_placesOver p).mp hv)]
      exact (claim ⟨v, (v.mem_placesOver p).mp hv⟩).choose_spec

lemma claim (p : Nat.Primes) {s : ℝ}
    (claim : ∀ v : AbovePrime (T.K n) p, ∃ H, s ≤ M.debit x i v.1 0 H) :
    M.h y + ↑s ≤ M.h x := by
  obtain ⟨q,hq⟩ := exists_ne p
  obtain ⟨w⟩ : Nonempty (AbovePrime (T.K n) q) := by
    by_contra! h
    have := FinPlace.sum_weight_abovePrime (T.K n) q
    simp at this
  exact le_trans
    (add_le_add_right (EReal.coe_le_coe <| le_add_of_nonneg_left
      (mul_nonneg w.1.toPlace.weight_pos.le (M.debit_nonneg ..))) _)
    (J.claim_away p claim w.1 (by rw [w.2]; exact hq) 0)

end Journal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
