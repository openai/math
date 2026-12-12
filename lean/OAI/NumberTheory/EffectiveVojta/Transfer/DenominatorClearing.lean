module

public import OAI.NumberTheory.EffectiveVojta.Transfer.ExpansionBounds

/-!
# Full bound over rationals via denominator expansions

We use all denominators of all menu coordinates as target auxiliaries for a
single expansion. Each local choice of chart takes:

* Its own numerator and denominator coordinates. At each finite place the
  sum of absolute logs for numerator and denominator is the absolute log
  for the original coordinate.
* For all other charts, just one of numerator or denominator per coordinate,
  chosen free at this place.

This yields exactly the original log enhancement (net of the full cost), now
with all integral coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

namespace Denominators

variable [DecidableEq A]

def expand : Expansion P (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then P.y j.1 j.2 else 1
  w_ne p j := by
    split
    · exact P.y_ne _ _
    · exact one_ne_zero
  w_mem p j := by
    split
    · exact P.generates _ _
    · exact one_mem _
  w_mod p j := by
    split
    · exact P.modest _ _
    · exact one_mem _

variable (r : A × I → M.Q)

lemma right (p j) :
    (expand P).coords r p (.inr j) =
      if j.1 ≠ p.1 ∧ p.2 j then P.y j.1 j.2 * r j else r j := by
  simp [Expansion.coords, Expansion.z, expand, ite_mul]

lemma own (p i) : (expand P).coords r p (.inr (p.1, i)) = r (p.1, i) := by
  simp [right]

lemma left (p i) :
    (expand P).coords r p (.inl i) = P.y p.1 i * r (p.1, i) := by
  change P.y p.1 i * (expand P).coords r p (.inr (p.1, i)) ^ (1 : ℤ) = _
  rw [zpow_one, own]

lemma pair (v : M.Place .rat) {x d : M.Q} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : M.logAbs d v = -max (M.logAbs x v) 0) :
    |M.logAbs (x * d) v| + |M.logAbs d v| = |M.logAbs x v| := by
  rw [M.logAbs_mul hx hd, Cost.add_apply, he]
  rcases le_total (M.logAbs x v) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]

lemma choice [Fintype A] (v : M.Place .rat) (hr : ∀ j, r j ≠ 0)
    (he : ∀ j, ¬v.IsInf → M.logAbs (r j) v = -max (M.logAbs (P.y j.1 j.2) v) 0)
    (a : A) :
    ∃ b, full ((expand P).coords r (a, b)) v = full (P.y a) v := by
  by_cases hv : v.IsInf
  · exact ⟨default, by rw [full_inf _ hv, full_inf _ hv]⟩
  let b (j : A × I) := decide (0 ≤ M.logAbs (P.y j.1 j.2) v)
  have hz (j : A × I) (hj : j.1 ≠ a) :
      M.logAbs ((expand P).coords r (a, b) (.inr j)) v = 0 := by
    rw [right]
    dsimp only
    by_cases h : 0 ≤ M.logAbs (P.y j.1 j.2) v
    · rw [ite_eq_left ⟨hj, decide_eq_true h⟩, M.logAbs_mul (P.y_ne _ _) (hr _), Cost.add_apply,
        he _ hv, max_eq_left h, add_neg_cancel]
    · rw [ite_eq_right (fun he' => h (of_decide_eq_true he'.2)), he _ hv,
        max_eq_right (not_le.mp h).le, neg_zero]

  use b
  rw [full_fin _ hv, full_fin _ hv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [left, own]
    exact pair v (P.y_ne _ _) (hr _) (he (a, i) hv)
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')

end Denominators

open Denominators

public theorem fullBound [Finishing M] (hb : FullBound h True) : FullBound h False := by
  classical
  intro I A _ _ _ P _ g hg
  choose r hr hd hm hn he using fun j : A × I => AuxiliaryLaws.den (P.y j.1 j.2)
  refine (expand P).compare hb hr ?_ ?_ ?_
  · intro j
    exact (show Modest H _ from P.modest j.1 j.2).of_le (M.height_nonneg _) (hm j)
  · refine fun _ => ⟨fun _ _ => rfl, fun p k => ?_⟩
    cases k with
    | inl i =>
      rw [left]
      exact hn (p.1, i)
    | inr j =>
      rw [right]
      split
      · exact hn j
      · exact hd j
  · intro v
    obtain ⟨a, ha⟩ := hg v
    obtain ⟨b, eb⟩ := choice P r v hr (fun j => he j v) a
    exact ⟨(a, b), by rwa [eb]⟩

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
