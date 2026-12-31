module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Langlands.RootsExpand
public import OAI.NumberTheory.Langlands.MerUnits.LocalFinite

/-!
Base change of the single local factor under expansion of roots.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders

open Extensions

open _root_.Polynomial

variable {d : ℕ} (hd : 0 < d) (A : Multiset ℂ)

private lemma eulerReverse {t : ℂ} (ht : t ≠ 0) :
    (A.map (fun a => 1 - a*t)).prod =
      (A.map (fun a => X-C a)).prod.eval t⁻¹ * t ^ A.card := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, ih,
      eval_mul, eval_sub, eval_X, eval_C]
    rw [show 1 - a*t = (t⁻¹-a)*t by rw [sub_mul, inv_mul_cancel₀ ht]]
    ring

include hd in
private lemma eulerExpand {t : ℂ} (ht : t ≠ 0) :
    ((A.expandRoots d).map (fun a => 1 - a*t)).prod =
      (A.map (fun a => 1 - a*(t^d))).prod := by
  rw [eulerReverse _ ht, eulerReverse _ (pow_ne_zero _ ht),
    Multiset.prod_expandRoots hd A, expand_eq_comp_X_pow,
    eval_comp, eval_pow, eval_X, inv_pow, Multiset.card_expandRoots, pow_mul]

open MerUnits

include hd in
theorem ofRoots_expand {q : ℕ} (hq : 1 < q) :
    ofRoots q (A.expandRoots d) = ofRoots (q^d) A := by
  ext s
  have : 0 < q := by omega
  have h : (q : ℂ)^(-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast this.ne'))
  rw [ofRoots_apply hq, ofRoots_apply (one_lt_pow₀ hq hd.ne'), eulerExpand hd _ h,
    Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

end OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders
