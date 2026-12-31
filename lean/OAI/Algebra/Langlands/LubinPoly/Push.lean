module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial products over fibers

The operator taking product over preimages under `X^q+tX`.
-/

public section
noncomputable section

namespace OAI.Algebra.Langlands.LubinPoly

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

@[expose] def F (q : ℕ) (t : R) : R[X] := X ^ q + C t * X

/-- Polynomial norm operator. -/
def push (q : ℕ) (t : R) (h : R[X]) : R[X] :=
  resultant (F q (C t) - C X) (h.map C)

abbrev res (f h : R[X]) : R := resultant f h

theorem res_map [Nontrivial S] (r : R →+* S) {f : R[X]} (hf : f.Monic) (h) :
    res (f.map r) (h.map r) = r (res f h) := by
  unfold res
  rw [← resultant_map_map, ← hf.natDegree_map r]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := r) (p := h))
  rw [hk, resultant_add_right_deg _ _ _ _ k le_rfl, (hf.map r).coeff_natDegree, one_pow, one_mul]

theorem res_mul {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (h) :
    res (f*g) h = res f h * res g h := by
  unfold res
  rw [hf.natDegree_mul hg, resultant_mul_left _ _ _ _ le_rfl]

theorem map_F (r : R →+* S) (q : ℕ) (t) :
    (F q t).map r = F q (r t) := by simp [F]

variable [Nontrivial R] [Nontrivial S] {q : ℕ} (hq : 1 < q)
include hq

private theorem lt (t : R) : degree (C t * X) < degree (X ^ q : R[X]) := by
  rw [degree_X_pow]
  exact lt_of_le_of_lt (show _ ≤ 1 by compute_degree!) (by exact_mod_cast hq)

theorem monic_F (t : R) : (F q t).Monic := (monic_X_pow q).add_of_left (lt hq t)

theorem natDegree_F (t : R) : (F q t).natDegree = q := by
  exact natDegree_eq_of_degree_eq_some (by rw [F, degree_add_eq_left_of_degree_lt (lt hq t),
    degree_X_pow])

theorem monic_fiber (t a : R) : (F q t - C a).Monic :=
  (monic_F hq t).sub_of_left (by
    rw [degree_eq_natDegree (monic_F hq t).ne_zero, natDegree_F hq]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.zero_lt_of_lt hq))

theorem push_apply (r : R[X] →+* S) (t : R) (h : R[X]) :
    r (push q t h) =
      res (F q (r (C t)) - C (r X)) (h.map (r.comp C)) := by
  change r (res _ _) = _
  rw [← res_map r (monic_fiber hq _ _), Polynomial.map_sub, map_F, map_C, map_map]

theorem map_push (r : R →+* S) (t : R) (h : R[X]) :
    (push q t h).map r = push q (r t) (h.map r) := by
  change mapRingHom r _ = res _ _
  rw [push_apply hq, show (mapRingHom r).comp C = C.comp r from RingHom.ext (fun _ => map_C ..),
    map_map, show mapRingHom r (C t) = C (r t) from map_C _,
    show mapRingHom r X = X from map_X _]

theorem eval_push (a t : R) (h : R[X]) :
    (push q t h).eval a = res (F q t - C a) h := by
  change evalRingHom a _ = _
  rw [push_apply hq, show (evalRingHom a).comp C = .id _ from RingHom.ext fun _ => eval_C]
  simp

theorem frobenius (p n : ℕ) [Fact p.Prime] [CharP R p] (he : q = p^n) (h : R[X]) :
    push q 0 h = h.map (iterateFrobenius R p n) := by
  subst q
  apply expand_injective (Nat.zero_lt_of_lt hq)
  rw [← map_expand, map_iterateFrobenius_expand]
  let r := (expand R (p^n)).toRingHom
  have hC : r.comp C = C := RingHom.ext fun _ => expand_C ..
  have hX : r X = X^(p^n) := expand_X ..
  change r _ = _
  rw [push_apply hq, hC, hX, map_zero, map_zero, F, map_zero, zero_mul, add_zero,
    map_pow, ← sub_pow_char_pow]
  unfold res
  rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one, resultant_X_sub_C_pow_left _ _ _ _ le_rfl, eval_map, eval₂_C_X]

omit hq [Nontrivial R] [Nontrivial S] in
private theorem dvd_of_map (r : R →+* S) (t : R) (hr : ∀ x, r x = 0 → t ∣ x)
    (f : R[X]) (h : f.map r = 0) : C t ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  intro n
  apply hr
  rw [← coeff_map, h, coeff_zero]

private theorem delta (t : R) (g d : R[X]) :
    ∃ b : R[X][X], ∀ (S : Type) [CommRing S] [Nontrivial S] (r : R[X] →+* S),
      push q (r (C t)) (g.map (r.comp C) + C (r X) * d.map (r.comp C)) -
        push q (r (C t)) (g.map (r.comp C)) = C (r X) * b.map r := by
  let f := push q (C t) (g.map C + C X * d.map C) - push q (C t) (g.map C)
  have hz : f.map (evalRingHom 0) = 0 := by
    unfold f
    rw [Polynomial.map_sub, map_push hq, map_push hq, Polynomial.map_add, Polynomial.map_mul,
      map_C, show evalRingHom (0:R) X = 0 from eval_X, map_zero, zero_mul, add_zero, sub_self]
  obtain ⟨b, hb⟩ := dvd_of_map _ X (fun x hx => by
    simpa using (dvd_iff_isRoot.mpr (show x.IsRoot 0 from hx))) f hz
  refine ⟨b, fun S _ _ r => ?_⟩
  rw [← map_C, ← Polynomial.map_mul, ← hb]
  unfold f
  rw [Polynomial.map_sub, map_push hq, map_push hq, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_map, map_map]

section

variable (r : R →+* S) (t : R) (ht : r t = 0) (hr : ∀ x, r x = 0 → t ∣ x)
  (p n : ℕ) [Fact p.Prime] [CharP S p] (he : q = p^n)
include ht hr he

theorem gain [NoZeroDivisors S] {a} (ha : r a = 0) (f g : R[X]) (h : C a ∣ f - g) :
    C (a*t) ∣ push q t f - push q t g := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨b, hb⟩ := delta hq t g d
  have h := hb S[X] (mapRingHom r)
  rw [show mapRingHom r (C t) = C (r t) from map_C _, ht, map_zero,
    show mapRingHom r X = X from map_X _, frobenius hq p n he, frobenius hq p n he,
    Polynomial.map_add, add_sub_cancel_left, Polynomial.map_mul, map_C,
    iterateFrobenius_def, ← he, map_pow] at h
  have hz : C X ∣ b.map (mapRingHom r) := by
    apply (mul_dvd_mul_iff_left (show (C X : S[X][X]) ≠ 0 from C_ne_zero.mpr X_ne_zero)).mp
    rw [← h, ← sq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hq) _
  have hval : C t ∣ b.map (evalRingHom a) := by
    apply dvd_of_map r t hr
    have sq : r.comp (evalRingHom a) = (evalRingHom 0).comp (mapRingHom r) := by
      apply ringHom_ext
      · intro x; simp
      · simp [ha]
    obtain ⟨u, hu⟩ := hz
    rw [map_map, sq, ← map_map, hu, Polynomial.map_mul, map_C]
    simp
  have ha' := hb R (evalRingHom a)
  rw [show (evalRingHom a).comp C = .id _ from RingHom.ext fun _ => eval_C,
    Polynomial.map_id, Polynomial.map_id,
    show evalRingHom a (C t) = t from eval_C,
    show evalRingHom a X = a from eval_X,
    ← hd, add_sub_cancel] at ha'
  rw [ha', _root_.map_mul]
  exact mul_dvd_mul_left _ hval

variable (hs : ∀ x : S, x ^ q = x)
include hs

omit hr in
theorem push_mod (h : R[X]) : (push q t h).map r = h.map r := by
  rw [map_push hq, ht, frobenius hq p n he,
    show iterateFrobenius S p n = .id _ from RingHom.ext fun x => by
      rw [iterateFrobenius_def, ← he, hs]; rfl,
    Polynomial.map_id]

omit hr in
theorem iterate_mod (h : R[X]) (k : ℕ) :
    ((push q t)^[k] h).map r = h.map r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', push_mod hq r t ht p n he hs, ih]

theorem gain_iterate [NoZeroDivisors S] (h : R[X]) (k : ℕ) :
    C (t^(k+1)) ∣ (push q t)^[k+1] h - (push q t)^[k] h := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, Function.iterate_zero_apply, Function.iterate_one]
    apply dvd_of_map r t hr
    rw [Polynomial.map_sub, push_mod hq r t ht p n he hs, sub_self]
  | succ k ih =>
    rw [pow_succ, Function.iterate_succ_apply']
    nth_rw 2 [Function.iterate_succ_apply']
    exact gain hq r t ht hr p n he (by simp [ht]) _ _ ih

end

omit hq in
theorem res_linear (a : R) (h : R[X]) : res (X - C a) h = h.eval a := by
  unfold res
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]

private theorem comp_prod (t : R) (h : R[X]) (s : Multiset R) :
    let g := (s.map fun a => X - C a).prod
    g.Monic ∧ res (g.comp (F q t)) h = res g (push q t h) := by
  induction s using Multiset.induction_on with
  | empty => simp [res]
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨(monic_X_sub_C _).mul ih.1, ?_⟩
    rw [mul_comp, sub_comp, X_comp, C_comp, res_mul (monic_X_sub_C _) ih.1,
      res_mul (monic_fiber hq _ _) (ih.1.comp (monic_F hq _) (by rw [natDegree_F hq]; omega)),
      ih.2, res_linear, eval_push hq]

@[expose] def primitive (q : ℕ) (t : R) : ℕ → R[X]
  | 0 => X^(q-1) + C t
  | n+1 => (primitive q t n).comp (F q t)

theorem monic_primitive (t : R) (n : ℕ) : (primitive q t n).Monic := by
  induction n with
  | zero =>
    rw [primitive]
    refine (monic_X_pow _).add_of_left ?_
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.sub_pos_of_lt hq)
  | succ n ih =>
    rw [primitive]
    exact ih.comp (monic_F hq _) (by rw [natDegree_F hq]; omega)

theorem natDegree_primitive [NoZeroDivisors R] (t : R) (n : ℕ) :
    (primitive q t n).natDegree = (q-1)*q^n := by
  induction n with
  | zero => rw [primitive, natDegree_add_C, natDegree_X_pow, pow_zero, mul_one]
  | succ n ih => rw [primitive, natDegree_comp, ih, natDegree_F hq, pow_succ, mul_assoc]

omit [Nontrivial R] [Nontrivial S] hq in
theorem map_primitive (r : R →+* S) (t : R) (n : ℕ) :
    (primitive q t n).map r = primitive q (r t) n := by
  induction n with
  | zero => simp [primitive]
  | succ n ih => rw [primitive, map_comp, map_F, ih, primitive]

omit [Nontrivial R] in
theorem primitive_eval_zero (t : R) (n : ℕ) : (primitive q t n).eval 0 = t := by
  induction n with
  | zero => rw [primitive, eval_add, eval_pow, eval_X, zero_pow (by omega), eval_C, zero_add]
  | succ n ih => rw [primitive, eval_comp, F, eval_add, eval_pow, eval_X, eval_mul, eval_X,
      zero_pow (by omega), mul_zero, add_zero, ih]

variable [IsDomain S] (r : R →+* S) (hr : Function.Injective r)
  (hs : ∀ f : S[X], f.Splits)
include hr hs
omit [Nontrivial S]

theorem res_comp (t : R) {g : R[X]} (hg : g.Monic) (h : R[X]) :
    res (g.comp (F q t)) h = res g (push q t h) := by
  apply hr
  rw [← res_map _ (hg.comp (monic_F hq _) (by rw [natDegree_F hq]; omega)), ← res_map _ hg,
    map_push hq, map_comp, map_F, (hs _).eq_prod_roots_of_monic (hg.map r)]
  exact (comp_prod hq ..).2

theorem ratio (t : R) (h : R[X]) (n : ℕ) :
    res (primitive q t n) h * ((push q t)^[n] h).eval 0 =
      ((push q t)^[n+1] h).eval 0 := by
  induction n generalizing h with
  | zero =>
    rw [Function.iterate_zero_apply, zero_add, Function.iterate_one, eval_push hq,
      ← res_linear, ← res_mul (monic_primitive hq _ _) (monic_X_sub_C _), map_zero,
      sub_zero, sub_zero, primitive, add_mul, ← pow_succ, Nat.sub_add_cancel hq.le]
    rfl
  | succ n ih =>
    rw [primitive, res_comp hq r hr hs _ (monic_primitive hq _ _)]
    exact ih _

end OAI.Algebra.Langlands.LubinPoly
