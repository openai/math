module
public import OAI.NumberTheory.Beal.Pair.FifthBase
import Mathlib.FieldTheory.Finite.Basic

/-!
# Local obstruction: split primes

Let `q ≡ 1 mod 15`. In the residue field, we have a choice of
four primitive fifth roots; for each root `r`, the condition `twist`
restricts `x + r*y` by its cubic character computed using
exponent `(q-1)/3`.

One can simultaneously scale `b` by a nonzero scalar and `x, y` by
its cube. Thus, using `sum`, only a one-dimensional search is needed,
over `y` with `b = 0` or `1`. In the applications, there is either no
point (this is for `u = 2`), or `x*y` must vanish (`d = u = 0`), or
`b` must vanish (cases `d+u = 1`).

See `FifthBase.lean` for background and interface.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Pair.Fifth

private def target {R : Type*} [CommRing R] (d u : ℕ) (x y b : R) : R :=
  if u = 2 then 1 else if d + u = 0 then x*y else b

private def char {q : ℕ} (a : ZMod q) : ZMod q :=
  (a.val ^ ((q-1)/3) : ℕ)

private def test {q : ℕ} (d u : ℕ) (x y r : ZMod q) : Bool :=
  phi r != 0 || x+r*y == 0 ||
  char (x+r*y) == char ((r-1)^d * (1+r)^u)

private def allResidues (q : ℕ) (f : ZMod q → Bool) : Bool :=
  (List.range (q/32+1)).all fun i =>
    (List.range 32).all fun j => f ((32*i+j : ℕ) : ZMod q)

private def check (d u q root : ℕ) : Bool :=
  decide (q.Prime) && (3 * ((q-1)/3) == q-1) &&
    ([0,1] : List (ZMod q)).all fun b =>
      allResidues q fun y =>
        let x := 25^d * b^3 - y
        let r : ZMod q := root
        target d u x y b == 0 ||
        (x == 0 && y == 0) ||
        !([r, r^2, r^3, r^4].all (test d u x y))

private theorem allResidues_ok {q : ℕ} [NeZero q] {f : ZMod q → Bool}
    (h : allResidues q f = true) (y : ZMod q) : f y = true := by
  simp only [allResidues, List.all_eq_true, List.mem_range] at h
  have := y.val_lt
  specialize h (y.val/32) (by omega) (y.val%32) (by omega)
  rwa [Nat.div_add_mod, ZMod.natCast_zmod_val] at h

private theorem test_ok {q d u : ℕ} [Fact q.Prime] {x y b : ℤ}
    (h : Conditions x y b d u) (he : 3 * ((q-1)/3) = q-1)
    (v r : ZMod q) : test d u (v^3*(x : ZMod q)) (v^3*(y : ZMod q)) r = true := by
  simp only [test, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  by_cases hr : phi r = 0
  · obtain ⟨a, ha⟩ := h.twist r hr
    rw [show v^3*x + r*(v^3*y) = (r-1)^d * (1+r)^u * (v*a)^3 from by
      rw [show v^3*x + r*(v^3*y) = v^3 * (x + r*y) by ring, ha]; ring]
    by_cases h0 : v*a = 0
    · exact .inl (.inr (by simp [h0]))
    right
    simp only [char, Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [mul_pow, ← pow_mul, he, ZMod.pow_card_sub_one_eq_one h0, mul_one]
  · exact .inl (.inl hr)

private theorem check_ok {q d u root : ℕ} {x y b : ℤ}
    (h : Conditions x y b d u) (hc : check d u q root = true) :
    (q : ℤ) ∣ target d u x y b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨hp, he⟩, hc⟩
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨v, hv, vb⟩ : ∃ v : ZMod q, v ≠ 0 ∧ v*b ∈ ([0,1] : List (ZMod q)) := by
    by_cases hb : (b : ZMod q) = 0
    · exact ⟨1, one_ne_zero, by simp [hb]⟩
    · exact ⟨_, inv_ne_zero hb, by simp [hb]⟩
  have ht := allResidues_ok (hc _ vb) (v^3*y)
  have hx : 25^d * (v*b)^3 - v^3*y = v^3*x := by
    have hsum := congrArg (Int.cast (R := ZMod q)) h.sum
    push_cast at hsum
    rw [mul_pow, mul_left_comm, ← hsum]
    ring
  have pass (l : List (ZMod q)) :
      l.all (test d u (v^3*(x : ZMod q)) (v^3*(y : ZMod q))) = true :=
    List.all_eq_true.mpr fun r _ => test_ok h he v r
  simp only [hx, pass, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true] at ht
  rcases ht with ht | h0
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold target at *
    split_ifs at *
    · exact (one_ne_zero ht).elim
    · simpa [hv] using ht
    · simpa [hv] using ht
  · have hp := h.primitive.intCast (R := ZMod q)
    simp [hv] at h0
    rw [h0.1, h0.2] at hp
    exact (not_isCoprime_zero_zero hp).elim

private def bundle (d u : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q,r)::l =>
    check d u q r && decide (q.Coprime (l.map Prod.fst).prod) && bundle d u l

private theorem bundle_ok {d u : ℕ} {x y b : ℤ}
    (h : Conditions x y b d u) (l : List (ℕ × ℕ)) (hc : bundle d u l = true) :
    ((l.map Prod.fst).prod : ℤ) ∣ target d u x y b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨q,r⟩
    simp only [bundle, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [List.map_cons, List.prod_cons, Nat.cast_mul]
    apply IsCoprime.mul_dvd _ (check_ok h hc.1.1) (ih hc.2)
    exact Int.isCoprime_iff_nat_coprime.mpr hc.1.2

private def wheel : List (ℕ × ℕ) :=
  [(31,2), (61,9), (181,42), (211,55), (241,87), (421,252),
    (571,106), (691,89), (751,80), (1201,105)]

set_option maxHeartbeats 4000000 in
private theorem wheel_pass : bundle 0 0 wheel = true := by decide +kernel

variable {x y b : ℤ}

public theorem split00 (h : Conditions x y b 0 0) :
    2607646983940621856686351 ∣ x*y :=
  bundle_ok h wheel wheel_pass

public theorem split01 (h : Conditions x y b 0 1) : 61 ∣ b :=
  check_ok (q := 61) (root := 9) h (by decide +kernel)

set_option maxHeartbeats 800000 in
public theorem split10 (h : Conditions x y b 1 0) : 8401 ∣ b :=
  bundle_ok h [(31,2), (271,10)] (by decide +kernel)

public theorem split02 (h : Conditions x y b 0 2) : False :=
  have : (31 : ℤ) ∣ 1 := check_ok (q := 31) (root := 2) h (by decide +kernel)
  (by decide : ¬(31 : ℤ) ∣ 1) this

public theorem split12 (h : Conditions x y b 1 2) : False :=
  have : (31 : ℤ) ∣ 1 := check_ok (q := 31) (root := 2) h (by decide +kernel)
  (by decide : ¬(31 : ℤ) ∣ 1) this

end OAI.NumberTheory.Beal.Pair.Fifth
