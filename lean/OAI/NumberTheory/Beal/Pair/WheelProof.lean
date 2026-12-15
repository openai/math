module
public import OAI.NumberTheory.Beal.Pair.Wheel
public import OAI.NumberTheory.Beal.Pair.SieveProof
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair.Wheel

variable {Z : ℕ} {y : ℤ}

/-! ## Wheel digits from CRT -/

private theorem choiceAux_mem {p z t n : ℕ}
    (hrow : (row 3 5 p (M/p) 0 z).testBit t)
    (hcop : Nat.gcd (Nat.gcd p z) ((M/p)*t) = 1)
    (ht : t < n) : (M/p)*t ∈ choicesAux p z n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ∈ (bif (row 3 5 p (M/p) 0 z).testBit n &&
      Nat.gcd (Nat.gcd p z) ((M/p)*n) == 1 then
        (M/p)*n :: choicesAux p z n
      else choicesAux p z n)
    rcases lt_or_eq_of_le (show t ≤ n by omega) with hlt | rfl
    · cases h : ((row 3 5 p (M/p) 0 z).testBit n &&
          Nat.gcd (Nat.gcd p z) ((M/p)*n) == 1)
      · exact ih hlt
      · exact .tail _ (ih hlt)
    · simp [hrow, hcop]

private theorem digit_cop (pt : Point 3 5 Z y) {p d : ℕ}
    (hd : (d : ZMod p) = y) :
    Nat.gcd (Nat.gcd p (Z%p)) d = 1 := by
  rw [Nat.gcd_comm p, ← Nat.gcd_rec p Z]
  let g := Nat.gcd p Z
  have he : (d : ℤ) ≡ y [ZMOD g] := by
    have he : (d : ℤ) ≡ y [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa using hd
    refine he.of_dvd ?_
    exact_mod_cast Nat.gcd_dvd_left p Z
  have he' : (d : ℤ)%g = y%g := he
  rw [Nat.gcd_comm, ← Int.gcd_natCast_natCast, ← Int.gcd_emod, he',
    Int.gcd_emod, Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
  exact pt.cop.of_dvd_left (Nat.gcd_dvd_right ..)

/-- Make a digit by reducing c*y mod p, where c is a chosen inverse of M/p. -/
private theorem get_digit (pt : Point 3 5 Z y) (p : ℕ) (c : ℤ)
    (hp : 0 < p) (hm : M/p * p = M)
    (hc : ((M/p : ℕ) : ZMod p) * c = 1) :
    ∃ d ∈ choices p Z, d < M ∧
      ∃ a : ℤ, (((M/p : ℕ) : ℤ)*c) * y = d + M*a := by
  let t := ((c*y) % p).toNat
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  have htEq : (t : ℤ) = (c*y) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have ht : t < p := by
    have h : (t : ℤ) < p := by
      rw [htEq]
      exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h
  have htcast : (t : ZMod p) = (c : ZMod p) * y := by
    rw [← Int.cast_natCast, htEq, ZMod.intCast_mod, Int.cast_mul]
  have hd : ((M/p*t : ℕ) : ZMod p) = y := by
    rw [Nat.cast_mul, htcast, ← mul_assoc, hc, one_mul]
  refine ⟨M/p*t, ?_, ?_, c*y/p, ?_⟩
  · change _ ∈ choicesAux p (Z%p) p
    apply choiceAux_mem _ (digit_cop pt hd) ht
    apply row_bit pt hp ht
    rw [Nat.cast_zero, sub_zero, ← Nat.cast_mul, hd]
  · have hpD : 0 < M/p := by
      have : 0 < M/p * p := by rw [hm]; decide
      exact Nat.pos_of_mul_pos_right this
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left ht hpD) hm
  · have he : c*y = t + (p : ℤ) * (c*y/p) := by
      rw [htEq, Int.emod_add_mul_ediv]
    rw [mul_assoc]
    conv => lhs; rhs; rw [he]
    rw [mul_add, ← mul_assoc _ (p : ℤ), ← Nat.cast_mul, ← Nat.cast_mul, hm]

private theorem wheel_decomp (pt : Point 3 5 Z y)
    (hy : y.natAbs ≤ M*3755) :
    ∃ d₁ ∈ choices 13 Z, ∃ d₂ ∈ choices 9 Z,
    ∃ d₃ ∈ choices 7 Z, ∃ d₄ ∈ choices 19 Z,
    ∃ t : ℕ, 720 ≤ t ∧ t < width ∧
      (M : ℤ)*t - bias + d₁ + d₂ + d₃ + d₄ = y := by
  -- Bezout coefficients: M/13 + M/9 + 2*(M/7) − 9*(M/19) = 1.
  obtain ⟨d₁,hd₁,b₁,a₁,e₁⟩ := get_digit pt 13 1 (by decide) (by decide) (by decide)
  obtain ⟨d₂,hd₂,b₂,a₂,e₂⟩ := get_digit pt 9 1 (by decide) (by decide) (by decide)
  obtain ⟨d₃,hd₃,b₃,a₃,e₃⟩ := get_digit pt 7 2 (by decide) (by decide) (by decide)
  obtain ⟨d₄,hd₄,b₄,a₄,e₄⟩ := get_digit pt 19 (-9) (by decide) (by decide) (by decide)
  refine ⟨d₁,hd₁,d₂,hd₂,d₃,hd₃,d₄,hd₄,
    (4479 + a₁ + a₂ + a₃ + a₄).toNat, ?_⟩
  clear hd₁ hd₂ hd₃ hd₄ pt
  dsimp [M, width, bias] at *
  omega

/-! ## The block invariant -/

private theorem sieve_facts : ∀ q ∈ sieves,
    0 < q ∧ q ≤ 181 ∧ (M * negInv q + 1) % q = 0 := by
  decide +kernel

private theorem shift_le {q d : ℕ} (hq : q ∈ sieves) : shift q d ≤ 180 := by
  obtain ⟨hp,hs,_⟩ := sieve_facts q hq
  have : shift q d < q := Nat.mod_lt _ hp
  omega

private theorem shift_spec {q : ℕ} (d : ℕ) (hq : q ∈ sieves) :
    (M : ZMod q) * shift q d = -d := by
  have h : (M : ZMod q) * negInv q + 1 = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add_one,
      ← ZMod.natCast_mod, (sieve_facts q hq).2.2]
    simp
  change (M : ZMod q) * (((negInv q * d) % q : ℕ) : ZMod q) = _
  rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, eq_neg_of_add_eq_zero_left h,
    neg_one_mul]

/-- Block represents base value `v`, for the purpose of sieving a
hypothetical solution with coordinate y. Not just the bit for v: also
the preceding bits in the same progression (the padding margin `pad`)
must be set whenever the solution requires it mod q. -/
private def Holds (b : Block) (y v : ℤ) (pad : ℕ) : Prop :=
  ∃ t, t < b.span ∧ b.read t = v ∧ pad ≤ t ∧
    ∀ q ∈ sieves, ∀ s ≤ pad,
      (y : ZMod q) = v - (M : ZMod q)*s →
      (b.mask q).testBit (t-s)

private theorem first_holds (pt : Point 3 5 Z y) {t : ℕ}
    (hw : t < width) (ht : 720 ≤ t) :
    Holds (first Z) y ((M : ℤ)*t - bias) 720 := by
  refine ⟨t, hw, rfl, ht, fun q hq s hs he => ?_⟩
  change (basic 3 5 q M bias width Z).testBit (t-s) = true
  apply basic_bit pt (sieve_facts q hq).1 (by omega)
  rw [he, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Padding lets us take the shifted copy of a block. -/
private theorem shifted_bit {b : Block} {v : ℤ} {pad : ℕ}
    (hb : Holds b y v (pad+180)) (d : ℕ) :
    ∃ t, t < b.span ∧ b.read t = v ∧ pad ≤ t ∧
      ∀ q ∈ sieves, ∀ s ≤ pad,
        (y : ZMod q) = (v : ZMod q) + d - (M : ZMod q)*s →
        (b.mask q <<< shift q d).testBit (t-s) := by
  obtain ⟨t, ht, ht', htpad, hb⟩ := hb
  refine ⟨t, ht, ht', by omega, ?_⟩
  intro q hq s hs he
  have hshift : shift q d ≤ 180 := shift_le hq
  rw [show t-s = shift q d + (t-(s+shift q d)) by omega]
  apply shift_test
  apply hb q hq _ (by omega)
  rw [he, Nat.cast_add, mul_add, shift_spec d hq]
  ring

private theorem combine_start {d : ℕ} {ds : List ℕ} (hd : d ∈ ds) :
    ∃ j, j < ds.length ∧ ds.reverse[j]? = some d ∧
      ∀ span q bits t : ℕ, (bits <<< shift q d).testBit t →
        (combine span q bits ds).testBit (span*j + t) := by
  induction ds with
  | nil => cases hd
  | cons d' ds ih =>
    rw [List.reverse_cons]
    have hcomb (span q bits : ℕ) :
        combine span q bits (d' :: ds) =
          ((bits <<< shift q d') <<< (span*ds.length)) ||| combine span q bits ds := by
      rw [← Nat.shiftLeft_add, add_comm (shift q d')]
      rfl
    rcases List.mem_cons.mp hd with h | h
    · subst d'
      refine ⟨ds.reverse.length, by simp, List.getElem?_concat_length, ?_⟩
      intro span q bits t hb
      rw [hcomb, Nat.testBit_or, Bool.or_eq_true, List.length_reverse]
      exact .inl (shift_test hb)
    · obtain ⟨j,hj,hget,hbit⟩ := ih h
      refine ⟨j, by simp; omega, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simpa using hj)]
        exact hget
      intro span q bits t hb
      rw [hcomb, Nat.testBit_or, Bool.or_eq_true]
      exact .inr (hbit _ _ _ _ hb)

private theorem extend_holds {b : Block} {v : ℤ} {pad d : ℕ} {ds : List ℕ}
    (hb : Holds b y v (pad+180)) (hd : d ∈ ds) :
    Holds (b.extend ds) y (v+d) pad := by
  obtain ⟨t,ht,hr,hpad,hbit⟩ := shifted_bit hb d
  obtain ⟨j,hj,hget,hcomb⟩ := combine_start hd
  refine ⟨b.span*j + t, ?_, ?_, by omega, ?_⟩
  · calc
      b.span*j + t < b.span*(j+1) := by rw [Nat.mul_succ]; omega
      _ ≤ (b.extend ds).span := Nat.mul_le_mul_left b.span hj
  · have hmod : (b.span*j + t) % b.span = t := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have hdiv : (b.span*j + t) / b.span = j := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
    simp only [Block.extend, hmod, hdiv, hr, hget]
    rfl
  intro q hq s hs he
  rw [show b.span*j + t - s = b.span*j + (t-s) by omega]
  apply hcomb
  apply hbit q hq s hs
  simpa using he

/-! ## End of verification -/

private theorem last_ok (pt : Point 3 5 Z y)
    {b : Block} {v : ℤ} {d : ℕ}
    (h : last Z b d) (hb : Holds b y v 180) (he : v + d = y) : False := by
  obtain ⟨t,ht,hr,_,hbit⟩ := shifted_bit (pad := 0) hb d
  unfold last at h
  apply finish_ok (t := t) h pt (by simpa [hr] using he)
  apply sift_bit _ (testBit_low ht)
  intro q hq
  apply hbit q hq 0 (by decide)
  rw [← he]
  simp

theorem check_ok (h : check Z) (pt : Point 3 5 Z y)
    (hy : y.natAbs ≤ M*3755) : False := by
  obtain ⟨d₁,h₁,d₂,h₂,d₃,h₃,d₄,h₄,t,ht,hw,he⟩ := wheel_decomp pt hy
  unfold check at h
  have hl : last Z (packed Z) d₄ := List.all_eq_true.mp h d₄ h₄
  apply last_ok pt hl _ he
  apply extend_holds _ h₃
  apply extend_holds _ h₂
  apply extend_holds _ h₁
  exact first_holds pt hw ht

end OAI.NumberTheory.Beal.Pair.Wheel
