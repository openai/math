module
public import OAI.NumberTheory.Beal.Pair.Sieve
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair

/-- Normalized hypothetical solution in one row. -/
structure Point (i j Z : ℕ) (y : ℤ) : Prop where
  ne : y ≠ 0
  cop : Z.Coprime y.natAbs
  pow : ∃ x : ℕ, 0 < x ∧ ((Z : ℤ) - y^j).natAbs = x^i

/-! ## Bit operations -/

theorem unionBit {n k a : ℕ} {f : ℕ → ℕ} (ha : a < n)
    (h : (f a).testBit k) : (unionBits n f).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((f n) ||| unionBits n f).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (show a ≤ n by omega) with hlt | heq
    · exact .inr (ih hlt)
    · exact .inl (heq ▸ h)

theorem low_eq (n : ℕ) : low n = 2^n - 1 := by
  unfold low
  change (1 <<< n) - 1 = _
  rw [Nat.one_shiftLeft]

theorem testBit_low {n k : ℕ} (hk : k < n) : (low n).testBit k := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

theorem shift_test {m k s : ℕ} (h : m.testBit k) :
    (m <<< s).testBit (s+k) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by simpa using h⟩

private theorem copies_succ {q n w : ℕ} (hq : 0 < q) :
    copies q (n+1) w = 2^q * copies q n w + w := by
  have hp : 2 ≤ 2^q := Nat.one_lt_two_pow (by omega)
  have hf (b : ℕ) : copies q b w =
      (∑ i ∈ Finset.range b, (2^q)^i) * w := by
    rw [Nat.geomSum_eq hp, copies, low_eq, low_eq, pow_mul]
    rfl
  rw [hf, hf, geom_sum_succ, add_mul, mul_assoc, one_mul]

theorem copies_bit {q n w k : ℕ} (hq : 0 < q) (hw : w < 2^q)
    (hk : k < q*n) : (copies q n w).testBit k = w.testBit (k % q) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    rw [copies_succ hq, Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      have he : (k-q)%q = k%q := by
        rw [← Nat.add_mod_right (k-q) q, Nat.sub_add_cancel (by omega)]
      rw [ih (by omega), he]

/-! ## Power-residue masks -/

private theorem duplicate_column {q d v : ℕ} (hv : v < q+q)
    (h : d.testBit (v%q * q)) :
    (d ||| (d <<< (q*q))).testBit (v*q) := by
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hv' : v < q
  · rw [Nat.mod_eq_of_lt hv'] at h
    exact .inl h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hv')
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show u < q by omega)] at h
    right
    rw [add_mul]
    exact shift_test h

variable {i j Z : ℕ} {y : ℤ}

/-- Just the power condition; useful also for sieving non-primitive solutions. -/
def HasPower (i j Z : ℕ) (y : ℤ) : Prop :=
  ∃ x : ℕ, ((Z : ℤ) - y^j).natAbs = x^i

theorem Point.power (pt : Point i j Z y) : HasPower i j Z y := by
  obtain ⟨x, _, hx⟩ := pt.pow
  exact ⟨x, hx⟩

private theorem dots_bit (pt : HasPower i j Z y) {q v : ℕ} (hq : 0 < q)
    (hv : v < q+q) (hvEq : (v : ZMod q) = Z - (y : ZMod q)^j) :
    (dots i q).testBit (v*q) := by
  obtain ⟨x, hx⟩ := pt
  let a := x%q
  let r := a^i % q
  let s := (q-r)%q
  have hr : (r : ZMod q) = x^i := by simp [r, a]
  have hs : (s : ZMod q) = -(x^i) := by
    rw [show s = (q-r)%q from rfl, ZMod.natCast_mod,
      Nat.cast_sub (show r ≤ q from (Nat.mod_lt _ hq).le), ZMod.natCast_self, hr, zero_sub]
  unfold dots
  apply duplicate_column hv
  apply unionBit (show a < q from Nat.mod_lt _ hq)
  change ((1 <<< (r*q)) ||| (1 <<< (s*q))).testBit _ = true
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.one_shiftLeft]
  have single {t : ℕ} (ht : t < q) (he : (v : ZMod q) = t) :
      (2^(t*q) : ℕ).testBit (v%q * q) := by
    rw [← ZMod.val_natCast, he, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
    exact Nat.testBit_two_pow_self
  rcases Int.natAbs_eq_iff.mp hx with hx | hx
  · left
    apply single (Nat.mod_lt _ hq)
    rw [hvEq, hr]
    simpa using congrArg (fun u : ℤ => (u : ZMod q)) hx
  · right
    apply single (Nat.mod_lt _ hq)
    rw [hvEq, hs]
    simpa using congrArg (fun u : ℤ => (u : ZMod q)) hx

theorem row_bit' (pt : HasPower i j Z y) {q t step bias : ℕ}
    (hq : 0 < q) (ht : t < q)
    (hy : (y : ZMod q) = step * t - bias) :
    (row i j q step bias (Z%q)).testBit t := by
  let u := step*t + (q - bias%q)
  let r := u^j % q
  have hr : r < q := Nat.mod_lt _ hq
  have hu : (u : ZMod q) = y := by
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ hq).le,
      ZMod.natCast_mod, ZMod.natCast_self, hy, zero_sub, sub_eq_add_neg]
  let z := Z%q
  have hz : z < q := Nat.mod_lt _ hq
  change (((table i j q step bias) >>> (z*q)) &&& low q).testBit t = true
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
  refine ⟨?_, testBit_low ht⟩
  unfold table
  apply unionBit ht
  change ((dots i q) >>> ((q-r)*q - t)).testBit (z*q + t) = true
  have hle : t ≤ (q-r)*q := by
    calc t ≤ q := ht.le
         _ = 1*q := (one_mul _).symm
         _ ≤ _ := Nat.mul_le_mul_right q (by omega)
  rw [Nat.testBit_shiftRight,
    show (q-r)*q - t + (z*q+t) = (z+(q-r))*q by rw [add_mul]; omega]
  apply dots_bit pt hq (by omega)
  rw [Nat.cast_add, Nat.cast_sub hr.le]
  simp [z, r, hu, sub_eq_add_neg]

theorem row_bit (pt : Point i j Z y) {q t step bias : ℕ}
    (hq : 0 < q) (ht : t < q)
    (hy : (y : ZMod q) = step * t - bias) :
    (row i j q step bias (Z%q)).testBit t :=
  row_bit' pt.power hq ht hy

private theorem row_bound (i j q step bias z : ℕ) :
    row i j q step bias z < 2^q := by
  have h : row i j q step bias z ≤ low q := Nat.and_le_right
  rw [low_eq] at h
  exact lt_of_le_of_lt h (by have := Nat.two_pow_pos q; omega)

theorem basic_bit' (pt : HasPower i j Z y) {q step bias count t : ℕ}
    (hq : 0 < q) (ht : t < count)
    (hy : (y : ZMod q) = step * t - bias) :
    (basic i j q step bias count Z).testBit t := by
  have h : t < q * (count/q + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div count q
    have := Nat.mod_lt count hq
    omega
  rw [basic, copies_bit hq (row_bound ..) h]
  apply row_bit' pt hq (Nat.mod_lt _ hq)
  rw [hy, ZMod.natCast_mod]

theorem basic_bit (pt : Point i j Z y) {q step bias count t : ℕ}
    (hq : 0 < q) (ht : t < count)
    (hy : (y : ZMod q) = step * t - bias) :
    (basic i j q step bias count Z).testBit t :=
  basic_bit' pt.power hq ht hy

/-! ## Sieve and exact tests -/

private theorem not_empty {m k : ℕ} (h : m.testBit k) : m.beq 0 = false := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hm

/-- A bit present through all masks survives sifting. -/
theorem sift_bit {α : Type} {f : α → ℕ} {l : List α} {m k : ℕ}
    (hf : ∀ q ∈ l, (f q).testBit k) (hm : m.testBit k) :
    (sift f l m).testBit k := by
  induction l generalizing m with
  | nil => exact hm
  | cons q l ih =>
    have he : sift f (q :: l) m = sift f l (m &&& f q) := by
      change Bool.rec (motive := fun _ => ℕ)
        (sift f l (m &&& f q)) 0 (m.beq 0) = _
      rw [not_empty hm]
    rw [he]
    apply ih
    · exact fun q' h => hf q' (.tail _ h)
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, hf q (.head ..)⟩

theorem allBits_ok {p : ℕ → Bool} {fuel start m k : ℕ}
    (h : allBits p fuel start m) (hm : m.testBit k) : p (start+k) := by
  induction fuel generalizing start m k with
  | zero =>
    change (m.beq 0 || ((m.beq 1) && p start)) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    have he : m = 1 := Nat.eq_of_beq_eq_true h.1
    rw [he, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    simpa [hm] using h.2
  | succ fuel ih =>
    let w := 1 <<< fuel
    change (m.beq 0 || (allBits p fuel start (m &&& low w) &&
      allBits p fuel (start+w) (m >>> w))) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    by_cases hk : k < w
    · apply ih h.1
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, testBit_low hk⟩
    · have he : w+(k-w) = k := by omega
      have hm' : (m >>> w).testBit (k-w) := by rw [Nat.testBit_shiftRight, he, hm]
      simpa only [add_assoc, he] using ih h.2 hm'

private theorem reject_ok (h : reject i j Z y) (pt : Point i j Z y) : False := by
  obtain ⟨x,hx,hpow⟩ := pt.pow
  -- Don't unfold or normalize the root guess.
  unfold reject at h
  dsimp only at h
  generalize bisect i _ 48 0 = a at h
  simp [pt.ne, hpow, hx.ne', pt.cop.gcd_eq_one] at h
  rcases le_or_gt x a with hxa | hxa
  · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa _) h.1
  · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa _) h.2

/-- If some applicable index for a point has survived, `finish`
cannot succeed. -/
theorem finish_ok {read : ℕ → ℤ} {m t : ℕ}
    (h : finish i j Z read m)
    (pt : Point i j Z y) (he : read t = y) (hm : m.testBit t) : False := by
  apply reject_ok _ pt
  subst y
  unfold finish at h
  simpa using allBits_ok h hm

/-! ## Direct sieve -/

private theorem initial_bit {k z t bias count : ℕ} (hk : k ≠ 0)
    (pt : Point i j (z^k) y) (he : (t : ℤ) - bias = y) (ht : t < count) :
    (initial bias count z).testBit t := by
  have h1 : bias ≠ t := by
    intro h
    exact pt.ne (by omega)
  have h2 : bias+z ≠ t := by
    intro h
    have hz : y = z := by omega
    have hc : (z^k).Coprime z := by simpa only [hz, Int.natAbs_natCast] using pt.cop
    have hone : z = 1 := by
      have hd : z ∣ z^k := dvd_pow_self z hk
      simpa [hc.gcd_eq_one] using Nat.dvd_gcd hd (dvd_refl z)
    obtain ⟨x,hx,hpow⟩ := pt.pow
    have hne : x^i ≠ 0 := (Nat.pow_pos hx).ne'
    exact hne (by rw [← hpow, hz, hone]; simp)
  simp only [initial, Nat.testBit_and, testBit_low ht, Nat.testBit_xor,
    Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, h1, h2]
  rfl

theorem direct_ok {k z t bias count : ℕ} {mods : List ℕ}
    (h : direct i j k mods bias count z) (hk : k ≠ 0)
    (pt : Point i j (z^k) y) (he : (t : ℤ) - bias = y) (ht : t < count) : False := by
  unfold direct at h
  apply finish_ok (t := t) h pt he
  apply sift_bit _ (initial_bit hk pt he ht)
  intro q _
  apply basic_bit pt (by omega) ht
  rw [← he]
  simp

end OAI.NumberTheory.Beal.Pair
