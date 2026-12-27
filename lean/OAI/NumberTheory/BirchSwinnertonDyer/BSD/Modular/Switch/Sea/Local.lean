module

public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Square-class calculation over ℚ
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea

local notation "v" => padicValRat

variable (p : ℕ) [hp : Fact p.Prime] {x y : ℚ}

lemma v_self : v p p = 1 := padicValRat.self hp.out.one_lt

lemma v_prime (q : ℕ) [Fact q.Prime] :
    v p q = if p = q then 1 else 0 := by
  split
  · subst q
    exact v_self p
  · rw [padicValRat.of_nat, padicValNat_primes ‹p ≠ q›]; rfl

lemma v_sq (x : ℚ) : v p (x^2) = 2 * v p x := by
  rw [padicValRat.pow]; rfl

lemma v_diff (d : y - x ≠ 0) : min (v p y) (v p x) ≤ v p (y - x) := by
  rw [sub_eq_add_neg] at *
  simpa only [padicValRat.neg] using padicValRat.min_le_padicValRat_add (p := p) d

omit hp in
lemma v_swap : v p (x-y) = v p (y-x) := by rw [← neg_sub, padicValRat.neg]

lemma v_eq (hx : x ≠ 0) (hy : y ≠ 0) (lt : v p x < v p (y-x)) :
    v p y = v p x := by
  by_cases d : y-x = 0
  · rw [sub_eq_zero.mp d]
  rw [← padicValRat.add_eq_of_lt _ hx d lt, add_sub_cancel]
  rwa [add_sub_cancel]

def strip (x : ℚ) := x * (p : ℚ) ^ (-v p x)

lemma norm_le (k : ℤ) : k ≤ v p x → ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ (-k) := by
  intro h
  by_cases h0 : x = 0
  · rw [h0, Rat.cast_zero, norm_zero]
    exact zpow_nonneg (by positivity) _
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h0), Padic.valuation_ratCast]
  exact zpow_right_mono₀ (by exact_mod_cast hp.out.one_le) (neg_le_neg h)

lemma v_strip (x : ℚ) : v p (strip p x) = 0 := by
  by_cases h : x = 0
  · simp [h,strip]
  unfold strip
  rw [padicValRat.mul h (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)), padicValRat.zpow, v_self]
  ring

def liftStrip (x : ℚ) : ℤ_[p] :=
  ⟨(strip p x : ℚ), by simpa using norm_le p 0 (v_strip p x).ge⟩

@[simp] lemma coe_strip (x : ℚ) : ↑(liftStrip p x) = (strip p x : ℚ_[p]) := rfl

def sig (m : ℕ) (x : ℚ) : ZMod (p^m) := PadicInt.toZModPow m (liftStrip p x)

variable (m : ℕ)

lemma sig_mul (x y : ℚ) : sig p m (x*y) = sig p m x * sig p m y := by
  unfold sig
  rw [← map_mul]
  congr 1
  apply PadicInt.ext
  rw [PadicInt.coe_mul, coe_strip, coe_strip, coe_strip, ← Rat.cast_mul]
  unfold strip
  by_cases nx : x = 0
  · simp [nx]
  by_cases ny : y = 0
  · simp [ny]
  rw [padicValRat.mul nx ny, neg_add, zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
  congr 1
  ring

lemma sig_int {n : ℤ} (eq : strip p x = n) : sig p m x = n := by
  unfold sig
  rw [← map_intCast (PadicInt.toZModPow m)]
  congr 1
  apply PadicInt.ext
  simp [eq]

lemma sig_one : sig p m 1 = 1 := by
  simpa using sig_int p m (n := 1) (x := 1) (by simp [strip])

lemma sig_close (hx : x ≠ 0) (hy : y ≠ 0) (hm : 0 < m)
    (le : v p x + m ≤ v p (y-x)) :
    sig p m y = sig p m x := by
  by_cases eq : y-x = 0
  · rw [sub_eq_zero.mp eq]
  unfold sig
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  change ‖((liftStrip p y - liftStrip p x : ℤ_[p]) : ℚ_[p])‖ ≤ _
  rw [PadicInt.coe_sub, coe_strip, coe_strip, ← Rat.cast_sub]
  apply norm_le
  unfold strip
  rw [v_eq p hx hy (by omega), ← sub_mul,
    padicValRat.mul eq (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)),
    padicValRat.zpow, v_self]
  omega

lemma v2_tie (hx : x ≠ 0) (hy : y ≠ 0) (ne : y-x ≠ 0) (h : v 2 y = v 2 x) :
    v 2 x < v 2 (y-x) := by
  have low := v_diff 2 ne
  rw [h, min_self] at low
  refine low.lt_of_ne ?_
  intro e
  have c : sig 2 1 (y-x) = sig 2 1 y - sig 2 1 x := by
    unfold sig
    rw [← map_sub]
    congr 1
    apply PadicInt.ext
    rw [PadicInt.coe_sub, coe_strip, coe_strip, coe_strip, ← Rat.cast_sub]
    unfold strip
    rw [h, ← e, sub_mul]
  have one (z : ℚ) (hz : z ≠ 0) : sig 2 1 z = 1 := by
    have u := (sig_mul 2 1 z z⁻¹).symm
    rw [mul_inv_cancel₀ hz, sig_one] at u
    exact (show ∀ a b : ZMod 2, a*b = 1 → a = 1 from by decide) _ _ u
  rw [one _ ne, one _ hx, one _ hy] at c
  exact (by decide : (1 : ZMod 2) ≠ 1 - 1) c

/-- Square leading digits (a vanishing condition for local characters). -/
def η (x : ℚ) : Prop := IsSquare (sig p m x)

namespace η
variable {p m}

lemma mul (hx : η p m x) (hy : η p m y) : η p m (x*y) := by
  unfold η
  rw [sig_mul]
  exact IsSquare.mul hx hy

lemma of_square (h : IsSquare x) : η p m x := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨_, sig_mul p m z z⟩

lemma cancel (hx : η p m x) (n : x ≠ 0) (h : η p m (x*y)) : η p m y := by
  rw [show y = x * (x*y) * (x⁻¹)^2 by field_simp]
  exact (hx.mul h).mul (of_square (.sq _))

/-- Local two-close-roots rule for split 2-descent. -/
lemma two_close {t : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0)
    (sq : IsSquare (x*y*t)) (d : t-x ≠ 0) (hm : 0 < m)
    (close : v p (t-x) + 2*m ≤ v p (y-x))
    (loc : η p m (t-x)) :
    η p m t := by
  by_cases high : v p (t-x) + m ≤ v p x
  · unfold η
    rw [sig_close p m d ht hm (by rwa [sub_sub_cancel])]
    exact loc
  · refine cancel ?_ (mul_ne_zero hx hy) (of_square sq)
    unfold η
    rw [sig_mul, sig_close p m hx hy hm (by omega)]
    exact ⟨_,rfl⟩

end η

omit hp in
lemma square_global_nat (a : ℕ) (e : ∀ q : ℕ, q.Prime → Even (v q a)) : IsSquare a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [← Nat.prod_factorization_pow_eq_self ha]
  unfold Finsupp.prod
  refine Finset.prod_induction _ _ (fun _ _ => IsSquare.mul) (by simp) ?_
  intro q h
  have hq : q.Prime := Nat.prime_of_mem_primeFactors h
  have t := e q hq
  rw [padicValRat.of_nat] at t
  have s : Even (padicValNat q a) := by
    rw [Nat.even_iff]; rw [Int.even_iff] at t; omega
  obtain ⟨r,eq⟩ := s
  change IsSquare (q ^ _)
  rw [Nat.factorization_def _ hq, eq, pow_add]
  exact ⟨_,rfl⟩

lemma square_global (hx : 0 < x)
    (e : ∀ q : ℕ, [Fact q.Prime] → Even (v q x)) : IsSquare x := by
  let d : ℚ := x.den
  have n : d ^ 2 ≠ 0 := pow_ne_zero _ (by simp [d])
  rw [← mul_div_cancel_right₀ x n]
  refine IsSquare.div ?_ (.sq _)
  let a := x.num.toNat * x.den
  have eq : x * d^2 = ↑a := by
    have h : (x.num.toNat : ℚ) = (x.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx.le)
    simp [a, d, h, sq, ← mul_assoc, Rat.mul_den_eq_num]
  rw [eq]
  suffices IsSquare a from this.map (Nat.castRingHom ℚ)
  apply square_global_nat
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  rw [← eq, padicValRat.mul hx.ne' n, v_sq]
  exact (e q).add (even_two_mul _)

lemma even_v (sq : IsSquare x) : Even (v p x) := by
  obtain ⟨z,rfl⟩ := sq
  rw [← pow_two, v_sq]
  exact even_two_mul _

lemma correct_self (n : x ≠ 0) (h : ¬Even (v p x)) :
    Even (v p (x*p)) := by
  rw [padicValRat.mul n (by exact_mod_cast hp.out.ne_zero), v_self, Int.even_add]
  exact iff_of_false h (by decide)

lemma correct_ne (q : ℕ) [hq : Fact q.Prime] (n : x ≠ 0) (ne : p ≠ q) :
    v p (x*q) = v p x := by
  rw [padicValRat.mul n (by exact_mod_cast hq.out.ne_zero), v_prime, _root_.ite_eq_right ne, add_zero]

variable {p m}

lemma η.square (loc : η p m x) (hx : 0 < x)
    (q : ℕ) [hq : Fact q.Prime] (bad : ¬η p m q)
    (support : ∀ r : ℕ, [Fact r.Prime] → r ≠ q → Even (v r x)) :
    IsSquare x := by
  apply square_global hx
  intro r hr
  by_cases h : r = q
  · subst r
    by_contra odd
    apply bad
    refine loc.cancel hx.ne' (.of_square ?_)
    apply square_global (mul_pos hx (by exact_mod_cast hq.out.pos))
    intro r hr
    by_cases h : r = q
    · exact h ▸ correct_self q hx.ne' odd
    rw [correct_ne r q hx.ne' h]
    exact support r h
  · exact support r h

lemma η.rule (loc : η p m x) (hx : 0 < x)
    (q z : ℕ) [Fact q.Prime] [hz : Fact z.Prime]
    (bad : ¬η p m q) (good : η p m z)
    (support : ∀ r : ℕ, [Fact r.Prime] → r ≠ q → r ≠ z → Even (v r x)) :
    Even (v q x) := by
  by_cases ez : Even (v z x)
  · apply even_v
    refine loc.square hx q bad ?_
    intro r hr neq
    by_cases eq : r = z
    · rwa [eq]
    exact support r neq eq
  · have ne : q ≠ z := by rintro rfl; contradiction
    rw [← correct_ne q z hx.ne' ne]
    apply even_v
    refine (loc.mul good).square (mul_pos hx (by exact_mod_cast hz.out.pos)) q bad ?_
    intro r hr neq
    by_cases eq : r = z
    · rw [eq]
      exact correct_self z hx.ne' ez
    rw [correct_ne r z hx.ne' eq]
    exact support r neq eq

lemma η_prime (q : ℕ) [Fact q.Prime] (ne : p ≠ q) :
    η p m q ↔ IsSquare (q : ZMod (p^m)) := by
  have eq : strip p q = (↑(q : ℤ) : ℚ) := by simp [strip, v_prime p q, ne]
  unfold η
  simp only [sig_int p m eq, Int.cast_natCast]

lemma η_self (p m : ℕ) [hp' : Fact p.Prime] : η p m p := by
  have n : (p : ℚ) ≠ 0 := by exact_mod_cast hp'.out.ne_zero
  have eq : strip p p = (↑(1:ℤ) : ℚ) := by
    unfold strip
    rw [v_self]
    simp [n]
  unfold η
  rw [sig_int p m eq]
  simp

scoped instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma η₂_bad : ¬η 2 2 3 :=
  mt (η_prime 3 (by decide)).mp (by unfold IsSquare; decide)

lemma η₂_good : η 2 2 5 :=
  (η_prime 5 (by decide)).mpr (by unfold IsSquare; decide)

lemma η₃_bad : ¬η 3 1 5 :=
  mt (η_prime 5 (by decide)).mp (by unfold IsSquare; decide)

lemma η₃_good : η 3 1 (-5) := by
  have e : v 3 (-5) = 0 := by rw [padicValRat.neg]; exact v_prime 3 5
  unfold η
  rw [sig_int _ _ (n := -5) (by simp [strip,e])]
  unfold IsSquare
  decide

lemma η₅_bad : ¬η 5 1 2 :=
  mt (η_prime 2 (by decide)).mp (by unfold IsSquare; decide)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea
