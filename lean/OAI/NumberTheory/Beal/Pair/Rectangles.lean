module
public import OAI.NumberTheory.Beal.Pair.Verify
public import OAI.NumberTheory.Beal.Pair.WheelProof

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair.Ranges

private theorem split_get {test : ℕ → Bool} {b start n : ℕ}
    (h : Split test b start)
    (hlo : start ≤ n) (hhi : n < start + 2^b) : test n := by
  induction b generalizing start with
  | zero =>
    have : n = start := by simp at hhi; omega
    subst n
    exact h
  | succ b ih =>
    change Split test b start ∧ Split test b (start + 2^b) at h
    by_cases hn : n < start + 2^b
    · exact ih h.1 hlo hn
    · rw [pow_succ] at hhi
      exact ih h.2 (by omega) (by omega)

private theorem scan_get {runRow : ℕ → Bool} {k limit stride b start z : ℕ}
    (h : scan runRow k limit stride b start)
    (hlt : z^k < limit) (n : ℕ) (hn : n < 2^b) (he : start + stride*n = z) :
    runRow z := by
  induction b generalizing start n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp only [mul_zero, add_zero] at he
    subst start
    change (limit.ble (z^k) || runRow z) = true at h
    rw [Bool.or_eq_true, Nat.ble_eq] at h
    exact h.resolve_left (by omega)
  | succ b ih =>
    change (limit.ble (start^k) ||
      (scan runRow k limit stride b start &&
       scan runRow k limit stride b (start + stride * 2^b))) = true at h
    have hstart : start^k < limit :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) hlt
    rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := h.resolve_left (by omega)
    by_cases hn' : n < 2^b
    · exact ih h₁ n hn' he
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn')
      rw [pow_succ] at hn
      rw [mul_add, ← add_assoc] at he
      exact ih h₂ d (by omega) he

private theorem batches_get {runRow : ℕ → ℕ → Bool} {ks : List ℕ} {limit b k z : ℕ}
    (h : Batches runRow ks limit b)
    (hk : k ∈ ks) (hz : 0 < z) (hlt : z^k < limit) : runRow k z := by
  unfold Batches at h
  obtain ⟨hbound,hscan⟩ := Bool.and_eq_true _ _ |>.mp <|
    List.all_eq_true.mp
      (split_get (n := (z-1)%(2^b)) h (Nat.zero_le _)
        (by rw [zero_add]; exact Nat.mod_lt _ (Nat.two_pow_pos b))) k hk
  have hz' : z < 2^15 :=
    lt_of_pow_lt_pow_left' k (lt_of_lt_of_le hlt (Nat.le_of_ble_eq_true hbound))
  apply scan_get hscan hlt ((z-1)/2^b)
  · exact lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
  · have := Nat.mod_add_div (z-1) (2^b)
    omega

private theorem each_get {l : List ℕ} {f : ℕ → Prop} (h : Each l f)
    {x : ℕ} (hx : x ∈ l) : f x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    change f a ∧ Each l f at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

/-- Exclusion in a rectangle. Signed `y`, except nonnegative for j=4. -/
def Rect (i j k yLimit zLimit : ℕ) : Prop :=
  ∀ ⦃y : ℤ⦄ ⦃z : ℕ⦄, 0 < z → k ≠ 0 → (j = 4 → 0 ≤ y) →
    y.natAbs^j < yLimit → z^k < zLimit → ¬ Point i j (z^k) y

variable {i j k : ℕ}

private theorem job_rect {ks : List ℕ} {yLimit zLimit : ℕ}
    (h : Job i j ks yLimit zLimit) (hk : k ∈ ks) :
    Rect i j k yLimit zLimit := by
  intro y z hz hk' hsg hylt hzlt pt
  let r := bisect j yLimit 20 0
  let b := if j == 4 then 0 else r
  have hbound : yLimit ≤ (r+1)^j := Nat.le_of_ble_eq_true h.1
  have hy : y.natAbs < r+1 := lt_of_pow_lt_pow_left' j (lt_of_lt_of_le hylt hbound)
  have hy' : 0 ≤ y+b := by
    by_cases hj : j = 4
    · have := hsg hj
      omega
    · have : b = r := by simp [b, hj]
      omega
  have te : ((y+b).toNat : ℤ) - b = y := by omega
  have tc : (y+b).toNat < b+r+1 := by omega
  have hc := batches_get h.2 hk hz hzlt
  exact direct_ok hc hk' pt te tc

theorem rectFour
    (hi : i ∈ exps 4 73) (hj : j ∈ exps i 73) (hk : k ∈ exps (max j 5) 73) :
    Rect i j k (2^74) (2^74) :=
  job_rect (each_get (each_get verified.1 hi) hj) hk

theorem rectSeven
    (hj : j ∈ exps 7 103) (hk : k ∈ exps j 103) :
    Rect 3 j k (2^102) (2^102) :=
  job_rect (each_get verified.2.1 hj) hk

theorem rectFiveSmall (hk : k ∈ exps 7 103) :
    Rect 3 5 k (2^75) (2^102) :=
  job_rect verified.2.2.1 hk

theorem rectFiveLarge (hk : k ∈ exps 7 103) :
    Rect 3 5 k (2^129) (2^99) := by
  intro y z hz _ _ hylt hzlt pt
  have h : Wheel.check (z^k) := batches_get verified.2.2.2 hk hz hzlt
  have hy : y.natAbs < Wheel.M*3755 :=
    lt_of_pow_lt_pow_left' 5 (lt_of_lt_of_le hylt (by decide))
  exact Wheel.check_ok h pt hy.le

end OAI.NumberTheory.Beal.Pair.Ranges
