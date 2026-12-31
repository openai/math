module

public import OAI.ArithmeticGeometry.Langlands.RectangleRegularity
public import Mathlib.RingTheory.WittVector.Complete

/-!
# Mixed completeness

Ainf is complete for the rectangle filtration, equivalently adic along the ideal
of the unit box. Lift via a digit-at-a-time scheme compatible with all depths.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]
local notation "A" => AinfC p

open Filter

theorem mem_boxRect_one_iff {r : ℚ} (hr : 0 ≤ r) (x : A) :
    x ∈ boxRect p 1 r ↔ ‖WittVector.constantCoeff x‖ ≤ pRad p r := by
  rw [boxRect_one, mem_boxPair_p, boxVal_le, norm_boxBracket_coeff p hr]
  rfl

private theorem eventually_small {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ n : ℕ, k ≤ n ∧ pRad p n < r := by
  obtain ⟨d, rfl⟩ := exists_pRad_eq p hr
  obtain ⟨n, hn⟩ := exists_nat_gt (max d k)
  exact ⟨n, by exact_mod_cast ((le_max_right ..).trans hn.le),
    pRad_lt_pRad.mpr ((le_max_left ..).trans_lt hn)⟩

private theorem one_limit {x : ℕ → A} (k : ℕ)
    (hx : ∀ n m : ℕ, k ≤ n → n ≤ m → x n - x m ∈ boxRect p 1 n) :
    ∃ a, ∀ n : ℕ, k ≤ n → x n - a ∈ boxRect p 1 n := by
  let y := fun n ↦ WittVector.constantCoeff (x n)
  have hy (n m : ℕ) (hn : k ≤ n) (hm : n ≤ m) :
      dist (y n) (y m) ≤ pRad p n := by
    specialize hx n m hn hm
    rwa [mem_boxRect_one_iff p (Nat.cast_nonneg n), map_sub, ← dist_eq_norm,
      Rat.cast_natCast] at hx
  have hc : CauchySeq y := by
    rw [Metric.cauchySeq_iff']
    intro ε h
    obtain ⟨n, hn, hε⟩ := eventually_small p h k
    exact ⟨n, fun m hm ↦ (dist_comm ..).trans_lt ((hy n m hn hm).trans_lt hε)⟩
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨WittVector.teichmuller p b, fun n hn ↦ ?_⟩
  rw [mem_boxRect_one_iff p (Nat.cast_nonneg n), map_sub, ← dist_eq_norm,
    Rat.cast_natCast, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]
  exact le_of_tendsto (tendsto_const_nhds.dist hb)
    ((eventually_ge_atTop n).mono (by exact fun m hm ↦ hy n m hn hm))

private theorem step {x : ℕ → A}
    (hx : ∀ n m : ℕ, n ≤ m → x n - x m ∈ boxRect p n n) (k : ℕ)
    (a : A) (ha : ∀ n : ℕ, k ≤ n → x n - a ∈ boxRect p k n) :
    ∃ b, (p : A)^k ∣ a-b ∧ ∀ n : ℕ, k+1 ≤ n → x n - b ∈ boxRect p (k+1) n := by
  have hh (n : ℕ) : ∃ y, k+1 ≤ n →
      x n - a - (p : A)^k * y ∈ boxRect p (k+1) n := by
    by_cases hn : k+1 ≤ n
    · obtain ⟨y, z, h⟩ := mem_boxPair.mp (ha n (by omega))
      refine ⟨y, fun _ ↦ ?_⟩
      rw [← h, mul_comm y, add_sub_cancel_left]
      exact Ideal.mul_mem_left _ _ (boxRect_bracket _ _ _)
    · exact ⟨0, fun h ↦ (hn h).elim⟩
  choose y hy using hh
  have hy' (n m : ℕ) (hn : k+1 ≤ n) (hm : n ≤ m) :
      y n - y m ∈ boxRect p 1 n := by
    rw [← boxRect_mul_pow_mem p k,
      show (p : A)^k * (y n - y m) = x n - x m -
        (x n - a - (p : A)^k * y n) + (x m - a - (p : A)^k * y m) by ring]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (boxRect_anti p hn le_rfl (hx n m hm)) (hy n hn))
      (boxRect_anti p le_rfl (by exact_mod_cast hm) (hy m (hn.trans hm)))
  obtain ⟨c, hc⟩ := one_limit p _ hy'
  refine ⟨a + (p : A)^k * c, ⟨-c,by ring⟩, fun n hn ↦ ?_⟩
  convert Ideal.add_mem _ (hy n hn) ((boxRect_mul_pow_mem p k ..).mpr (hc n hn)) using 1
  ring_nf

private theorem smod_p (a b : A) (n : ℕ) :
    a ≡ b [SMOD Ideal.span {(p : A)} ^ n • (⊤ : Ideal A)] ↔ (p : A)^n ∣ a-b := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem box_p_lift (P : ℕ → A → Prop) (h : P 0 0)
    (lift : ∀ n a, P n a → ∃ b, (p : A)^n ∣ a - b ∧ P (n+1) b) :
    ∃ c, ∀ n, ∃ a, P n a ∧ (p : A)^n ∣ a - c := by
  choose f hf hf' using lift
  let g (n : ℕ) : {a // P n a} :=
    Nat.rec (motive := fun k ↦ {a // P k a}) ⟨0,h⟩
      (fun k y ↦ ⟨f k y.val y.property, hf' k _ _⟩) n
  let x (n : ℕ) := (g n).val
  have hx {n m : ℕ} (hm : n ≤ m) : x n ≡ x m [SMOD Ideal.span {(p : A)} ^ n • (⊤ : Ideal A)] := by
    rw [smod_p]
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [← sub_add_sub_cancel (x n) (x m)]
      exact dvd_add ih ((pow_dvd_pow _ hm).trans (hf m _ (g m).property))
  obtain ⟨c,hc⟩ := IsPrecomplete.prec inferInstance hx
  exact ⟨c, fun n ↦ ⟨x n, (g n).property, (smod_p ..).mp (hc n)⟩⟩

theorem box_p_sep (x : A) (h : ∀ n : ℕ, (p : A)^n ∣ x) : x = 0 := by
  refine IsHausdorff.haus (I := Ideal.span {(p : A)}) inferInstance x (fun n ↦ ?_)
  rw [smod_p, sub_zero]
  exact h n

theorem boxRect_limit (x : ℕ → A)
    (hx : ∀ n m : ℕ, n ≤ m → x n - x m ∈ boxRect p n n) :
    ∃ c, ∀ n : ℕ, x n - c ∈ boxRect p n n := by
  let P (k : ℕ) (a : A) := ∀ n : ℕ, k ≤ n → x n - a ∈ boxRect p k n
  have h : P 0 0 := by
    intro n _
    rw [boxRect, pow_zero, boxPair_one_left]
    trivial
  obtain ⟨c,hc⟩ := box_p_lift p P h (step p hx)
  refine ⟨c, fun n ↦ ?_⟩
  obtain ⟨a,ha,ha'⟩ := hc n
  rw [← sub_add_sub_cancel _ a]
  exact Ideal.add_mem _ (ha n le_rfl) (Ideal.mem_of_dvd _ ha' (boxRect_pow _ _ _))

theorem boxRect_down (k : ℕ) (x : A)
    (h : ∀ r : ℕ, x ∈ boxRect p k r) : (p : A)^k ∣ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨y,rfl⟩ := ih (fun r ↦ boxRect_anti p (Nat.le_succ k) le_rfl (h r))
    rw [pow_succ]
    apply mul_dvd_mul_left
    rw [boxP_dvd]
    by_contra hy
    obtain ⟨r,-,hr⟩ := eventually_small p (norm_pos_iff.mpr hy) 0
    specialize h r
    rw [boxRect_mul_pow_mem, mem_boxRect_one_iff p (Nat.cast_nonneg r), Rat.cast_natCast] at h
    exact hr.not_ge h

theorem boxRect_sep (x : A) (h : ∀ n : ℕ, x ∈ boxRect p n n) : x = 0 :=
  box_p_sep p x (fun k ↦ boxRect_down p k x (fun r ↦
    boxRect_anti p (le_max_left k r) (by exact_mod_cast le_max_right k r) (h _)))

theorem boxRect_nat (n m : ℕ) :
    boxRect p n m = Ideal.span {(p : A)} ^ n ⊔ Ideal.span {boxBracket p 1} ^ m := by
  have h := boxBracket_nat_mul p m (r := 1) zero_le_one
  rw [mul_one] at h
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, boxRect, h, boxPair, Ideal.span_insert]

private theorem one_nat :
    boxRect p 1 1 = Ideal.span {(p : A)} ⊔ Ideal.span {boxBracket p 1} := by
  simpa using boxRect_nat p 1 1

theorem pow_le_boxRect (n m : ℕ) : boxRect p 1 1 ^ (n + m) ≤ boxRect p n m := by
  rw [boxRect_nat p n m, one_nat]
  exact Ideal.sup_pow_add_le_pow_sup_pow

theorem boxRect_le_pow (n : ℕ) : boxRect p n n ≤ boxRect p 1 1 ^ n := by
  rw [boxRect_nat p n n, one_nat]
  exact sup_le (Ideal.pow_right_mono le_sup_left _) (Ideal.pow_right_mono le_sup_right _)

private theorem smod (I : Ideal A) (a b : A) :
    a ≡ b [SMOD I • (⊤ : Submodule A A)] ↔ a-b ∈ I := by
  change a ≡ b [SMOD I • (⊤ : Ideal A)] ↔ _
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]

instance : IsAdicComplete (boxRect p 1 1) (AinfC p) where
  haus' x hx := by
    simp only [smod, sub_zero] at hx
    exact boxRect_sep p x (fun n ↦ pow_le_boxRect p n n (hx _))
  prec' f hf := by
    simp only [smod] at hf ⊢
    obtain ⟨c,hc⟩ := boxRect_limit p (fun n ↦ f (n+n))
      (fun n _ h ↦ pow_le_boxRect p n n (hf (Nat.add_le_add h h)))
    refine ⟨c, fun n ↦ ?_⟩
    rw [← sub_add_sub_cancel _ (f (n+n))]
    exact Ideal.add_mem _ (hf (by omega)) (boxRect_le_pow p n (hc n))

end OAI.ArithmeticGeometry.Langlands
