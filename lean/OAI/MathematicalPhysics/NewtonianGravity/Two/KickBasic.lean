module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickDefs

/-!
# Dyadic coefficients and words
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

variable {x y t : ℝ} {k l : ℕ}

/-- Dyadic at precision `k`. -/
def DyadAt (k : ℕ) (x : ℝ) : Prop := ∃ n : ℤ, x * 2 ^ k = n

theorem isDyad_iff : IsDyad x ↔ ∃ k, DyadAt k x := Iff.rfl

namespace DyadAt

theorem isDyad (h : DyadAt k x) : IsDyad x := ⟨k, h⟩

theorem mono (h : DyadAt k x) (hle : k ≤ l) : DyadAt l x := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨n * 2 ^ m, by rw [pow_add, ← mul_assoc, hn, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]⟩

theorem intCast (n : ℤ) : DyadAt k (n : ℝ) :=
  mono (show DyadAt 0 (n : ℝ) from ⟨n, by rw [pow_zero, mul_one]⟩) (Nat.zero_le _)

theorem natCast (n : ℕ) : DyadAt k (n : ℝ) := by
  simpa only [Int.cast_natCast] using intCast (k := k) (n : ℤ)

theorem zero : DyadAt k 0 := by
  simpa only [Nat.cast_zero] using natCast (k := k) 0

theorem one : DyadAt k 1 := by
  simpa only [Nat.cast_one] using natCast (k := k) 1

theorem ofNat (n : ℕ) [n.AtLeastTwo] : DyadAt k ofNat(n) := natCast _

theorem neg (hx : DyadAt k x) : DyadAt k (-x) := by
  obtain ⟨m, hm⟩ := hx
  exact ⟨-m, by rw [neg_mul, hm, Int.cast_neg]⟩

theorem add (hx : DyadAt k x) (hy : DyadAt k y) : DyadAt k (x + y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  exact ⟨m + n, by rw [add_mul, hm, hn, Int.cast_add]⟩

theorem sub (hx : DyadAt k x) (hy : DyadAt k y) : DyadAt k (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem mul (hx : DyadAt k x) (hy : DyadAt l y) : DyadAt (k + l) (x * y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  exact ⟨m * n, by rw [pow_add, mul_mul_mul_comm, hm, hn, Int.cast_mul]⟩

theorem pow (hx : DyadAt k x) (n : ℕ) : DyadAt (n * k) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

theorem inv_two_pow (l : ℕ) : DyadAt l ((2 ^ l : ℝ)⁻¹) :=
  ⟨1, by rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), Int.cast_one]⟩

theorem div_two_pow (hx : DyadAt k x) (l : ℕ) : DyadAt (k + l) (x / 2 ^ l) := by
  rw [div_eq_mul_inv]
  exact hx.mul (inv_two_pow _)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, DyadAt k (f i)) :
    DyadAt k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem approx (x : ℝ) (k : ℕ) : ∃ y, DyadAt k y ∧ dist x y < (2 ^ k)⁻¹ := by
  have h : (0 : ℝ) < 2 ^ k := pow_pos zero_lt_two k
  let n := ⌊x * 2 ^ k⌋
  refine ⟨n / 2 ^ k, ⟨n, div_mul_cancel₀ _ h.ne'⟩, ?_⟩
  rw [Real.dist_eq, sub_div' h.ne', abs_div, abs_of_pos h,
    ← one_div, div_lt_div_iff_of_pos_right h, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact Int.fract_lt_one _

theorem lastBit (h : DyadAt (k + 1) x) :
    DyadAt k x ∨ DyadAt k (x - ((2 : ℝ) ^ (k + 1))⁻¹) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := Int.even_or_odd' n
  rcases hm with rfl | rfl
  · refine Or.inl ⟨m, mul_right_cancel₀ two_ne_zero ?_⟩
    rw [mul_assoc, ← pow_succ, hn, Int.cast_mul, Int.cast_ofNat, mul_comm]
  · refine Or.inr ⟨m, mul_right_cancel₀ two_ne_zero ?_⟩
    rw [mul_assoc, ← pow_succ, sub_mul, hn, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero),
      Int.cast_add, Int.cast_one, add_sub_cancel_right, Int.cast_mul, Int.cast_ofNat, mul_comm]

end DyadAt

namespace IsDyad

@[simp] theorem zero : IsDyad 0 := ⟨0, DyadAt.zero⟩

@[simp] theorem one : IsDyad 1 := ⟨0, DyadAt.one⟩

@[simp] theorem natCast (n : ℕ) : IsDyad n := ⟨0, DyadAt.natCast _⟩

@[simp] theorem ofNat (n : ℕ) [n.AtLeastTwo] : IsDyad ofNat(n) := natCast _

@[simp] theorem intCast (n : ℤ) : IsDyad n := ⟨0, DyadAt.intCast _⟩

theorem neg (hx : IsDyad x) : IsDyad (-x) := by
  obtain ⟨k, hk⟩ := isDyad_iff.mp hx
  exact hk.neg.isDyad

@[simp] theorem neg_iff : IsDyad (-x) ↔ IsDyad x :=
  ⟨fun h => neg_neg x ▸ h.neg, neg⟩

theorem add (hx : IsDyad x) (hy : IsDyad y) : IsDyad (x + y) := by
  obtain ⟨k, hk⟩ := isDyad_iff.mp hx
  obtain ⟨l, hl⟩ := isDyad_iff.mp hy
  exact ((hk.mono (le_max_left k l)).add (hl.mono (le_max_right k l))).isDyad

theorem sub (hx : IsDyad x) (hy : IsDyad y) : IsDyad (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem mul (hx : IsDyad x) (hy : IsDyad y) : IsDyad (x * y) := by
  obtain ⟨k, hk⟩ := isDyad_iff.mp hx
  obtain ⟨l, hl⟩ := isDyad_iff.mp hy
  exact (hk.mul hl).isDyad

theorem pow (hx : IsDyad x) (k : ℕ) : IsDyad (x ^ k) := by
  obtain ⟨l, hl⟩ := isDyad_iff.mp hx
  exact (hl.pow k).isDyad

theorem inv_two_pow (k : ℕ) : IsDyad ((2 ^ k : ℝ)⁻¹) :=
  (DyadAt.inv_two_pow _).isDyad

theorem inv_two : IsDyad (2 : ℝ)⁻¹ := by
  simpa only [pow_one] using inv_two_pow 1

theorem div_two (hx : IsDyad x) : IsDyad (x / 2) :=
  div_eq_mul_inv x _ ▸ hx.mul inv_two

theorem two_zpow (j : ℤ) : IsDyad (2 ^ j) := by
  cases j with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using (ofNat 2).pow k
  | negSucc k => rw [zpow_negSucc]; exact inv_two_pow _

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, IsDyad (f i)) :
    IsDyad (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem prod {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, IsDyad (f i)) :
    IsDyad (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h

theorem exists_rat (h : IsDyad x) : ∃ q : ℚ, (q : ℝ) = x := by
  obtain ⟨k, n, hk⟩ := h
  refine ⟨n / 2 ^ k, ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
    ← hk, mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]

theorem dense : Dense {x : ℝ | IsDyad x} := by
  refine Metric.dense_iff.mpr fun x r hr => ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r⁻¹ one_lt_two
  obtain ⟨y, hy, hy'⟩ := DyadAt.approx x k
  refine ⟨y, Metric.mem_ball'.mpr (hy'.trans ?_), hy.isDyad⟩
  exact (inv_lt_comm₀ (pow_pos zero_lt_two k) hr).mpr hk

end IsDyad

variable {d : ℕ}

def DyadPoint (z : PC d) : Prop :=
  (∀ i, IsDyad (z.1 i)) ∧ ∀ i, IsDyad (z.2 i)

variable {z u : PC d}

namespace DyadPoint

@[simp] theorem zero : DyadPoint (0 : PC d) :=
  ⟨fun _ => IsDyad.zero, fun _ => IsDyad.zero⟩

theorem neg (h : DyadPoint z) : DyadPoint (-z) :=
  ⟨fun i => (h.1 i).neg, fun i => (h.2 i).neg⟩

theorem add (hz : DyadPoint z) (hu : DyadPoint u) : DyadPoint (z + u) :=
  ⟨fun i => (hz.1 i).add (hu.1 i), fun i => (hz.2 i).add (hu.2 i)⟩

theorem sub (hz : DyadPoint z) (hu : DyadPoint u) : DyadPoint (z - u) :=
  sub_eq_add_neg z u ▸ hz.add hu.neg

theorem smul (ht : IsDyad t) (h : DyadPoint z) : DyadPoint (t • z) :=
  ⟨fun i => ht.mul (h.1 i), fun i => ht.mul (h.2 i)⟩

private theorem axis (i j : Fin d) : IsDyad ((Pi.single i 1 : Rn d) j) := by
  rw [Pi.single_apply]
  split
  · exact IsDyad.one
  · exact IsDyad.zero

@[simp] theorem eQ (i : Fin d) : DyadPoint (eQ i) :=
  ⟨axis i, fun _ => IsDyad.zero⟩

@[simp] theorem eP (i : Fin d) : DyadPoint (eP i) :=
  ⟨fun _ => IsDyad.zero, axis i⟩

theorem dense : Dense {z : PC d | DyadPoint z} := by
  have h := dense_pi (s := fun _ : Fin d => {x | IsDyad x}) Set.univ (fun _ _ => IsDyad.dense)
  exact (h.prod h).mono fun _ hz =>
    ⟨fun i => hz.1 i (Set.mem_univ i), fun i => hz.2 i (Set.mem_univ i)⟩

theorem X (g : Gen d) (hz : DyadPoint z) : DyadPoint (g.X z) := by
  cases g with
  | ct => exact zero
  | q i => exact (eP i).neg
  | p i => exact eQ i
  | qs i => exact ((eP i).smul (hz.1 i)).neg
  | ps i => exact (eQ i).smul (hz.2 i)
  | qc i => exact ((eP i).smul ((hz.1 i).pow 2)).neg
  | pc i => exact (eQ i).smul ((hz.2 i).pow 2)
  | mix i j => exact (((eP j).smul (hz.1 i)).add ((eP i).smul (hz.1 j))).neg

theorem step (g : Gen d) (ht : IsDyad t) (hz : DyadPoint z) : DyadPoint (g.step t z) :=
  hz.add ((hz.X g).smul ht)

end DyadPoint

namespace Word

variable {v w : Word d} {a : Gen d × ℝ}

@[simp] theorem dyadic_nil : Dyadic ([] : Word d) :=
  fun _ h => (List.not_mem_nil h).elim

@[simp] theorem dyadic_cons : Dyadic (a :: w) ↔ IsDyad a.2 ∧ w.Dyadic :=
  List.forall_mem_cons

theorem Dyadic.cons (ha : IsDyad a.2) (hw : w.Dyadic) : Dyadic (a :: w) :=
  dyadic_cons.mpr ⟨ha, hw⟩

@[simp] theorem dyadic_append : Dyadic (v ++ w) ↔ v.Dyadic ∧ w.Dyadic :=
  List.forall_mem_append

theorem Dyadic.append (hv : v.Dyadic) (hw : w.Dyadic) : Dyadic (v ++ w) :=
  dyadic_append.mpr ⟨hv, hw⟩

theorem Dyadic.rev (h : w.Dyadic) : w.rev.Dyadic := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact (h _ (List.mem_reverse.mp ha)).neg

@[simp] theorem dyadic_rev : w.rev.Dyadic ↔ w.Dyadic :=
  ⟨fun h => rev_rev w ▸ h.rev, Dyadic.rev⟩

theorem Dyadic.act (hw : w.Dyadic) (hz : DyadPoint z) : DyadPoint (w.act z) := by
  induction w generalizing z with
  | nil => exact hz
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := dyadic_cons.mp hw
    exact ih hw (hz.step a.1 ha)

end Word

end OAI.MathematicalPhysics.NewtonianGravity.Two
