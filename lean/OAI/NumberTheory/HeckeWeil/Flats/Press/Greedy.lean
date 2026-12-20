module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Walsh

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Mix

open Walsh

variable {n h k l : ℕ}

/-- Penalty at level `u` on a Walsh character: size of packet if character trivial on packet
subspace, else zero. -/
def loss (m : Mix n h k l) (u : ℕ) (w : Lane n l) : ℝ :=
  ∑ i ∈ packet u 0, ch w (m.get (0, i))

/-- Total penalty on character. -/
def total (m : Mix n h k l) (w : Lane n l) : ℝ := ∑ u ∈ range (k + 1), m.loss u w

variable (m : Mix n h k l)

lemma loss_nn (u) (w) : 0 ≤ m.loss u w :=
  ch_positive _ (by intro y hy x; simp [top_add, mem_packet.mp hy]) _ (by
    intro x y
    rw [← ch_add, ← map_add]; simp)

lemma total_nn (w) : 0 ≤ m.total w := sum_nonneg fun u _ => m.loss_nn u w

lemma loss_le {u} (hu : u ≤ k) (w) : m.loss u w ≤ 2 ^ k := calc
  _ ≤ ∑ _ ∈ packet u (0 : Vec k), (1 : ℝ) := sum_le_sum fun _ _ => ch_le ..
  _ = 2 ^ u := by simp [card_zero_packet hu]
  _ ≤ _ := pow_le_pow_right₀ (by norm_num) hu

lemma total_le (w) : m.total w ≤ (k + 1 : ℝ) * 2 ^ k := by
  apply (sum_le_sum (fun _ h => m.loss_le (Nat.lt_succ_iff.mp (mem_range.mp h)) w)).trans
  simp

private abbrev L (h l k : ℕ) := Lane h l × Vec k

variable (i : Fin k)

private def shear (a x : L h l k) : L h l k :=
  if x.2 i = 0 then x else x + a

private lemma sqL (x : L h l k) : x + x = 0 := Prod.ext (lane_sq _) (vec_sq _)

private def shearE (a : L h l k) (ha : a.2 i = 0) : L h l k ≃+ L h l k where
  toFun := shear i a
  invFun := shear i a
  left_inv x := by
    by_cases h : x.2 i = 0 <;> simp [shear, h, ha, add_assoc, sqL]
  right_inv x := by
    by_cases h : x.2 i = 0 <;> simp [shear, h, ha, add_assoc, sqL]
  map_add' x y := by
    rcases bit_cases (x.2 i) with h | h <;> rcases bit_cases (y.2 i) with g | g <;>
      simp [shear, h, g, CharTwo.add_self_eq_zero, add_assoc,
        add_left_comm a y, add_comm a y, sqL]

/-- When adding bit `i` to packet, choose its basis image as `m.get b`. Extending the packet
level multiplies penalty by `1` plus the character on this vector. -/
private lemma modify (b : L h l k) (hb : b.2 i = 1) :
    ∃ m' : Mix n h k l, (∀ u ≤ i.val, m'.loss u = m.loss u) ∧
      ∀ w, m'.loss (i.val + 1) w = m.loss i.val w * (1 + ch w (m.get b)) := by
  let e : L h l k := (0, Vec.e i)
  let a := e + b
  have ea : a.2 i = 0 := by simp [a, e, Vec.e, hb, CharTwo.add_self_eq_zero]
  let m' : Mix n h k l := {
    get := (shearE i a ea).trans m.get
    stripe := by intro s; simp [shearE, shear, m.stripe]
  }
  have basis : m'.get e = m.get b := by
    have h : e.2 i ≠ 0 := by simp [e, Vec.e]
    change m.get (shear i a e) = _
    simp [shear, h, a, ← add_assoc, sqL]
  have same (u) (h : u ≤ i.val) : m'.loss u = m.loss u := by
    funext w
    exact sum_congr rfl fun x hx => by
      change ch w (m.get (shear i a (0, x))) = _
      have : x i = 0 := by simpa [top, h] using congrFun (mem_packet.mp hx) i
      simp [shear, this]
  refine ⟨m', same, fun w => ?_⟩
  rw [← same _ le_rfl]
  unfold loss; rw [sum_packet_succ, mul_add, mul_one, sum_mul]
  congr 1
  exact sum_congr rfl fun x _ => by
    rw [← basis, ← ch_add, ← map_add]
    simp [e]

/-- For nonzero frequency, sum of character over candidate images is nonpositive (complement
of a subspace). -/
private lemma half {w : Lane n l} (hw : w ≠ 0) :
    ∑ b : L h l k with b.2 i ≠ 0, ch w (m.get b) ≤ 0 := by
  have eq : ∑ b, ch w (m.get b) = 0 :=
    (Equiv.sum_comp m.get.toEquiv (ch w)).trans (ch_vanish hw)
  have hp : 0 ≤ ∑ b : L h l k with b.2 i = 0, ch w (m.get b) :=
    ch_positive _ (by intro b hb x; simp [(mem_filter.mp hb).2]) _ (by simp [ch_add])
  exact (le_add_of_nonneg_left hp).trans ((sum_filter_add_sum_filter_not _ _ _).trans eq).le

open scoped Classical in
/-- Nonzero frequencies. -/
def freqs (n l : ℕ) : Finset (Lane n l) := univ.erase 0

variable (p : Lane n l → ℝ) (hp : ∀ w, 0 ≤ p w)
include hp

/-- Thus can avoid increasing weighted penalty. -/
private lemma step :
    ∃ m' : Mix n h k l, (∀ u ≤ i.val, m'.loss u = m.loss u) ∧
      ∑ w ∈ freqs n l, p w * m'.loss (i.val + 1) w ≤ ∑ w ∈ freqs n l, p w * m.loss i.val w := by
  let s : Finset (L h l k) := {b : L h l k | b.2 i ≠ 0}
  have : ∃ b : L h l k, b.2 i ≠ 0 ∧
      (∑ w ∈ freqs n l, p w * m.loss i.val w * ch w (m.get b)) ≤ 0 := by
    by_contra! h
    apply not_lt_of_ge (a := ∑ b ∈ s, ∑ w ∈ freqs n l, p w * m.loss i.val w * ch w (m.get b))
      _ (sum_pos (fun b hb => h b (mem_filter.mp hb).2) ⟨(0, Vec.e i), by simp [s, Vec.e]⟩)
    rw [sum_comm]
    exact sum_nonpos fun w hw => by
      rw [← mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp _) (m.loss_nn ..))
        (m.half i (mem_erase.mp hw).1)
  obtain ⟨b, hb, g⟩ := this
  obtain ⟨m', old, now⟩ := m.modify i b ((bit_cases _).resolve_left hb)
  exact ⟨m', old, by simp_rw [now, mul_add, mul_one, ← mul_assoc, sum_add_distrib]; linarith⟩

/-- Weighted average total penalty at most `k+1`, for any nonnegative weights on nonzero
frequencies. -/
theorem greedy (eq : n = h + k) : ∃ m : Mix n h k l,
    ∑ w ∈ freqs n l, p w * m.total w ≤ (∑ w ∈ freqs n l, p w) * (k + 1) := by
  have aux (r) (hr : r ≤ k) : ∃ m : Mix n h k l, ∀ u ≤ r,
      ∑ w ∈ freqs n l, p w * m.loss u w ≤ ∑ w ∈ freqs n l, p w := by
    induction r with
    | zero =>
      obtain ⟨m⟩ := nonempty (l := l) eq
      refine ⟨m, fun u hu => ?_⟩
      have zero (w) : ch w (m.get (0, 0)) = 1 := by change ch w (m.get 0) = _; simp
      simp [Nat.eq_zero_of_le_zero hu, loss, zero]
    | succ r ih =>
      obtain ⟨m, hm⟩ := ih (by omega)
      obtain ⟨m', old, new⟩ := m.step ⟨r, hr⟩ p hp
      exact ⟨m', fun u hu => by
        rcases hu.eq_or_lt with rfl | h
        · exact new.trans (hm r le_rfl)
        · rw [old u (Nat.le_of_lt_succ h)]; exact hm u (by omega)⟩
  obtain ⟨m, hm⟩ := aux k le_rfl
  use m
  simp only [total, mul_sum]
  rw [sum_comm]
  apply (sum_le_sum fun u h => hm u (Nat.le_of_lt_succ (mem_range.mp h))).trans
  simp [mul_comm]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Mix
