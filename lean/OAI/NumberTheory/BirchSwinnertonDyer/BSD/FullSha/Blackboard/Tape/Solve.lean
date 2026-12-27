module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Gauge

/-!
# Small fixed points on formal discs
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

namespace Tape

variable {g : ℕ} {R : Type} [CommRing R]

def depth (n : ℕ) : Ideal (Tape g R) where
  carrier := {x | ∀ i, wt i < n → mark i x = 0}
  add_mem' := fun hx hy i hi => by rw [map_add,hx i hi,hy i hi,add_zero]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := by
    intro y x hx i hi
    rw [smul_eq_mul,mark_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [← add_of_diag hp,wt_add] at hi
    rw [hx _ (by omega),mul_zero]

variable {x y : Tape g R} {m n : ℕ}

lemma mem_depth : x ∈ depth n ↔ ∀ i, wt i < n → mark i x = 0 := Iff.rfl

lemma depth_mono (h : n ≤ m) : (depth m : Ideal (Tape g R)) ≤ depth n :=
  fun _ hx i hi => hx i (hi.trans_le h)

lemma depth_zero : x ∈ depth 0 := fun _ hi => (Nat.not_lt_zero _ hi).elim

lemma depth_one : x ∈ depth 1 ↔ tip x = 0 := by
  refine ⟨fun h => by simpa using mem_depth.mp h 0 (by simp), fun h i hi => ?_⟩
  obtain rfl | h' := eq_or_ne i 0
  · rwa [mark_zero]
  · have := wt_pos h'
    omega


lemma depth_mul (hx : x ∈ depth n) (hy : y ∈ depth m) : x*y ∈ depth (n+m) := by
  intro i hi
  rw [mark_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [← add_of_diag hp,wt_add] at hi
  by_cases h : wt p.1 < n
  · rw [mem_depth.mp hx _ h, zero_mul]
  · rw [mem_depth.mp hy _ (by omega),mul_zero]

lemma depth_ext (h : ∀ n, x - y ∈ depth n) : x = y := by
  refine ext fun i => ?_
  have := mem_depth.mp (h _) i (Nat.lt_succ_self _)
  rwa [map_sub,sub_eq_zero] at this


section

variable {N : ℕ} (a b : Tape g R) (p : Fin N → Tape g R)

/-- Equation X = a + bX + Σ p_j X^(j+2). -/
def step (x : Tape g R) : Tape g R :=
  a + b*x + ∑ j, p j * x^(j.val+2)

def seq : ℕ → Tape g R
  | 0 => 0
  | n+1 => step a b p (seq n)

def root : Tape g R :=
  make fun i => mark i (seq a b p (wt i+1))

lemma tip_seq (ha : tip a = 0) (n : ℕ) : tip (seq a b p n) = 0 := by
  induction n with
  | zero => simp [seq]
  | succ n ih => simp [seq,step,ha,ih]

lemma tip_root (ha : tip a = 0) : tip (root a b p) = 0 := by
  rw [← mark_zero,root,mark_make,mark_zero,tip_seq a b p ha]


private lemma improve (hb : tip b = 0) (hx : tip x = 0) (hy : tip y = 0)
    (h : x - y ∈ depth n) :
    step a b p x - step a b p y ∈ depth (n+1) := by
  rw [step,step,add_sub_add_comm,add_sub_add_left_eq_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, mul_comm b]
  refine Ideal.add_mem _ (depth_mul h (depth_one.mpr hb)) (Ideal.sum_mem _ fun j _ => ?_)
  rw [← mul_sub]
  apply Ideal.mul_mem_left
  rw [show x^(j.val+2) - y^(j.val+2) =
    (x^(j.val+1) - y^(j.val+1)) * x + (x-y) * y^(j.val+1) by ring]
  obtain ⟨q,hq⟩ := sub_dvd_pow_sub_pow x y (j.val+1)
  rw [hq]
  exact Ideal.add_mem _
    (depth_mul (Ideal.mul_mem_right q _ h) (depth_one.mpr hx))
    (depth_mul h (depth_one.mpr (by simp [hy])))


variable {a b} (ha : tip a = 0) (hb : tip b = 0)
include ha hb

private lemma seq_depth (h : n ≤ m) : seq a b p m - seq a b p n ∈ depth n := by
  induction n generalizing m with
  | zero => exact depth_zero
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [seq,seq]
      exact improve a b p hb (tip_seq a b p ha _) (tip_seq a b p ha _) (ih (by omega))


private lemma mark_root (i : Key g) (hi : wt i < n) :
    mark i (seq a b p n) = mark i (root a b p) := by
  have := mem_depth.mp (seq_depth p ha hb hi) i (Nat.lt_succ_self _)
  rw [root,mark_make]
  rwa [map_sub,sub_eq_zero] at this

lemma root_step : root a b p = step a b p (root a b p) := by
  have c (n) : seq a b p n - root a b p ∈ depth n := fun i hi => by
    rw [map_sub,mark_root p ha hb i hi,sub_self]
  refine depth_ext fun n => ?_
  cases n with
  | zero => exact depth_zero
  | succ n =>
    rw [← sub_sub_sub_cancel_left _ _ (seq a b p (n+1))]
    refine Ideal.sub_mem _ ?_ (c (n+1))
    exact improve a b p hb (tip_seq a b p ha _) (tip_root a b p ha) (c n)

end


variable {K : Type} [Field K] [NumberField K] [Places K]
    {v : Place K} {r : ℝ}

lemma gauge_root_of_step {N : ℕ} {a b : Tape g K} {p : Fin N → Tape g K}
    (ha : tip a = 0) (hb : tip b = 0) {c : ℝ}
    (h : ∀ x, Gauge v r x c → Gauge v r (step a b p x) c) :
    Gauge v r (root a b p) c := by
  refine Gauge.of_limit (seq a b p) ?_ fun i => ?_
  · intro n
    induction n with
    | zero => exact Gauge.zero
    | succ _ ih => exact h _ ih
  · filter_upwards [Filter.eventually_gt_atTop (wt i)] with n hn
    exact mark_root p ha hb i hn


lemma gauge_root {N : ℕ} {a b : Tape g K} {p : Fin N → Tape g K}
    (ha : tip a = 0) (hb : tip b = 0) {d : ℝ} (hd : 0 ≤ d)
    (ga : Gauge v r a d) (gb : Gauge v r b d) (gp : ∀ j, Gauge v r (p j) d) :
    Gauge v (r + 2*d + (N+5)*cap v) (root a b p) 0 := by
  let c := -d-(N+3)*cap v
  have e := cap_nonneg v
  have ne := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) e
  have hc : c ≤ 0 := by unfold c; linarith
  have hr : r ≤ r + 2*d + (N+5)*cap v := by linarith
  refine (gauge_root_of_step ha hb ?_).mono hc
  intro x hx
  unfold step
  refine (Gauge.add (a := c-cap v) ?_ ?_).mono (by linarith)
  · refine (Gauge.add (a := c-2*cap v) ?_ ?_).mono (by linarith)
    · exact ga.shrink_zero ha hr (by unfold c; linarith)
    · exact ((gb.shrink_zero (b := -2*cap v) hb hr (by linarith)).mul hx).mono (by linarith)
  · refine (Gauge.sum' (a := d+2*c) ?_).mono (by rw [Fintype.card_fin]; unfold c; linarith)
    intro j
    refine (((gp j).shrink hr).mul (hx.pow _)).mono ?_
    push_cast
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j.val) hc]


lemma inverse_eq (h : x*y = 1) : Ring.inverse x = y := by
  have u := IsUnit.of_mul_eq_one y h
  exact u.mul_left_cancel ((Ring.mul_inverse_cancel x u).trans h.symm)


lemma gauge_inverse_tail {t : Tape g K} (ht : tip t = 0)
    (gt : Gauge v r t (-cap v)) :
    Gauge v r (Ring.inverse (1-t)) (cap v) := by
  let p : Fin 0 → Tape g K := 0
  have g : Gauge v r (root t t p) 0 := by
    refine gauge_root_of_step ht ht fun x hx => ?_
    simp only [step,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact (gt.add ((gt.mul hx).mono (by linarith))).mono (by linarith)
  have e : (1-t)*(1+root t t p) = 1 := by
    have := root_step p ht ht
    simp [step] at this
    linear_combination this
  rw [inverse_eq e]
  exact (Gauge.one.add g).mono (by linarith)


lemma Gauge.inverse {x : Tape g K} {s a b : ℝ}
    (hx : Gauge v r x a) (u : tip x ≠ 0) (hi : v.abs ((tip x)⁻¹) ≤ Real.exp b)
    (hr : r ≤ s) (ha : a+b+cap v ≤ s-r) :
    Gauge v s (Ring.inverse x) (b+cap v) := by
  let z : Tape g K := ink ((tip x)⁻¹)
  have gz : Gauge v r z b := const hi
  have e : tip (x*z) = 1 := by simp [z,u]
  have g := (hx.mul gz).tail.neg
  rw [e,map_one,neg_sub] at g
  have ht : tip (1 - x*z) = 0 := by rw [map_sub,map_one,e,sub_self]
  have g' := gauge_inverse_tail ht (g.shrink_zero ht hr (by linarith))
  rw [sub_sub_cancel] at g'
  have un : IsUnit (x*z) := (isUnit_map_iff tip _).mp (e.symm ▸ isUnit_one)
  have : x * (z * Ring.inverse (x*z)) = 1 := by
    rw [← mul_assoc, Ring.mul_inverse_cancel _ un]
  rw [inverse_eq this]
  exact (gz.shrink hr).mul g'

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
