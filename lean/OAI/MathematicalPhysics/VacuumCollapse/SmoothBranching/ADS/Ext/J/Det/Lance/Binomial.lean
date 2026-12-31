module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Binomial factor in the oscillator ladder

Averaging the two lowering contributions gives a recurrence
for the cubic coupling; its solution uses a square root binomial
weight. We estimate it from below in the central range. An elementary
entropy bound suffices; no need of sharp Stirling asymptotics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

/-! ## Real binomial probabilities -/

namespace Weight

def pmf (p : ℝ) (a b : ℕ) : ℝ :=
  (a + b).choose a * p ^ a * (1 - p) ^ b

variable {p : ℝ}

theorem zero : pmf p 0 0 = 1 := by simp [pmf]

theorem swap (a b : ℕ) : pmf p a b = pmf (1 - p) b a := by
  unfold pmf
  rw [Nat.choose_symm_add, add_comm a, sub_sub_cancel]
  ring

theorem down (a b : ℕ) :
    (a + 1 : ℝ) * pmf p (a + 1) b = (a + b + 1) * p * pmf p a b := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq (a + b) a)
  push_cast at h
  unfold pmf
  rw [add_right_comm a 1 b, pow_succ]
  linear_combination -p ^ (a + 1) * (1 - p) ^ b * h

open Finset

theorem total (p : ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), pmf p i (n - i) = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  refine (sum_congr rfl (fun i hi => ?_)).trans h.symm
  unfold pmf
  rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  ring

variable (hp : 0 ≤ p) (hq : 0 ≤ 1 - p)
include hp hq

theorem nonneg (a b : ℕ) : 0 ≤ pmf p a b := by unfold pmf; positivity

theorem upper (a b : ℕ) : pmf p a b ≤ 1 := by
  rw [← total p (a + b)]
  simpa using single_le_sum (s := range (a + b + 1)) (f := fun i => pmf p i (a + b - i))
    (fun i _ => nonneg hp hq _ _) (a := a) (mem_range.mpr (by omega))

private theorem tail (a b : ℕ) (h : (a + b : ℝ) * p = a)
    (i : ℕ) (hi : a ≤ i) (hi' : i ≤ a + b) :
    pmf p i (a + b - i) ≤ pmf p a b := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    apply le_trans _ (ih (by omega))
    let j := a + b - (i + 1)
    change pmf p (i + 1) j ≤ _
    rw [show a + b - i = j + 1 by dsimp [j]; omega]
    have e : (i + j + 1 : ℝ) = a + b := by
      exact_mod_cast (show i + j + 1 = a + b by dsimp [j]; omega)
    have ei : (a : ℝ) ≤ i := by exact_mod_cast hi
    apply le_trans (b := pmf p i j)
    · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < i + 1 by positivity)
      rw [down, e, h]
      exact mul_le_mul_of_nonneg_right (by linarith) (nonneg hp hq ..)
    · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < j + 1 by positivity)
      rw [swap i (j + 1), down, ← swap]
      exact mul_le_mul_of_nonneg_right (by rw [add_comm (j : ℝ) i, e]; linarith)
        (nonneg hp hq ..)

theorem typical (a b : ℕ) (h : (a + b : ℝ) * p = a) :
    1 ≤ (a + b + 1 : ℝ) * pmf p a b := by
  have step (i : ℕ) (hi : i ≤ a + b) : pmf p i (a + b - i) ≤ pmf p a b := by
    rcases le_total a i with he | he
    · exact tail hp hq a b h i he hi
    · have h' := tail hq (by linarith) b a (by linarith) (a + b - i) (by omega) (by omega)
      rw [show b + a - (a + b - i) = i by omega, ← swap, ← swap] at h'
      exact h'
  calc 1 = ∑ i ∈ range (a + b + 1), pmf p i (a + b - i) := (total ..).symm
       _ ≤ ∑ _i ∈ range (a + b + 1), pmf p a b :=
          sum_le_sum (fun i hi => step i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
       _ = _ := by simp

omit hp hq

private theorem coins (x : ℝ) (hp : 0 < p) : Real.exp (1 - x / p) * x ≤ p := by
  rw [← neg_sub, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀ hp).mp (by linarith [Real.add_one_le_exp (x / p - 1)])

/-- Compare to the empirical optimum by the elementary entropy inequality. -/
theorem lower (hp : 0 < p) (hq : 0 < 1 - p) (a b : ℕ) (h : 0 < a + b) :
    Real.exp (-(((a : ℝ) - (a + b) * p) ^ 2 / ((a + b) * p * (1 - p)))) ≤
      (a + b + 1 : ℝ) * pmf p a b := by
  have hp' := hp.ne'
  have hq' := hq.ne'
  have hm : 0 < (a + b : ℝ) := by exact_mod_cast h
  let x := a / (a + b : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr ((div_le_one hm).mpr (by linarith))
  rw [show -(((a : ℝ) - (a + b) * p) ^ 2 / ((a + b) * p * (1 - p))) =
    a * (1 - x / p) + b * (1 - (1 - x) / (1 - p)) by dsimp [x]; field_simp; ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  apply le_trans (le_mul_of_one_le_right (by positivity)
    (typical hx hy a b (by dsimp [x]; field_simp)))
  unfold pmf
  let A := Real.exp (1 - x / p)
  let B := Real.exp (1 - (1 - x) / (1 - p))
  calc _ = (a + b + 1 : ℝ) * ((a + b).choose a * (A * x) ^ a * (B * (1 - x)) ^ b) := by
             rw [mul_pow A, mul_pow B]
             dsimp [A, B]
             ring
       _ ≤ _ := by
         have ax : A * x ≤ p := coins _ hp
         have by' : B * (1 - x) ≤ 1 - p := coins _ hq
         have : 0 ≤ B := (Real.exp_pos _).le
         have : 0 ≤ A := (Real.exp_pos _).le
         gcongr

end Weight

/-! ## Transferring on integer levels

Fix the representative for `p`. Levels vary. -/

open Ultra

variable [Zoom]

def Level (a : K) : Prop := IntK a ∧ 0 ≤ a

namespace Bin

def snap (x : ℝ) := ⌊x + 1 / 2⌋₊

private theorem snap_eq {a : K} {x : Hy ℝ} {n : Hy ℕ} (hx : Reads a x) (hn : Reads a (↑n)) :
    Ev (snap x = n) := by
  have hhalf : Reads (1 / 2 : K) (1 / 2) := Reads.one.div (.ofNat _) (by norm_num)
  filter_upwards [hn.ev_lt (hx.add hhalf) (by linarith),
    (hx.add hhalf).ev_lt (hn.add .one) (by linarith)] with _ hl hr
  exact Nat.floor_eq_on_Ico _ _ ⟨hl.le, hr⟩

private theorem witness {a : K} (h : Level a) : ∃ n : Hy ℕ, Reads a (↑n) := by
  obtain ⟨z, hz⟩ := h.1
  refine ⟨z.toNat, hz.congr ?_⟩
  filter_upwards [((Reads.intCast 0).le_int_iff hz).mp (by simpa using h.2)] with _ e
  exact_mod_cast (Int.toNat_of_nonneg e).symm

def prob (p a b : K) : K :=
  K.of (Weight.pmf (rep p) (snap (rep a)) (snap (rep b)))

variable {p a b : K} (hp : 0 < p) (hq : 0 < 1 - p)
include hp hq

private theorem reads {x y : Hy ℕ} (hx : Reads a (↑x)) (hy : Reads b (↑y)) :
    Reads (prob p a b) (Weight.pmf (rep p) x y) := by
  unfold prob
  refine (Moderate.reads ?_).congr ?_
  · refine (Moderate.const 1).of_bound (.of_le ?_ ?_)
    all_goals
      filter_upwards [(Reads.rep p).ev_pos hp, (Reads.one.sub (.rep p)).ev_pos hq] with _ l r
    · exact Weight.nonneg l.le r.le ..
    · exact Weight.upper l.le r.le ..
  · filter_upwards [snap_eq (.rep _) hx, snap_eq (.rep _) hy] with _ e f
    rw [e, f]

theorem lift_prob : LiftsOn (fun z : K × K => prob p z.1 z.2) {z | Level z.1 ∧ Level z.2} := by
  refine ⟨fun z => Weight.pmf (rep p) (snap z.1) (snap z.2), ?_⟩
  intro a h x hx
  obtain ⟨i, hi⟩ := witness h.1
  obtain ⟨j, hj⟩ := witness h.2
  refine (reads hp hq hi hj).congr ?_
  filter_upwards [snap_eq hx.fst hi, snap_eq hx.snd hj] with _ e f
  rw [e, f]

theorem zero : prob p 0 0 = 1 := by
  have r : Reads (0 : K) (↑(0 : ℕ)) := by simpa using (Reads.natCast 0 (A := K))
  exact (reads hp hq r r).eq .one (.of_forall Weight.zero)

theorem nonneg (ha : Level a) (hb : Level b) : 0 ≤ prob p a b := by
  obtain ⟨x, hx⟩ := witness ha
  obtain ⟨y, hy⟩ := witness hb
  apply Reads.zero.le (reads hp hq hx hy)
  filter_upwards [(Reads.rep p).ev_pos hp, (Reads.one.sub (.rep p)).ev_pos hq] with _ l r
  exact Weight.nonneg l.le r.le ..

omit hp hq in
private theorem succ {x : Hy ℕ} (hx : Reads a (↑x)) : Reads (a + 1) (↑(x + 1)) := by
  push_cast
  exact hx.add .one

theorem left (ha : Level a) (hb : Level b) :
    (a + 1) * prob p (a + 1) b = (a + b + 1) * p * prob p a b := by
  obtain ⟨x, hx⟩ := witness ha
  obtain ⟨y, hy⟩ := witness hb
  exact ((hx.add .one).mul (reads hp hq (succ hx) hy)).eq
    ((((hx.add hy).add .one).mul (.rep p)).mul (reads hp hq hx hy))
    (.of_forall (Weight.down _ _))

theorem right (ha : Level a) (hb : Level b) :
    (b + 1) * prob p a (b + 1) = (a + b + 1) * (1 - p) * prob p a b := by
  obtain ⟨x, hx⟩ := witness ha
  obtain ⟨y, hy⟩ := witness hb
  apply ((hy.add .one).mul (reads hp hq hx (succ hy))).eq
    ((((hx.add hy).add .one).mul (.sub .one (.rep p))).mul (reads hp hq hx hy))
  exact .of_forall (by intro; rw [Weight.swap, Weight.down, ← Weight.swap, add_comm (y : ℝ) x])

theorem lower (ha : Level a) (hb : Level b) (h : 0 < a + b) :
    K.exp (-((a - (a + b) * p) ^ 2 / ((a + b) * p * (1 - p)))) ≤
      (a + b + 1) * prob p a b := by
  obtain ⟨x, hx⟩ := witness ha
  obtain ⟨y, hy⟩ := witness hb
  have hr := Reads.rep p
  have hs := hx.add hy
  have hden := (mul_pos (mul_pos h hp) hq).ne'
  have read := (((hx.sub (hs.mul hr)).pow 2).div
    ((hs.mul hr).mul (Reads.one.sub hr)) hden).neg.exp
    (.of_nonpos (neg_nonpos.mpr (by positivity)))
  apply read.le ((hs.add .one).mul (reads hp hq hx hy))
  filter_upwards [hs.ev_pos h, hr.ev_pos hp, (Reads.one.sub hr).ev_pos hq] with _ a' l r
  exact Weight.lower l r x y (by exact_mod_cast a')

def weight (p a b : K) : K := K.sqrt (prob p a b)

theorem lift_weight : LiftsOn (fun z : K × K => weight p z.1 z.2) {z | Level z.1 ∧ Level z.2} :=
  (lift_prob hp hq).sqrt

theorem weight_zero : weight p 0 0 = 1 := by simp [weight, zero hp hq]

omit hp hq in
private theorem pull {a p m x y : K}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hp : 0 ≤ p) (e : 0 < a → a * x = m * p * y) :
    K.sqrt m * K.sqrt (p * a) * K.sqrt y = a * K.sqrt x := by
  rcases ha.eq_or_lt with e'|e'
  · simp [← e']
  rw [← K.sqrt_mul hm, ← K.sqrt_mul (by positivity),
      show m * (p * a) * y = a ^ 2 * x by linear_combination -a * (e e'),
      K.sqrt_mul (sq_nonneg _), K.sqrt_sq ha]

theorem recurrence (ha : Level a) (hb : Level b) (h : 0 < a + b) :
    K.sqrt (a + b) * weight p a b =
      K.sqrt (p * a) * weight p (a - 1) b + K.sqrt ((1 - p) * b) * weight p a (b - 1) := by
  have el (ea : 0 < a) : a * prob p a b = (a + b) * p * prob p (a - 1) b := by
    simpa [show a - 1 + b + 1 = a + b by ring] using
      left hp hq ⟨ha.1.sub .one,
        sub_nonneg.mpr (by simpa using IntK.zero.add_one_le ha.1 ea)⟩ hb
  have er (eb : 0 < b) : b * prob p a b = (a + b) * (1 - p) * prob p a (b - 1) := by
    simpa [show a + (b - 1) + 1 = a + b by ring] using
      right hp hq ha ⟨hb.1.sub .one,
        sub_nonneg.mpr (by simpa using IntK.zero.add_one_le hb.1 eb)⟩
  apply mul_left_cancel₀ (K.sqrt_pos.mpr h).ne'
  unfold weight
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      pull ha.2 h.le hp.le el, pull hb.2 h.le hq.le er, ← sq, K.sq_sqrt h.le]
  ring

/-! ## Solving the recurrence -/

private theorem weights (ha : 0 ≤ a) (hb : 0 ≤ b) :
    K.sqrt (p * a) + K.sqrt ((1 - p) * b) ≤ K.sqrt (a + b) := by
  rw [K.sqrt_mul hp.le, K.sqrt_mul hq.le]
  apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
  rw [K.sq_sqrt (add_nonneg ha hb)]
  calc
    _ ≤ ((K.sqrt p) ^ 2 + (K.sqrt (1 - p)) ^ 2) * ((K.sqrt a) ^ 2 + (K.sqrt b) ^ 2) :=
      by linear_combination sq_nonneg (K.sqrt p * K.sqrt b - K.sqrt (1 - p) * K.sqrt a)
    _ = _ := by rw [K.sq_sqrt hp.le, K.sq_sqrt hq.le, K.sq_sqrt ha, K.sq_sqrt hb]; ring

def row (a : K) := {x : K | Level x ∧ x ≤ a}

def Step (p : K) (f : K → K → K) (a b : K) : Prop :=
  ∀ x ∈ row a, ∀ y ∈ row b, 0 < x + y →
    K.sqrt (x + y) * f x y =
      K.sqrt (p * x) * f (x - 1) y + K.sqrt ((1 - p) * y) * f x (y - 1)

omit hp hq in
private theorem pred {x : K} (hx : x ∈ row a) (h : 0 < x) : x - 1 ∈ row a :=
  ⟨⟨hx.1.1.sub .one, sub_nonneg.mpr (by simpa using IntK.zero.add_one_le hx.1.1 h)⟩,
    (sub_le_self x zero_le_one).trans hx.2⟩

variable [IntegrationTheory] [GenericTheory]

private theorem max_principle (ha : Level a) (hb : Level b) (f : K → K → K)
    (hf : LiftsOn (Function.uncurry f) (row a ×ˢ row b))
    (h0 : f 0 0 = 0) (hs : Step p f a b) :
    f a b ≤ 0 := by
  have compact : CompactZ (row a ×ˢ row b) := by
    have e (x : K) : row x = (gridBoxZ 0 x).set :=
      Set.ext fun y => by simp [row, Level, mem_gridBoxZ_set_k, and_assoc]
    rw [e, e, ← gridBoxZ_set_prod (0, 0) (a, b)]
    exact MeasureZ.compact_set _
  have ne {z} (hz : z ∈ row a ×ˢ row b) : 0 < z.1 + z.2 + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg hz.1.1.2 hz.2.1.2) zero_lt_one
  have ab : (a, b) ∈ row a ×ˢ row b := ⟨⟨ha, le_rfl⟩, ⟨hb, le_rfl⟩⟩
  obtain ⟨⟨x, y⟩, hxy, hm⟩ := compact.exists_isMaxOn ⟨_, ab⟩
    (hf.div ((LiftsOn.id.fst.add LiftsOn.id.snd).add (.const 1)) (fun _ h => (ne h).ne'))
  by_contra! h
  let M := f x y / (x + y + 1)
  have hM : 0 < M := (div_pos h (ne ab)).trans_le (hm ab)
  have e : f x y = M * (x + y + 1) := (div_mul_cancel₀ _ (ne hxy).ne').symm
  have pos : 0 < f x y := e ▸ mul_pos hM (ne hxy)
  have hx : 0 ≤ x := hxy.1.1.2
  have hy : 0 ≤ y := hxy.2.1.2
  have hsum : 0 < x + y := by
    by_contra! h'
    rw [show x = 0 by linarith only [h', hx, hy],
      show y = 0 by linarith only [h', hx, hy], h0] at pos
    exact lt_irrefl _ pos
  have bound {s t : K} (hz : (s, t) ∈ row a ×ˢ row b) (hst : s + t + 1 = x + y) :
      f s t ≤ M * (x + y) := hst ▸ (div_le_iff₀ (ne hz)).mp (hm hz)
  apply lt_irrefl (K.sqrt (x + y) * f x y)
  calc
    _ = _ := hs x hxy.1 y hxy.2 hsum
    _ ≤ (K.sqrt (p * x) + K.sqrt ((1 - p) * y)) * (M * (x + y)) := by
      rw [add_mul]
      apply add_le_add
      · rcases hx.eq_or_lt with g|g
        · simp [← g]
        · exact mul_le_mul_of_nonneg_left (bound ⟨pred hxy.1 g, hxy.2⟩ (by ring)) (K.sqrt_nonneg _)
      · rcases hy.eq_or_lt with g|g
        · simp [← g]
        · exact mul_le_mul_of_nonneg_left (bound ⟨hxy.1, pred hxy.2 g⟩ (by ring)) (K.sqrt_nonneg _)
    _ ≤ K.sqrt (x + y) * (M * (x + y)) := mul_le_mul_of_nonneg_right
      (weights hp hq hx hy) (mul_pos hM hsum).le
    _ < _ := by
      rw [e]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (lt_add_one _) hM)
        (K.sqrt_pos.mpr hsum)

/-- Solving the ladder recurrence by a maximum principle. -/
theorem solve (ha : Level a) (hb : Level b) {f : K → K → K}
    (hf : LiftsOn (Function.uncurry f) (row a ×ˢ row b))
    (hs : Step p f a b) :
    f a b = weight p a b * f 0 0 := by
  let e x y := f x y - weight p x y * f 0 0
  have h0 : e 0 0 = 0 := by simp [e, weight_zero hp hq]
  have he : LiftsOn (Function.uncurry e) (row a ×ˢ row b) :=
    hf.sub (((lift_weight hp hq).mono (fun _ h => ⟨h.1.1, h.2.1⟩)).mul (.const _))
  have step : Step p e a b := by
    intro x hx y hy h
    dsimp [e]
    linear_combination hs x hx y hy h - f 0 0 * recurrence hp hq hx.1 hy.1 h
  apply sub_eq_zero.mp
  refine le_antisymm (max_principle hp hq ha hb e he h0 step)
    (neg_nonpos.mp (max_principle hp hq ha hb (fun x y => -e x y) he.neg
      (by simp [h0]) ?_))
  intro x hx y hy h
  linear_combination - step x hx y hy h

end Bin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance
