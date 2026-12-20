module

public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.BSD.C14.Many.Bins
import Mathlib.Algebra.BigOperators.Fin

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open scoped BigOperators

/-- The two-mesh schedule for a single active word. -/
structure Schedule (G : Type*) [Fintype G] (d : ℕ) where
  b : Bins G d
  Ω : Box
  (l e A P : ℝ)
  n : ℕ
  A_pos : 0 < A
  P_pos : 0 < P
  n_pos : 0 < n
  slope : Ω.band.upper ≤ l
  margin : l * Ω.h + d * (A / Fintype.card G) < e / 2
  few : b.depth ≤ b.W / 4
  fine : (d : ℝ) * b.mesh < Ω.h / n / 2

namespace Schedule

variable {G : Type*} [Fintype G] {d : ℕ} (s : Schedule G d)

instance : NeZero s.n := ⟨s.n_pos.ne'⟩

/-- Through-depth needed for one test. -/
def minDepth := d * (s.A / Fintype.card G)

/-- Cost of one age bin. -/
def τ := s.l * s.Ω.h / s.n

/-- Small vertical drop. -/
def small := s.Ω.h / s.n / 2

/-- Large vertical drop. -/
def big := s.e / (2 * s.l)

/-- Score gain after large drop despite upward rounding. -/
def gain := s.P * (s.big - d * s.b.mesh)

/-- Width needed for a grid. -/
def need := s.b.W + s.A / s.Ω.band.lower

/-- Rank factor paid in the grid upper bound. -/
def factor := (s.need / s.b.W) ^ d

/-- Total rank error allowance. -/
def η := (s.factor - 1) + 3 / s.n

def endAt (i : Fin s.n) := s.Ω.h / s.n * (i.val + 1)

def low (i : Fin s.n) := s.e - (i.val + 2) * s.τ

def high (i : Fin s.n) := s.e + (1 - (i.val : ℝ)) * s.τ

lemma l_pos : 0 < s.l := s.Ω.band.upper_pos.trans_le s.slope
lemma minDepth_nonneg : 0 ≤ s.minDepth := mul_nonneg (by positivity) (div_nonneg s.A_pos.le (by positivity))
lemma npos : (0:ℝ) < s.n := Nat.cast_pos.mpr s.n_pos
lemma whole_pos : 0 < s.l * s.Ω.h := mul_pos s.l_pos s.Ω.pos
lemma e_pos : 0 < s.e := by
  have h : s.l * s.Ω.h + s.minDepth < s.e / 2 := s.margin
  linarith only [h, s.minDepth_nonneg, s.whole_pos]

lemma τ_pos : 0 < s.τ := div_pos s.whole_pos s.npos
lemma small_pos : 0 < s.small := half_pos (div_pos s.Ω.pos s.npos)
lemma big_pos : 0 < s.big := div_pos s.e_pos (mul_pos (by norm_num) s.l_pos)
lemma need_lb : s.b.W ≤ s.need :=
  le_add_of_nonneg_right (div_pos s.A_pos s.Ω.band.lower_pos).le
lemma need_pos : 0 < s.need := s.b.positive.trans_le s.need_lb
lemma factor_lb : 1 ≤ s.factor := one_le_pow₀ ((one_le_div s.b.positive).mpr s.need_lb)
lemma η_nonneg : 0 ≤ s.η := add_nonneg (sub_nonneg.mpr s.factor_lb) (by positivity)

lemma τ_le : s.τ ≤ s.l * s.Ω.h :=
  div_le_self s.whole_pos.le (by exact_mod_cast s.n_pos)

lemma gain_lb : s.P * (s.e / (4 * s.l)) ≤ s.gain := by
  have h : s.l * s.Ω.h + s.minDepth < s.e / 2 := s.margin
  apply mul_le_mul_of_nonneg_left _ s.P_pos.le
  have hs : s.small ≤ s.e / (4 * s.l) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) s.l_pos)]
    have := s.τ_le
    unfold τ at this
    unfold small
    linear_combination 2 * this + 2 * h + 2 * s.minDepth_nonneg
  have hs' : d * s.b.mesh < s.small := s.fine
  rw [show s.big = 2 * (s.e / (4 * s.l)) by unfold big; rw [div_mul_eq_div_div, div_mul_eq_div_div]; ring]
  linarith only [hs, hs']

lemma endAt_pos (i) : 0 < s.endAt i :=
  mul_pos (div_pos s.Ω.pos s.npos) (by positivity)

lemma endAt_mono : Monotone s.endAt := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr h) _)
    (div_pos s.Ω.pos s.npos).le

lemma endAt_last (i : Fin s.n) (hi : i.val + 1 = s.n) :
    s.endAt i = s.Ω.h := by
  rw [endAt, show (i.val : ℝ) + 1 = s.n by exact_mod_cast hi, div_mul_cancel₀ _ s.npos.ne']

lemma endAt_le (i) : s.endAt i ≤ s.Ω.h := by
  let j : Fin s.n := ⟨_, Nat.sub_lt s.n_pos Nat.one_pos⟩
  exact (s.endAt_mono (show i ≤ j from Nat.le_pred_of_lt i.isLt)).trans_eq
    (s.endAt_last j (Nat.sub_add_cancel s.n_pos))

lemma low_eq (i) : s.low i = s.e - s.l * s.endAt i - s.τ := by
  unfold low endAt τ
  ring

lemma high_eq (i) : s.high i = s.e - s.l * s.endAt i + 2 * s.τ := by
  unfold high endAt τ
  ring

lemma low_lb (i) : s.minDepth ≤ s.low i := by
  have h : s.l * s.Ω.h + s.minDepth < s.e / 2 := s.margin
  rw [low_eq]
  have k := mul_le_mul_of_nonneg_left (s.endAt_le i) s.l_pos.le
  linarith only [k, h, s.τ_le, s.minDepth_nonneg]

lemma low_le (i) : s.low i ≤ s.e :=
  sub_le_self _ (mul_nonneg (by positivity) s.τ_pos.le)

lemma high_anti : Antitone s.high :=
  fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl (Nat.cast_le.mpr h)) s.τ_pos.le)

/-- Tiny drop fits at lower through-depth and bin endpoint. -/
lemma fits_small (i) : s.l * s.endAt i + s.low i + s.l * s.small < s.e := by
  rw [low_eq, show s.l * s.small = s.τ / 2 by unfold τ small; ring]
  linarith only [s.τ_pos]

/-- Large drop fits the minimal through-depth. -/
lemma fits_big (i) : s.l * s.endAt i + s.minDepth + s.l * s.big < s.e := by
  have h : s.l * s.Ω.h + s.minDepth < s.e / 2 := s.margin
  rw [show s.l * s.big = s.e / 2 by
    rw [big, div_mul_eq_div_div, mul_div_cancel₀ _ s.l_pos.ne']]
  linarith only [h, mul_le_mul_of_nonneg_left (s.endAt_le i) s.l_pos.le]

lemma roundup {v : ℝ} (hv : 0 < v) (hv' : v ≤ s.Ω.h) :
    ∃ i, v ≤ s.endAt i ∧ s.l * s.endAt i ≤ s.l * v + s.τ := by
  let r := s.Ω.h / s.n
  have hr : 0 < r := div_pos s.Ω.pos s.npos
  let k := ⌈v / r⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos hv hr)
  have hk' : k ≤ s.n := Nat.ceil_le.mpr ((div_le_iff₀ hr).mpr (by
    rwa [show (s.n : ℝ) * r = s.Ω.h from mul_div_cancel₀ _ s.npos.ne']))
  let i : Fin s.n := ⟨k - 1, (Nat.sub_lt hk Nat.one_pos).trans_le hk'⟩
  have e : s.endAt i = (k : ℝ) * r := by
    rw [endAt, show (i.val : ℝ) + 1 = k by exact_mod_cast Nat.sub_add_cancel hk, mul_comm]
  refine ⟨i, ?_⟩
  rw [e]
  refine ⟨(div_le_iff₀ hr).mp (Nat.le_ceil _), ?_⟩
  have h : ((k : ℝ) - 1) * r ≤ v :=
    (le_div_iff₀ hr).mp (sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (div_pos hv hr).le).le)
  rw [show s.τ = s.l * r by unfold τ r; ring]
  have := s.l_pos
  linear_combination s.l * h

private lemma shift_one (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f k ∈ Set.Icc 0 1) :
    (∑ i : Fin n, f i.val) ≤ (∑ i : Fin n, f (i.val + 1)) + 1 := by
  have e := Fin.sum_univ_succ (n := n) (fun i => f i.val)
  rw [Fin.sum_univ_castSucc] at e
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at e
  linarith only [e, (hf 0).2, (hf n).1]

private lemma shift_three (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f k ∈ Set.Icc 0 1) :
    (𝔼 i : Fin n, f i.val) ≤ (𝔼 i : Fin n, f (i.val + 3)) + 3 / n := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₁ := shift_one n f hf
  have h₂ := shift_one n (fun i => f (i+1)) (fun i => hf _)
  have h₃ := shift_one n (fun i => f (i+2)) (fun i => hf _)
  linear_combination h₁ + h₂ + h₃

/-- Cost of the grid upper bound relative to the triangular lower bound. -/
lemma shift (f : ℝ → ℝ) (hf : ∀ z, f z ∈ Set.Icc 0 1) :
    s.factor * (𝔼 i, f (s.high i)) ≤ (𝔼 i, f (s.low i)) + s.η := by
  let g (k : ℕ) := f (s.e + (1 - (k : ℝ)) * s.τ)
  have h : (𝔼 i, f (s.high i)) ≤ (𝔼 i, f (s.low i)) + 3 / s.n := by
    refine (shift_three s.n g (fun _ => hf _)).trans_eq ?_
    have e (i : Fin s.n) : g (i.val + 3) = f (s.low i) := by
      unfold low g
      congr 1
      push_cast
      ring
    simp only [e]
  have h' : (𝔼 i, f (s.high i)) ≤ 1 := Finset.expect_le Finset.univ_nonempty (fun i _ => (hf _).2)
  have t := mul_nonneg (sub_nonneg.mpr s.factor_lb) (sub_nonneg.mpr h')
  rw [η]
  linear_combination h + t

/-- Age prefix in a band. -/
def drum (J : Band) (i : Fin s.n) : Box := ⟨J, s.endAt i, s.endAt_pos _⟩

/-- Full-height slot in a band. -/
def full (J : Band) : Box := ⟨J, s.Ω.h, s.Ω.pos⟩

lemma drum_sub (J i) : s.drum J i ≤ s.full J := ⟨le_rfl, s.endAt_le i⟩

lemma full_le {J} (hJ : J ≤ s.Ω.band) : s.full J ≤ s.Ω := ⟨hJ, le_rfl⟩

lemma drum_le {J} (hJ : J ≤ s.Ω.band) (i) : s.drum J i ≤ s.Ω :=
  (s.drum_sub J i).trans (s.full_le hJ)

end Schedule

end OAI.NumberTheory.BSD.C14.Many
