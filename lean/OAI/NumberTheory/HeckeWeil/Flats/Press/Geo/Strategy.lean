module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.ShrinkMove
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.RefreshMove

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Refresh (Batch)

/-- Directions after refresh and `i` shrink steps. -/
def dirs (a : Batch) : ℕ → Alphabet
  | 0 => alphabet (Refresh.Dir a)
  | n + 1 => alphabet (Shrink.Edge (dirs a n))

variable (a : Batch)

lemma starts : 6 ≤ Fintype.card (dirs a 0).ty := by
  change 6 ≤ Fintype.card (Fin 6 ⊕ Fin a.d)
  simp

lemma nonempty_dir (i : ℕ) : Nonempty (dirs a i) := by
  cases i with
  | zero => exact ⟨Sum.inl 0⟩
  | succ i => exact ⟨((none, none), (none, none))⟩

def size (i : ℕ) := 16 * (Fintype.card (dirs a i).ty + 1)

lemma growth i : size a (i + 1) ≤ (size a i) ^ 4 := by
  let d := Fintype.card (dirs a i).ty
  have hd : Fintype.card (dirs a (i + 1)).ty = (d + 1) ^ 4 := by
    change Fintype.card (Shrink.Edge (dirs a i)) = _
    simp only [Fintype.card_prod, Fintype.card_option, d]
    ring
  unfold size
  rw [hd]
  change 16 * ((d + 1) ^ 4 + 1) ≤ (16 * (d + 1)) ^ 4
  rw [mul_pow]
  have : 0 < (d + 1) ^ 4 := by positivity
  omega

lemma size_le i : size a i ≤ (max 2 a.d) ^ (10 * 4 ^ i) := by
  induction i with
  | zero =>
    change 16 * (Fintype.card (Fin 6 ⊕ Fin a.d) + 1) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin, pow_zero, mul_one]
    calc
      _ ≤ (max 2 a.d) * (2 ^ 9) := by omega
      _ ≤ (max 2 a.d) * (max 2 a.d) ^ 9 := by gcongr; exact le_max_left ..
      _ = _ := (pow_succ' ..).symm
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, pow_mul (max ..) (_ * _) 4]
    exact (growth ..).trans (Nat.pow_le_pow_left ih _)

/--
Given length `i`, can close back up with ample room for refresh:
number of mesh ports can beat any fixed power of the degree.
-/
lemma batch_exists [Euc.MeshAPI] {n : ℕ} (npos : 0 < n) (fail : ¬ Euc.Flat n) (i : ℕ) :
    ∃ a : Batch, Refresh.Room a (dirs a i) := by
  let r := (10 * 4 ^ i) * 2
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨e, re, d, de, ⟨mesh⟩⟩ := Euc.MeshAPI.mesh n npos fail r rp r
  let a : Batch := ⟨2 ^ e, d, (Nat.le_self_pow (by omega) _), mesh⟩
  have big : size a i ^ 2 ≤ a.M := by
    refine (Nat.pow_le_pow_left (size_le a i) 2).trans ?_
    rw [← pow_mul]
    change (max 2 d) ^ r ≤ 2 ^ e
    rcases max_choice 2 d with h | h
    · rw [h]; gcongr
    · rw [h]; exact de
  refine ⟨a, ?_⟩
  unfold Refresh.Room Refresh.g
  norm_cast
  refine le_trans ?_ big
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, size]
  rw [show 16 = (4 : ℕ) ^ 2 by decide, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

def rise : ℝ := 1000001 / 1000000

lemma rise_gt : 1 < rise := by unfold rise; norm_num

variable {a} {cost : Market → ℕ} {last : ℕ}
  (shrink : ∀ i, Series cost 0 (dirs a i) (dirs a (i + 1)))
  (refresh : Series cost 1 (dirs a last) (dirs a 0))

/-- Weight on V: drops rapidly during shrink to cover amplification. -/
def coeff : ℕ → ℝ
  | 0 => 1 / (refresh.amp + 1)
  | i + 1 => coeff i / ((shrink i).amp * 3 + 1)

lemma coeff_pos (i) : 0 < coeff shrink refresh i := by
  induction i with
  | zero => rw [coeff]; have := refresh.amp0; positivity
  | succ i _ => rw [coeff]; have := (shrink i).amp0; positivity

/-- Weight on W rises exponentially. -/
def weight (i : ℕ) : Weight where
  a := rise ^ i
  b := coeff shrink refresh i
  a_ge := one_le_pow₀ rise_gt.le
  b_nn := (coeff_pos ..).le

/--
Many shrinks then one refresh. Enough rise before refresh to pay
for refresh even charging 4× (thus ratio 1/4).
-/
lemma step (high : 10000 ≤ rise ^ last) (i : Fin (last + 1)) :
    ∀ᶠ k in atTop, ∃ m : Move k (dirs a i) (dirs a (nextPhase i)),
      Sound cost (weight shrink refresh i) (weight shrink refresh (nextPhase i)) (ratio i) m := by
  unfold ratio nextPhase
  by_cases h : i.val = last
  · rw [ite_eq_left h, dite_eq_left h, h, Fin.val_zero]
    apply refresh.eventually_sound
    · have ha : coeff shrink refresh 0 * refresh.amp ≤ 1 := by
        rw [coeff, div_mul_eq_mul_div, div_le_one]
        · linarith
        · linarith [refresh.amp0]
      simp only [wRate, weight, pow_zero, rate, eps, epsilon]
      push_cast
      linarith only [high, ha]
    · simp only [weight]
      linarith only [coeff_pos shrink refresh last]
  · rw [ite_eq_right h, dite_eq_right h]
    apply (shrink i).eventually_sound
    · have p : 0 < rise ^ i.val := pow_pos (zero_lt_one.trans rise_gt) _
      simp only [wRate, weight, pow_succ, rate, eps, epsilon]
      push_cast
      unfold rise at p ⊢
      linarith only [p]
    · simp only [weight, coeff]
      have := (shrink i).amp0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith only [coeff_pos shrink refresh i]

instance [Euc.MeshAPI] [Laws] : Technique where
  exists_strategy npos fail cost := by
    -- Order: length, mesh, series with fixed amplification,
    -- then phase weights, finally pack size.
    obtain ⟨last, high⟩ := pow_unbounded_of_one_lt 10000 rise_gt
    obtain ⟨a, room⟩ := batch_exists npos fail last
    have shr (i) : Nonempty (Series cost 0 (dirs a i) (dirs a (i + 1))) := by
      have := nonempty_dir a i
      exact Shrink.exists_series (dirs a i) cost
    let shrink i := Classical.choice (shr i)
    obtain ⟨refresh⟩ : Nonempty (Series cost 1 (dirs a last) (dirs a 0)) :=
      Refresh.exists_series a (dirs a last) room cost
    obtain ⟨k, h⟩ := (eventually_all.mpr (step shrink refresh high.le)).exists
    choose move sound using h
    exact ⟨⟨k, last, fun i => dirs a i, starts a, fun i => weight shrink refresh i, move, sound⟩⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo
