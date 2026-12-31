module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Defs
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith

/-!
# Indexing the legs

Arithmetic of the variable-length schedule in `Defs`. A block within a leg is
indexed by j starting at zero; J+j is its dyadic level.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

/-! ## Within one leg -/

namespace Legs

/-- Number of steps in a block at level k. -/
def steps (k : ℕ) : ℕ := 7 * 8 ^ k

theorem steps_pos (k : ℕ) : 0 < steps k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

/-- Number of steps before block j. -/
def count (J j : ℕ) : ℕ := 8 ^ (J + j) - 8 ^ J

@[simp] theorem count_zero (J : ℕ) : count J 0 = 0 := Nat.sub_self _

theorem count_add (J j : ℕ) : 8 ^ J + count J j = 8 ^ (J + j) :=
  Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

theorem count_succ (J j : ℕ) : count J (j + 1) = count J j + steps (J + j) := by
  apply Nat.add_left_cancel (n := 8 ^ J)
  rw [count_add, ← Nat.add_assoc (8 ^ J), count_add, ← Nat.add_assoc J, Nat.pow_succ, steps]
  omega

theorem count_strictMono (J : ℕ) : StrictMono (count J) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [count_succ]
  exact Nat.lt_add_of_pos_right (steps_pos _)

/-- The block containing step i. -/
def index (J i : ℕ) : ℕ := Nat.log 8 (8 ^ J + i) - J

theorem add_index (J i : ℕ) : J + index J i = Nat.log 8 (8 ^ J + i) :=
  Nat.add_sub_of_le (Nat.le_log_of_pow_le (by decide) (Nat.le_add_right ..))

theorem index_lt {J i n : ℕ} : index J i < n ↔ i < count J n := by
  rw [← add_lt_add_iff_left J, add_index, Nat.log_lt_iff_lt_pow (by decide) (by positivity),
    ← count_add, Nat.add_lt_add_iff_left]

theorem le_index {J i n : ℕ} : n ≤ index J i ↔ count J n ≤ i :=
  le_iff_le_iff_lt_iff_lt.mpr index_lt

theorem index_le {J i n : ℕ} (h : i ≤ count J n) : index J i ≤ n :=
  Nat.le_of_lt_succ <| index_lt.mpr (lt_of_le_of_lt h (count_strictMono J (Nat.lt_succ_self _)))

theorem index_count_add {J j m : ℕ} (h : m < steps (J + j)) :
    index J (count J j + m) = j := by
  refine le_antisymm (Nat.le_of_lt_succ <| index_lt.mpr ?_) (le_index.mpr (Nat.le_add_right ..))
  rw [count_succ]
  exact Nat.add_lt_add_left h _

/-- Step index local to the block. -/
def gap (J i : ℕ) : ℕ := i - count J (index J i)

theorem count_add_gap (J i : ℕ) : count J (index J i) + gap J i = i :=
  Nat.add_sub_of_le (le_index.mp le_rfl)

theorem gap_lt (J i : ℕ) : gap J i < steps (J + index J i) := by
  rw [← add_lt_add_iff_left (count J (index J i)), count_add_gap, ← count_succ]
  exact index_lt.mp (Nat.lt_succ_self _)

section Flat

variable {X : Sort*}

/-- Flatten block-indexed data. The entry at a boundary is read in the new block. -/
def flat (J : ℕ) (f : ℕ → ℕ → X) (i : ℕ) : X :=
  f (index J i) (gap J i)

variable (J : ℕ) (f : ℕ → ℕ → X)

theorem flat_count_add {j m : ℕ} (h : m < steps (J + j)) :
    flat J f (count J j + m) = f j m := by
  unfold flat gap
  rw [index_count_add h, Nat.add_sub_cancel_left]

theorem flat_count (j : ℕ) : flat J f (count J j) = f j 0 :=
  flat_count_add J f (steps_pos (J + j))

theorem flat_zero : flat J f 0 = f 0 0 :=
  (congrArg (flat J f) (count_zero J).symm).trans (flat_count J f 0)

theorem flat_succ {n i : ℕ}
    (h : ∀ j < n, f j (steps (J + j)) = f (j + 1) 0)
    (hi : i < count J n) :
    flat J f (i + 1) = f (index J i) (gap J i + 1) := by
  have hsum : i + 1 = count J (index J i) + (gap J i + 1) :=
    congrArg (· + 1) (count_add_gap J i).symm
  rw [hsum]
  rcases (gap_lt J i).succ_le.lt_or_eq with hlt | heq
  · exact flat_count_add J f hlt
  · change gap J i + 1 = _ at heq
    rw [heq, ← count_succ, flat_count, h _ (index_lt.mpr hi)]

end Flat

end Legs

/-! ## Between legs -/

namespace Layout

open Legs

/-- Number of blocks in the leg on side b. -/
def len (l : Layout) (b : Bool) : ℕ := l.K - l.J b

theorem span_count (l : Layout) (b : Bool) : l.span b = count (l.J b) (l.len b) := by
  unfold span len
  rcases le_total (l.J b) l.K with h | h
  · unfold count
    rw [Nat.add_sub_of_le h]
  · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by decide) h),
      Nat.sub_eq_zero_of_le h, count_zero]

theorem span_pos {l : Layout} {b : Bool} : 0 < l.span b ↔ l.J b < l.K :=
  tsub_pos_iff_lt.trans (Nat.pow_lt_pow_iff_right (by decide))

theorem span_le (l : Layout) (b : Bool) : l.span b ≤ 8 ^ l.K := Nat.sub_le ..

theorem total_le (l : Layout) : l.total ≤ 2 * 8 ^ l.K := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (l.span_le _) (l.span_le _)

theorem offset_lt {l : Layout} {i : ℕ} (h : i < l.total) :
    l.offset i < l.span (l.side i) := by
  unfold offset side
  by_cases ht : i < l.span true
  · rw [decide_eq_true ht, ite_eq_left rfl]
    exact ht
  · rw [decide_eq_false ht, ite_eq_right Bool.false_ne_true]
    unfold total at h ⊢
    omega

theorem level_eq (l : Layout) (i : ℕ) :
    l.level i = l.J (l.side i) + index (l.J (l.side i)) (l.offset i) :=
  (add_index ..).symm

theorem le_level (l : Layout) (i : ℕ) : l.J (l.side i) ≤ l.level i := by
  rw [level_eq]
  exact Nat.le_add_right ..

theorem level_lt {l : Layout} {i : ℕ} (h : i < l.total) : l.level i < l.K := by
  have ho := offset_lt h
  unfold level
  exact Nat.log_lt_of_lt_pow (by positivity) (Nat.lt_sub_iff_add_lt'.mp ho)

/-- At least half of 8^K steps are available at level K−1,
even counting just the outbound leg. -/
theorem many_last {l : Layout} (h : l.J true < l.K) :
    ∃ s : Finset ℕ, 8 ^ l.K ≤ 2 * s.card ∧ s ⊆ Finset.range l.total ∧
      ∀ i ∈ s, l.side i = true ∧ l.level i = l.K - 1 := by
  let n := l.K - 1 - l.J true
  have hn : l.J true + n = l.K - 1 := Nat.add_sub_of_le (by omega)
  have hK : l.K - 1 + 1 = l.K := Nat.sub_add_cancel (by omega)
  have hs : l.span true = count (l.J true) (n + 1) := by
    unfold span count
    rw [← Nat.add_assoc, hn, hK]
  refine ⟨Finset.Ico (count (l.J true) n) (l.span true), ?_, ?_, ?_⟩
  · rw [Nat.card_Ico, hs, count_succ, Nat.add_sub_cancel_left, hn, steps]
    conv_lhs => rw [← hK, Nat.pow_succ]
    omega
  · exact fun i hi => Finset.mem_range.mpr <|
      lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (Nat.le_add_right _ _)
  · intro i hi
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
    have ht : l.side i = true := decide_eq_true hr
    rw [hs] at hr
    have hj : index (l.J true) i = n :=
      le_antisymm (Nat.le_of_lt_succ (index_lt.mpr hr)) (le_index.mpr hl)
    refine ⟨ht, ?_⟩
    rw [level_eq, offset, ht, ite_eq_left rfl, hj, hn]

/-! ## Joining marks -/

/-- Like `offset` for the mark, not the step. -/
def frame (l : Layout) (i : ℕ) : ℕ :=
  if l.side i then i else l.total - i

theorem frame_le (l : Layout) (i : ℕ) : l.frame i ≤ l.span (l.side i) := by
  unfold frame side
  by_cases ht : i < l.span true
  · rw [decide_eq_true ht, ite_eq_left rfl]
    exact Nat.le_of_lt ht
  · rw [decide_eq_false ht, ite_eq_right Bool.false_ne_true]
    unfold total
    omega

variable {X : Sort*}

/-- Join paths into a single one in chronological order. -/
def join (l : Layout) (f : Bool → ℕ → X) (i : ℕ) : X :=
  f (l.side i) (l.frame i)

variable {l : Layout} {f : Bool → ℕ → X}

theorem join_in {i : ℕ} (hi : l.span true ≤ i) :
    l.join f i = f false (l.total - i) := by
  unfold join frame side
  rw [decide_eq_false (Nat.not_lt.mpr hi), ite_eq_right Bool.false_ne_true]

theorem join_total (l : Layout) (f : Bool → ℕ → X) :
    l.join f l.total = f false 0 := by
  rw [join_in (i := l.total) (Nat.le_add_right ..), Nat.sub_self]

variable (hc : f true (l.span true) = f false (l.span false))
include hc

theorem join_out {i : ℕ} (hi : i ≤ l.span true) :
    l.join f i = f true i := by
  rcases hi.lt_or_eq with ht | rfl
  · unfold join frame side
    rw [decide_eq_true ht, ite_eq_left rfl]
  · rw [join_in le_rfl, total, Nat.add_sub_cancel_left, hc]

/-- Reading both ends of a step from a joined path. -/
theorem join_step {i : ℕ} (hi : i < l.total) :
    (if l.side i then l.join f i else l.join f (i + 1)) = f (l.side i) (l.offset i) ∧
    (if l.side i then l.join f (i + 1) else l.join f i) = f (l.side i) (l.offset i + 1) := by
  unfold offset side
  rcases lt_or_ge i (l.span true) with ht | ht
  · rw [decide_eq_true ht, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    exact ⟨join_out hc (Nat.le_of_lt ht), join_out hc ht⟩
  · simp only [decide_eq_false (not_lt.mpr ht), Bool.false_eq_true, ↓reduceIte]
    rw [join_in (Nat.le_succ_of_le ht), join_in ht]
    have e : l.total - 1 - i = l.total - (i + 1) := by omega
    rw [e]
    exact ⟨rfl, congrArg _ (by omega)⟩

end Layout

/-! ## Weights -/

open Filter
open scoped Topology

theorem dy_pos (j : ℕ) : 0 < dy j := pow_pos (by norm_num) _

theorem dy_antitone : Antitone dy :=
  pow_right_strictAnti₀ (by norm_num) (by norm_num) |>.antitone

@[simp] theorem dy_zero : dy 0 = 1 := pow_zero _

theorem dy_le_one (j : ℕ) : dy j ≤ 1 :=
  (dy_antitone (Nat.zero_le j)).trans_eq dy_zero

theorem tendsto_dy : Tendsto dy atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dy_add (i j : ℕ) : dy (i + j) = dy i * dy j := pow_add ..

theorem dy_succ (j : ℕ) : dy (j + 1) = dy j / 2 := by
  unfold dy
  rw [pow_succ, mul_one_div]

theorem dy_inv (j : ℕ) : (dy j)⁻¹ = 2 ^ j := by
  rw [dy, one_div, inv_pow, inv_inv]

theorem dy_cube (j : ℕ) : dy j ^ 3 = (8 ^ j)⁻¹ := by
  rw [← inv_inj, ← inv_pow, dy_inv, inv_inv, pow_right_comm]
  norm_num

theorem dy_sum (J n : ℕ) : ∑ j ∈ Finset.range n, dy (J + j) < 2 * dy J := by
  have h : ∑ j ∈ Finset.range n, dy (J + j) = 2 * (dy J - dy (J + n)) := by
    induction n with
    | zero => rw [Finset.sum_range_zero, Nat.add_zero, sub_self, mul_zero]
    | succ n ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, dy_succ]; ring
  rw [h]
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (dy_pos _)) (by norm_num)

theorem dy_sum_mul {A : ℝ} (ha : 0 ≤ A) (J n : ℕ) :
    ∑ j ∈ Finset.range n, A * dy (J + j) ≤ 2 * A * dy J := by
  rw [← Finset.mul_sum, mul_comm 2 A, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dy_sum J n).le ha

theorem Legs.steps_dy_cube (k : ℕ) : (steps k : ℝ) * dy k ^ 3 = 7 := by
  rw [steps, dy_cube, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  exact mul_inv_cancel_right₀ (by positivity) _

theorem Tour.radius_pos (K : ℕ) : 0 < Tour.radius K := pow_pos (dy_pos _) _

theorem Tour.radius_inv (K : ℕ) : (Tour.radius K)⁻¹ = 4096 ^ K := by
  rw [Tour.radius, ← inv_pow, dy_inv, pow_right_comm]
  norm_num

/-!
## Parallel computation of the schedule

We use it with fixed first scales J, variable last scale K. K of polynomial
size is supplied.
-/

open OAI.MathematicalPhysics.NewtonianGravity.NC

variable {α : Type} {C : Ctx α}

theorem runsR_dy {j : α → ℕ} (hj : Runs .nc C j) (sj : C.Poly j) :
    RunsR .nc C (fun a => dy (j a)) := by
  unfold dy; nc

namespace Layout

variable (J : Bool → ℕ) {K : α → ℕ} (hK : Runs .nc C K) (sK : C.Poly K)
include hK sK

theorem runs_span (b : Bool) :
    Runs .nc C (fun a => (mk J (K a)).span b) := by
  dsimp [span]; nc

theorem runs_total :
    Runs .nc C (fun a => (mk J (K a)).total) := by
  exact (runs_span J hK sK true).add (runs_span J hK sK false)

variable {i : α → ℕ} (hi : Runs .nc C i)
include hi

theorem runs_side :
    Runs .nc C (fun a => (mk J (K a)).side (i a)) := by
  unfold side; nc [runs_span J hK sK true]

theorem runs_offset :
    Runs .nc C (fun a => (mk J (K a)).offset (i a)) := by
  unfold offset; nc [runs_side J hK sK hi, runs_total J hK sK]

theorem runs_frame :
    Runs .nc C (fun a => (mk J (K a)).frame (i a)) := by
  unfold frame; nc [runs_side J hK sK hi, runs_total J hK sK]

theorem runs_level :
    Runs .nc C (fun a => (mk J (K a)).level (i a)) := by
  exact (Runs.const 8).log (((runs_side J hK sK hi).finite (fun b => 8 ^ J b)).add
    (runs_offset J hK sK hi))

end Layout

namespace Legs

theorem runs_steps {k : α → ℕ} (hk : Runs .nc C k) (sk : C.Poly k) :
    Runs .nc C (fun a => steps (k a)) := by
  unfold steps; nc

theorem runs_index (J : ℕ) {i : α → ℕ} (hi : Runs .nc C i) :
    Runs .nc C (fun a => index J (i a)) := by
  unfold index; nc

theorem runs_gap (J : ℕ) {i : α → ℕ} (hi : Runs .nc C i) :
    Runs .nc C (fun a => gap J (i a)) := by
  simp only [gap, count, add_index]
  nc
  exact ((Runs.const (8 ^ J)).add hi).polySize.mono (.of_forall fun _ =>
    (Nat.log_le_clog ..).trans (clog_le_size ..))

end Legs

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
