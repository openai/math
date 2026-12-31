module

public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock
public import OAI.Analysis.AsymptoticField.ValuationHistory.HistorySpaces
import Mathlib.Order.Interval.Set.Union

/-!
# A common clock (IV, GP)

One late meshing choice, used over the whole slot's life: a sequence
of epoch-time knots. Include repeated times to represent actions.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField Filter
section Axes
variable [Params] [Scale]

/-- Meshing of the unit epoch, at each index.
`epoch i` has knot numbers from 0 to `K i`, continued constantly.

In age zero, the named knots are:
* `arr`    arrival
* `dona`   donation assignment (here and at other repeated times this
            means the knot *before* the action)
* `leave`  departure
* `land`   main landing
* `assign` main assignment
-/
class Calendar where
  K : RepresentativeSequence ℕ
  epoch : ℕ → ℕ → ℝ
  arr : RepresentativeSequence ℕ
  dona : RepresentativeSequence ℕ
  leave : RepresentativeSequence ℕ
  land : RepresentativeSequence ℕ
  assign : RepresentativeSequence ℕ
  epoch_mono i : Monotone (epoch i)
  epoch_zero i : epoch i 0 = 0
  epoch_arr i : epoch i (arr i) = 0.02
  epoch_dona i : epoch i (dona i) = 0.027
  epoch_leave i : epoch i (leave i) = 0.055
  epoch_land i : epoch i (land i) = 0.13
  epoch_assign i : epoch i (assign i) = 0.18
  epoch_terminal i : epoch i (K i) = 1
  epoch_step i j : epoch i j < epoch i (j + 1) ↔
      j < K i ∧ j ≠ dona i ∧ j ≠ leave i ∧ j ≠ assign i
  epoch_width i j :
    epoch i (j + 1) - epoch i j ≤ Real.exp (-(scalePower (Expo.visc * 4) i))

namespace Calendar

section
variable [Calendar]

def Positive (i j : ℕ) : Prop :=
  epoch i j < epoch i (j + 1)

/-- Knot j of year (age) a, in nominal slot time. Years 0 through
`portWidth + 1` are used, with knots from 0 to `K`. -/
def time (i a j : ℕ) : ℝ :=
  Age.R.dnN i a (epoch i j)

def delta (i a j : ℕ) : ℝ := time i a (j + 1) - time i a j

def slice (i a j : ℕ) : Set ℝ := Set.Ico (time i a j) (time i a (j + 1))

end
end Calendar
end Axes

namespace Calendar

open Set Age IV.Age.Clock

section

/-! ## Basic time comparisons -/

variable [Scale] [Params] [Calendar] {i a j : ℕ}

lemma positive_iff :
    Positive i j ↔ j < K i ∧ j ≠ dona i ∧ j ≠ leave i ∧ j ≠ assign i :=
  epoch_step i j

lemma Positive.lt (h : Positive i j) : j < K i :=
  (positive_iff.mp h).1

lemma epoch_eq_next (h : ¬ Positive i j) : epoch i j = epoch i (j + 1) :=
  (epoch_mono _ (Nat.le_succ _)).antisymm (not_lt.mp h)

lemma epoch_final (h : K i ≤ j) : epoch i j = 1 := by
  induction j, h using Nat.le_induction with
  | base => exact epoch_terminal i
  | succ j h ih => exact (epoch_eq_next (fun hp => h.not_gt hp.lt)).symm.trans ih

lemma epoch_nonneg (i j) : 0 ≤ epoch i j :=
  (epoch_zero i).ge.trans (epoch_mono i (Nat.zero_le j))

lemma epoch_le_one (i j) : epoch i j ≤ 1 :=
  (le_total j (K i)).elim
    (fun h => (epoch_mono _ h).trans (epoch_terminal i).le)
    (fun h => (epoch_final h).le)

lemma time_dnN (i a j) : time i a j = R.dnN i a (epoch i j) := rfl

lemma time_mono (i a) : Monotone (time i a) :=
  ((R.good i).dnN_strict a).monotone.comp (epoch_mono i)

lemma time_zero (i j) : time i 0 j = epoch i j := rfl

lemma time_start (i a) : time i a 0 = R.start i a := by
  rw [time_dnN, epoch_zero]
  rfl

lemma time_terminal (i a) : time i a (K i) = R.start i (a + 1) := by
  rw [time_dnN, epoch_terminal]
  exact (start_succ' ..).symm

lemma time_seam (i a) : time i a (K i) = time i (a + 1) 0 :=
  (time_terminal i a).trans (time_start i _).symm

lemma time_succ (i a j) : time i (a + 1) j = R.dn i (time i a j) :=
  dnN_succ ..

lemma time_up_succ (i a j) : R.up i (time i (a + 1) j) = time i a j := by
  rw [time_succ]
  exact (R.good i).up_dn _

lemma start_le_time (i a j) : R.start i a ≤ time i a j :=
  (time_start i a).ge.trans (time_mono i a (Nat.zero_le _))

lemma time_le_start (i a j) : time i a j ≤ R.start i (a + 1) :=
  ((R.good i).dnN_strict a).monotone (epoch_le_one i j)
    |>.trans (start_succ' ..).ge

lemma time_nonneg (i a j) : 0 ≤ time i a j :=
  ((R.good i).start_nonneg a).trans (start_le_time ..)

lemma time_lt_last (i a j) : time i a j < R.last i :=
  (time_le_start ..).trans_lt ((R.good i).start_lt_last _)

lemma one_le_time (ha : 0 < a) (i j) : 1 ≤ time i a j :=
  (start_one _).ge.trans (((R.good i).start_strict.monotone ha).trans (start_le_time ..))

lemma time_life (i a j) : time i a j ∈ R.life i :=
  ⟨time_nonneg .., time_lt_last ..⟩

lemma time_span (i a j k) :
    time i a k - time i a j = (R.factor i a)⁻¹ * (epoch i k - epoch i j) := by
  rw [time_dnN, time_dnN]
  simp only [R.dnN, R.factor, dnN_eq, add_sub_add_left_eq_sub, mul_sub]

lemma delta_nonneg (i a j) : 0 ≤ delta i a j :=
  sub_nonneg.mpr (time_mono i a (Nat.le_succ _))

lemma delta_pos_iff : 0 < delta i a j ↔ Positive i j :=
  sub_pos.trans ((R.good i).dnN_strict a).lt_iff_lt

lemma delta_zero (h : ¬ Positive i j) : delta i a j = 0 :=
  (not_lt.mp (delta_pos_iff.not.mpr h)).antisymm (delta_nonneg ..)

lemma delta_le_epoch (i a j) : delta i a j ≤ epoch i (j + 1) - epoch i j := by
  rw [delta, time_span]
  apply mul_le_of_le_one_left (sub_nonneg.mpr (epoch_mono _ (Nat.le_succ _)))
  exact inv_le_one_of_one_le₀
    (one_le_pow₀ (one_le_pow₀ (one_le_two.trans (R.good i).two_le)))

lemma delta_le (i a j) : delta i a j ≤ Real.exp (-(scalePower (Expo.visc * 4) i)) :=
  (delta_le_epoch ..).trans (epoch_width ..)

lemma time_next (h : ¬ Positive i j) : time i a (j + 1) = time i a j :=
  sub_eq_zero.mp (delta_zero h)

lemma time_step : time i a j < time i a (j + 1) ↔ Positive i j :=
  sub_pos.symm.trans delta_pos_iff

lemma time_compare {b k} (hab : a < b) : time i a j ≤ time i b k :=
  (time_le_start ..).trans
    (((R.good i).start_strict.monotone hab).trans (start_le_time ..))

/-! ## Slices -/

variable {t : ℝ}

lemma slice_nonempty : (slice i a j).Nonempty ↔ Positive i j :=
  nonempty_Ico.trans time_step

lemma slice_positive (h : t ∈ slice i a j) : Positive i j :=
  slice_nonempty.mp ⟨_, h⟩

lemma slice_left (h : Positive i j) : time i a j ∈ slice i a j :=
  ⟨le_rfl, time_step.mpr h⟩

lemma slice_dist (ht : t ∈ slice i a j) :
    |t - time i a j| ≤ Real.exp (-(scalePower (Expo.visc * 4) i)) := by
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact (sub_le_sub_right ht.2.le _).trans (delta_le ..)

lemma slice_window : slice i a j ⊆ R.window i a :=
  Ico_subset_Ico (start_le_time ..) (time_le_start ..)

lemma slice_unique {b k} (hj : t ∈ slice i a j) (hk : t ∈ slice i b k) :
    a = b ∧ j = k := by
  obtain rfl : a = b := (R.good i).unique (slice_window hj) (slice_window hk)
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j k with h | rfl | h
  · exact (hj.2.not_ge ((time_mono i a h).trans hk.1)).elim
  · rfl
  · exact (hk.2.not_ge ((time_mono i a h).trans hj.1)).elim

lemma exists_slice (ht : t ∈ R.window i a) : ∃ j, t ∈ slice i a j := by
  have : t ∈ Ico (time i a 0) (time i a (K i)) := by
    rw [time_start, time_terminal]
    exact ht
  obtain ⟨j, _, ht⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico _ _ this)
  exact ⟨j, ht⟩

lemma exists_year_slice {b} (ht : t ∈ Ico 0 (R.start i b)) :
    ∃ a < b, ∃ j, t ∈ slice i a j := by
  obtain ⟨a, ha⟩ := exists_window _ ht
  exact ⟨_, a.isLt, exists_slice ha⟩

lemma dn_slice :
    R.dn i t ∈ slice i (a + 1) j ↔ t ∈ slice i a j := by
  rw [slice, time_succ, time_succ]
  exact and_congr ((R.good i).dn_strict.le_iff_le) ((R.good i).dn_strict.lt_iff_lt)

lemma up_slice :
    R.up i t ∈ slice i a j ↔ t ∈ slice i (a + 1) j := by
  rw [← dn_slice]
  simp only [R.dn, R.up, (R.good i).dn_up]

lemma dnN_slice :
    R.dnN i a t ∈ slice i a j ↔ t ∈ slice i 0 j := by
  rw [slice, time_dnN, time_dnN]
  exact and_congr (((R.good i).dnN_strict a).le_iff_le) (((R.good i).dnN_strict a).lt_iff_lt)

lemma upN_slice :
    R.upN i a t ∈ slice i 0 j ↔ t ∈ slice i a j := by
  rw [← dnN_slice (a := a)]
  simp only [R.dnN, R.upN, (R.good i).dnN_upN]

lemma slice_le_iff (ht : t ∈ slice i a j) {k} :
    time i a k ≤ t ↔ k ≤ j := by
  refine ⟨fun h => ?_, fun h => (time_mono i a h).trans ht.1⟩
  exact le_of_not_gt (fun hj => ht.2.not_ge ((time_mono i a hj).trans h))

/-- Comparing to a first-year landmark. -/
lemma slice_after (ht : t ∈ slice i a j) {k} :
    time i 0 k ≤ t ↔ 0 < a ∨ k ≤ j := by
  rcases a.eq_zero_or_pos with rfl | h
  · simpa using (slice_le_iff ht (k := k))
  · exact iff_of_true ((time_compare h).trans ht.1) (.inl h)

/-! ## Marker formulas -/

lemma time_origin (i) : time i 0 0 = 0 := epoch_zero i

lemma time_issue (i) : time i 0 (K i) = 1 := epoch_terminal i

lemma not_positive_dona (i) : ¬ Positive i (dona i) := by simp [positive_iff]

lemma not_positive_leave (i) : ¬ Positive i (leave i) := by simp [positive_iff]

lemma not_positive_assign (i) : ¬ Positive i (assign i) := by simp [positive_iff]

lemma time_arr (i) : time i 0 (arr i) = 0.02 := epoch_arr i

lemma time_dona (i) : time i 0 (dona i) = 0.027 := epoch_dona i

lemma time_leave (i) : time i 0 (leave i) = 0.055 := epoch_leave i

lemma time_land (i) : time i 0 (land i) = 0.13 := epoch_land i

lemma time_assign (i) : time i 0 (assign i) = 0.18 := epoch_assign i

lemma time_dona_succ (i) : time i 0 (dona i + 1) = 0.027 :=
  (time_next (not_positive_dona i)).trans (time_dona i)

lemma time_leave_succ (i) : time i 0 (leave i + 1) = 0.055 :=
  (time_next (not_positive_leave i)).trans (time_leave i)

lemma time_assign_succ (i) : time i 0 (assign i + 1) = 0.18 :=
  (time_next (not_positive_assign i)).trans (time_assign i)

lemma arr_pos (i) : 0 < arr i :=
  (time_mono i 0).reflect_lt (by rw [time_origin, time_arr]; norm_num)

lemma arr_lt (i) : arr i < dona i :=
  (time_mono i 0).reflect_lt (by rw [time_arr, time_dona]; norm_num)

lemma dona_lt (i) : dona i + 1 < leave i :=
  (time_mono i 0).reflect_lt (by rw [time_dona_succ, time_leave]; norm_num)

lemma leave_lt (i) : leave i + 1 < land i :=
  (time_mono i 0).reflect_lt (by rw [time_leave_succ, time_land]; norm_num)

lemma land_lt (i) : land i < assign i :=
  (time_mono i 0).reflect_lt (by rw [time_land, time_assign]; norm_num)

lemma assign_lt (i) : assign i + 1 < K i :=
  (time_mono i 0).reflect_lt (by rw [time_assign_succ, time_issue]; norm_num)

lemma marker_order (i) :
    0 < arr i ∧ arr i < dona i ∧ dona i + 1 < leave i ∧ leave i + 1 < land i ∧
      land i < assign i ∧ assign i + 1 < K i :=
  ⟨arr_pos i, arr_lt i, dona_lt i, leave_lt i, land_lt i, assign_lt i⟩

lemma slice_after_arr (ht : t ∈ slice i a j) :
    0.02 ≤ t ↔ 0 < a ∨ arr i ≤ j := by
  rw [← time_arr i]
  exact slice_after ht

lemma slice_after_dona (ht : t ∈ slice i a j) :
    0.027 ≤ t ↔ 0 < a ∨ dona i < j := by
  rw [← time_dona_succ i]
  exact slice_after ht

lemma slice_after_leave (ht : t ∈ slice i a j) :
    0.055 ≤ t ↔ 0 < a ∨ leave i < j := by
  rw [← time_leave_succ i]
  exact slice_after ht

lemma slice_after_land (ht : t ∈ slice i a j) :
    0.13 ≤ t ↔ 0 < a ∨ land i ≤ j := by
  rw [← time_land i]
  exact slice_after ht

lemma slice_after_assign (ht : t ∈ slice i a j) :
    0.18 ≤ t ↔ 0 < a ∨ assign i < j := by
  rw [← time_assign_succ i]
  exact slice_after ht

end

/-!
## Reserving late fine meshes

A single mesh can meet arbitrary demands on widths, exact knots,
and oscillation of fixed exogenous histories.
-/

open Topology

section Cuts

variable {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {ε : ℝ}

/-- Finite cuts for small right and left oscillations. If the interval
`(a, b]` meets no cut and a is in the given compact, oscillation
between its endpoints is small. -/
theorem exists_finite_cuts (hε : 0 < ε)
    (hr : ∀ x, ∃ v, Tendsto f (𝓝[≥] x) (𝓝 v))
    (hl : ∀ x, ∃ v, Tendsto f (𝓝[<] x) (𝓝 v))
    {s : Set ℝ} (hs : IsCompact s) :
    ∃ c : Finset ℝ, ∀ a ∈ s, ∀ b ≥ a,
      (∀ x ∈ c, a < x → b < x) → dist (f b) (f a) < ε := by
  choose w hw using hr
  choose v hv using hl
  choose hi hhi right using fun x => (nhdsGE_basis_Ico x).mem_iff.mp
    ((hw x) (Metric.ball_mem_nhds (w x) (half_pos hε)))
  choose lo hlo left using fun x => (nhdsLT_basis_Ico x).mem_iff.mp
    ((hv x) (Metric.ball_mem_nhds (v x) (half_pos hε)))
  obtain ⟨c, -, cover⟩ := hs.elim_nhds_subcover _ (fun x _ => Ico_mem_nhds (hlo x) (hhi x))
  refine ⟨c ∪ c.image hi, fun a ha b hb clean => ?_⟩
  obtain ⟨x, hx, ax⟩ := mem_iUnion₂.mp (cover ha)
  have small {p} (hb : f b ∈ Metric.ball p (ε/2)) (ha : f a ∈ Metric.ball p (ε/2)) :
      dist (f b) (f a) < ε :=
    (dist_triangle_right _ _ p).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hb) (Metric.mem_ball.mp ha)).trans_eq (add_halves ε))
  rcases lt_or_ge a x with lt | ge
  · have bx := clean x (Finset.mem_union_left _ hx) lt
    exact small (left x ⟨ax.1.trans hb, bx⟩) (left x ⟨ax.1, lt⟩)
  · have bx := clean (hi x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)) ax.2
    exact small (right x ⟨ge.trans hb, bx⟩) (right x ⟨ge, ax.2⟩)

private theorem width_cuts (hε : 0 < ε) :
    ∃ c : Finset ℝ, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b,
      (∀ x ∈ c, a < x → b ≤ x) → b - a ≤ ε := by
  obtain ⟨c, hc⟩ := exists_finite_cuts (f := id) hε
    (fun x => ⟨_, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩)
    (fun x => ⟨_, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩)
    (s := Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨c, fun a ha b clean => sub_le_iff_le_add.mpr (le_of_not_gt fun lt => ?_)⟩
  have h := hc a ha _ (le_add_of_nonneg_left hε.le)
    (fun x hx ax => lt.trans_le (clean x hx ax))
  simp [abs_of_pos hε] at h

end Cuts

section
variable [Params] [Scale]

/-- Request arbitrary finite knot times for the mesh — no slice
span may straddle any requested time. Used to meet constraints
simultaneously when choosing the mesh. -/
def fine : Filter Calendar :=
  ⨅ c : ℕ → Finset ℝ, principal { _C | ∀ i j, ∀ x ∈ c i, epoch i j < x → epoch i (j + 1) ≤ x }

theorem fine_epoch (c : ℕ → Finset ℝ) :
    ∀ᶠ _C : Calendar in fine, ∀ i j, ∀ x ∈ c i, epoch i j < x → epoch i (j + 1) ≤ x :=
  le_principal_iff.mp (iInf_le _ c)

theorem fine_cut (c : ℕ → Finset ℝ) :
    ∀ᶠ _C : Calendar in fine, ∀ i, ∀ a ≤ Expo.portWidth + 1, ∀ j, ∀ x ∈ c i,
      time i a j < x → time i a (j + 1) ≤ x := by
  let req i := (Finset.range (Expo.portWidth + 2)).biUnion fun a => (c i).image (R.upN i a)
  filter_upwards [fine_epoch req] with C h i a ha j x hx
  have hr : R.upN i a x ∈ req i := Finset.mem_biUnion.mpr
    ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le ha), Finset.mem_image_of_mem _ hx⟩
  rw [time_dnN, time_dnN, ← (R.good i).dnN_upN a x,
    ((R.good i).dnN_strict a).lt_iff_lt, ((R.good i).dnN_strict a).le_iff_le]
  exact h _ _ _ hr

theorem fine_delta {δ : ℕ → ℝ} (h : ∀ i, 0 < δ i) :
    ∀ᶠ _C : Calendar in fine, ∀ i a j, delta i a j ≤ δ i := by
  choose c hc using fun i => width_cuts (h i)
  filter_upwards [fine_epoch c] with C cut i a j
  exact (delta_le_epoch ..).trans
    (hc i _ ⟨epoch_nonneg .., epoch_le_one ..⟩ _ (cut i j))

/-- Private data can be made quiet on each slice when
choosing the calendar. No rate required. -/
theorem fine_osc {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)]
    {f : ∀ i, ℝ → X i} (hf : ∀ i, IsCad (f i))
    {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i) :
    ∀ᶠ _C : Calendar in fine, ∀ i, ∀ a ≤ Expo.portWidth + 1, ∀ j,
      ∀ t ∈ slice i a j, dist (f i t) (f i (time i a j)) < ε i := by
  choose c hc using fun i => exists_finite_cuts (hε i)
    (fun x => ⟨_, (hf i).right x⟩) (hf i).left
    (s := Icc 0 (R.last i)) isCompact_Icc
  filter_upwards [fine_cut c] with C cut i a ha j t ht
  exact hc i _ (Ico_subset_Icc_self (time_life ..)) _ ht.1
    (fun x hx lt => ht.2.trans_le (cut i a ha j x hx lt))

end

/-!
### Feasibility

It suffices to build a calendar meeting an arbitrary list of knot
requests. Year-time requests reduce to epoch-time requests by
inverse clock change. For the epoch we enumerate a finite set of
times, duplicating each action knot.
-/

private theorem enumerate {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty) :
    ∃ (n : ℕ) (k : ℕ → α), (∀ i j, k i < k j ↔ i < n ∧ i < j) ∧
      (∀ i, k i ∈ s) ∧ ∀ x ∈ s, ∃ i ≤ n, k i = x := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
  refine ⟨n, fun i => s.orderEmbOfFin hn ⟨min i n, by omega⟩,
    fun i j => ?_, fun _ => s.orderEmbOfFin_mem .., fun x hx => ?_⟩
  · rw [OrderEmbedding.lt_iff_lt, Fin.mk_lt_mk]
    omega
  · obtain ⟨⟨i, hi⟩, hi'⟩ := (show x ∈ range (s.orderEmbOfFin hn) from by
      rwa [Finset.range_orderEmbOfFin])
    refine ⟨i, by omega, ?_⟩
    simpa [min_eq_left (show i ≤ n by omega)] using hi'

private abbrev Tag := Lex (ℝ × Bool)

private structure Sheet (s d : Finset ℝ) where
  n : ℕ
  k : ℕ → ℝ
  pos : ℝ → ℕ
  mono : Monotone k
  mem i : k i ∈ s
  pos_le : ∀ x ∈ s, pos x ≤ n
  at_pos : ∀ x ∈ s, k (pos x) = x
  step i : k i < k (i + 1) ↔ i < n ∧ ∀ x ∈ d, i ≠ pos x

private theorem sheet {s d : Finset ℝ} (hs : s.Nonempty) (hd : d ⊆ s) :
    Nonempty (Sheet s d) := by
  let pool : Finset Tag :=
    s.image (fun x => toLex (x, false)) ∪ d.image (fun x => toLex (x, true))
  obtain ⟨n, z, strict, hz, cover⟩ :=
    enumerate (s := pool) (Finset.Nonempty.mono (Finset.subset_union_left) (hs.image _))
  let k i := (ofLex (z i)).1
  choose! pos hpos beg using fun x (hx : x ∈ s) => cover (toLex (x, false))
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have pre {i j} (h : k i < k j) := (strict i j).mp (Prod.Lex.lt_iff.mpr (.inl h))
  have spec i : k i ∈ s ∧ ((ofLex (z i)).2 = true → k i ∈ d) := by
    unfold k
    rcases Finset.mem_union.mp (hz i) with h | h <;>
      obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp h <;> rw [← eq]
    · exact ⟨hx, by simp⟩
    · exact ⟨hd hx, fun _ => hx⟩
  have val x (hx : x ∈ s) : k (pos x) = x := by simp [k, beg x hx]
  refine ⟨⟨n, k, pos, fun _ _ ij => le_of_not_gt fun lt => ij.not_gt (pre lt).2,
    fun i => (spec i).1, hpos, val, fun i => ?_⟩⟩
  constructor
  · intro lt
    refine ⟨(pre lt).1, ?_⟩
    rintro x hx rfl
    obtain ⟨j, _, hj⟩ := cover (toLex (x, true))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have before : pos x < j := ((strict ..).mp (by
      rw [beg x (hd hx), hj, Prod.Lex.lt_iff]
      exact .inr ⟨rfl, Bool.lt_iff.mpr ⟨rfl, rfl⟩⟩)).2
    have eq : k j = k (pos x) := by rw [val x (hd hx)]; simp [k, hj]
    exact (pre (eq.trans_lt lt)).2.not_ge before
  · rintro ⟨hi, avoid⟩
    rcases Prod.Lex.lt_iff.mp ((strict ..).mpr ⟨hi, Nat.lt_succ_self i⟩)
      with lt | ⟨eq, lt⟩
    · exact lt
    exfalso
    obtain ⟨left, right⟩ := Bool.lt_iff.mp lt
    have dupe : k i ∈ d := (show k i = k (i + 1) from eq) ▸ (spec _).2 right
    have tie : z i = z (pos (k i)) := by
      rw [beg _ (hd dupe)]
      exact ofLex.injective (Prod.ext rfl left)
    apply avoid _ dupe
    rcases lt_trichotomy i (pos (k i)) with h | h | h
    · exact (tie.not_lt ((strict ..).mpr ⟨hi, h⟩)).elim
    · exact h
    · exact (tie.symm.not_lt ((strict ..).mpr ⟨h.trans hi, h⟩)).elim

variable [Params] [Scale]

private theorem year (c : ℕ → Finset ℝ) :
    ∃ _C : Calendar, ∀ i j, ∀ x ∈ c i, epoch i j < x → epoch i (j + 1) ≤ x := by
  choose w hw using fun i => width_cuts (Real.exp_pos (-(scalePower (Expo.visc * 4) i)))
  let d : Finset ℝ := {0.027, 0.055, 0.18}
  let m : Finset ℝ := {0, 0.02, 0.13, 1} ∪ d
  have ok : ∀ x ∈ m, x ∈ Icc 0 1 := by norm_num [m, d]
  let s i := m ∪ ((c i ∪ w i).filter (· ∈ Icc (0 : ℝ) 1))
  have msub i : m ⊆ s i := Finset.subset_union_left
  have dsub : d ⊆ m := Finset.subset_union_right
  obtain ⟨start, finish, a, d', l, b, g⟩ :
      0 ∈ m ∧ 1 ∈ m ∧ 0.02 ∈ m ∧ 0.027 ∈ m ∧ 0.055 ∈ m ∧ 0.13 ∈ m ∧ 0.18 ∈ m := by
    simp only [m, d, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      and_self]
  have exists_sheet i := sheet ((show m.Nonempty from ⟨0, start⟩).mono (msub i))
    (dsub.trans (msub i))
  let p i := (exists_sheet i).some
  have mark i x (h : x ∈ m) := (p i).at_pos x (msub i h)
  have unit i j : (p i).k j ∈ Icc 0 1 := by
    rcases Finset.mem_union.mp ((p i).mem j) with h | h
    · exact ok _ h
    · exact (Finset.mem_filter.mp h).2
  have zero i : (p i).k 0 = 0 := le_antisymm
    (((p i).mono (Nat.zero_le _)).trans (mark i _ start).le)
    (unit i _).1
  have one i : (p i).k (p i).n = 1 :=
    le_antisymm (unit i _).2
      ((mark i _ finish).ge.trans ((p i).mono ((p i).pos_le 1 (msub i finish))))
  have cut i j x (hx : x ∈ c i ∪ w i) (lt : (p i).k j < x) : (p i).k (j + 1) ≤ x := by
    refine le_of_not_gt fun lt' => ?_
    have h : x ∈ s i := Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hx, (unit i j).1.trans lt.le, lt'.le.trans (unit i _).2⟩)
    rw [← (p i).at_pos x h] at lt lt'
    exact ((p i).mono.reflect_lt lt').not_ge ((p i).mono.reflect_lt lt)
  let C : Calendar := {
    K := fun i => (p i).n
    epoch := fun i => (p i).k
    arr := fun i => (p i).pos 0.02
    dona := fun i => (p i).pos 0.027
    leave := fun i => (p i).pos 0.055
    land := fun i => (p i).pos 0.13
    assign := fun i => (p i).pos 0.18
    epoch_mono i := (p i).mono
    epoch_zero := zero
    epoch_arr i := mark i _ a
    epoch_dona i := mark i _ d'
    epoch_leave i := mark i _ l
    epoch_land i := mark i _ b
    epoch_assign i := mark i _ g
    epoch_terminal := one
    epoch_step i j := by rw [(p i).step]; simp [d]
    epoch_width i j := hw i _ (unit i j) _ (fun x hx => cut i j x (Finset.mem_union_right _ hx)) }
  exact ⟨C, fun i j x hx => cut i j x (Finset.mem_union_left _ hx)⟩

instance : fine.NeBot := by
  refine Filter.iInf_neBot_of_directed' ?_ (fun c => principal_neBot_iff.mpr ?_)
  · intro c d
    exact ⟨fun i => c i ∪ d i,
      principal_mono.mpr fun _ h i j x hx => h i j x (Finset.mem_union_left _ hx),
      principal_mono.mpr fun _ h i j x hx => h i j x (Finset.mem_union_right _ hx)⟩
  exact year c

end Calendar
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
