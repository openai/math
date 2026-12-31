module

public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule
public import OAI.Analysis.AsymptoticField.Hyperfinite.TimelineDefs
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums

/-!
# Leg slots of a normalized symmetry schedule

Use `obtain ⟨l⟩ := Sig.slots s`. A Timeline with labels pair index and
first/second leg. This interface allows manipulating one segment
at a time, facilitating gluing/playback with near-internality.
Time stamp formulas match `Sig.Replays`.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section
namespace Signature.Sig

open Hyper Set

section

variable [Scale]

/-- Legs partition the closed unit interval. First=false; second=true. -/
public structure Slots (s : Schedule) where
  T : Timeline
  poly : T.n.Poly
  cost : ‖T.n.colNat‖ ≤ ‖s.n‖
  pair : Hyper ℕ → 𝓡
  side : Hyper ℕ → Bool
  ni_pair : NearlyInternalOn pair (Iio T.n)
  ni_side : NearlyInternalOn side (Iio T.n)
  start : T.start = 0
  stop : T.stop = 1
  norm {j} : j < T.n → ‖T.dur j‖ = ‖s.n‖⁻¹
  mem {j} : j < T.n → pair j ∈ s.idx
  first : pair 0 = 0 ∧ side 0 = false
  last {j} : j + 1 = T.n → pair j = s.n - 1 ∧ side j = false
  follows {j} : j + 1 < T.n →
    (side j = false ∧ side (j + 1) = true ∧ pair (j + 1) = pair j) ∨
    (side j = true ∧ side (j + 1) = false ∧ pair (j + 1) = pair j + 1)
  leg1 {j} : j < T.n → side j = false → ∀ u,
    T.stamp j u = s.t (pair j) + u * s.L⁻¹
  leg2 {j} : j < T.n → side j = true → pair j ≠ s.n - 1 ∧ ∀ u,
    T.stamp j u = s.t (pair j) + s.L⁻¹ + u * (s.w (pair j) * s.L⁻¹)
  has1 : ∀ i ∈ s.idx, ∃ j, j < T.n ∧ pair j = i ∧ side j = false
  has2 : ∀ i ∈ s.idx, i ≠ s.n - 1 → ∃ j, j < T.n ∧ pair j = i ∧ side j = true

end

/-!
## Partition into alternating legs

We construct `Slots`. Lift the last pair index to `N : Hyper ℕ`. Use
timeline length `2*N+1`, with Euclidean division by two to index the
appropriate pair. The final (`2*N+1`st, zero-based) leg would be empty;
our formula for the times at the left edges of legs thus includes
the very last endpoint too.
-/

def len (N : Hyper ℕ) := 2 * N + 1
def q (j : Hyper ℕ) := j / 2
def side (j : Hyper ℕ) := decide (2 * q j < j)

theorem q_double (i : Hyper ℕ) : q (2 * i) = i := by unfold q; transfer k; omega
theorem q_next (i : Hyper ℕ) : q (2 * i + 1) = i := by unfold q; transfer k; omega

@[local simp] theorem side_double (i : Hyper ℕ) : side (2 * i) = false := by simp [side, q_double]
@[local simp] theorem side_next (i : Hyper ℕ) : side (2 * i + 1) = true := by
  simp only [side, q_next, decide_eq_true_eq]
  transfer k; omega

theorem legs (j : Hyper ℕ) : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := by
  refine ⟨q j, ?_⟩
  unfold q; transfer k; omega

theorem ni_q {S} : NearlyInternalOn q S := by
  unfold q
  ni_hyper

theorem ni_side {S} : NearlyInternalOn side S := by
  unfold side
  apply NearlyInternalOn.ni_decide
  exact NearlyInternalOn.cut_lt (by unfold q; ni_hyper) .id

variable {N i j : Hyper ℕ}

theorem q_le (hj : j ≤ len N) : q j ≤ N := by
  unfold q; unfold len at hj; transfer k [hj]; omega

theorem next_lt : 2 * i + 1 < len N ↔ i < N := by unfold len; transfer k; omega

theorem hop (i : Hyper ℕ) : 2 * i + 1 + 1 = 2 * (i + 1) := by transfer k; omega

variable [Scale]

def pair (j : Hyper ℕ) := (q j).colNat

structure Last (s : Schedule) (N : Hyper ℕ) : Prop where
  poly : N.Poly
  eq : N.colNat = s.n - 1

variable {s : Schedule} (h : Last s N)

def t (s : Schedule) (j : Hyper ℕ) :=
  s.t (pair j) + if side j then s.L⁻¹ else 0

@[local simp] theorem pair_eq (i : Hyper ℕ) : pair (2 * i) = i.colNat := by rw [pair, q_double]
@[local simp] theorem pair_next (i : Hyper ℕ) : pair (2 * i + 1) = i.colNat := by rw [pair, q_next]
@[local simp] theorem t_eq (i : Hyper ℕ) : t s (2 * i) = s.t i.colNat := by simp [t]
@[local simp] theorem t_next (i : Hyper ℕ) : t s (2 * i + 1) = s.t i.colNat + s.L⁻¹ := by simp [t]

namespace Last
include h

theorem mem (hi : i ≤ N) : i.colNat ∈ s.idx :=
  ⟨(h.poly.mono hi).colNat_mem, (h.poly.mono hi).colNat_nonneg,
    (h.poly.colNat_mono hi).trans h.eq.le⟩

theorem ne (hi : i < N) : i.colNat ≠ s.n - 1 :=
  (lt_of_lt_of_eq (h.poly.colNat_strictMono hi) h.eq).ne

theorem surj {x} (hx : x ∈ s.idx) : ∃ i : Hyper ℕ, i ≤ N ∧ i.colNat = x := by
  obtain ⟨i, hi, rfl⟩ := exists_colNat hx.1 hx.2.1
  refine ⟨i, le_of_not_gt fun h' => ?_, rfl⟩
  exact (hi.colNat_strictMono h').not_ge (hx.2.2.trans h.eq.ge)

theorem ni_pair : NearlyInternalOn pair (Iic (len N)) :=
  NearlyInternalOn.colNat ni_q fun _ hj => h.poly.mono (q_le hj)

theorem ni_t : NearlyInternalOn (t s) (Iic (len N)) := by
  have hm : MapsTo pair (Iic (len N)) (irange 0 s.n) := by
    intro j hj
    obtain ⟨hi, h₁, h₂⟩ := h.mem (q_le hj)
    exact ⟨hi, h₁, h₂.trans (sub_le_self _ zero_le_one)⟩
  refine (s.ni_t.comp h.ni_pair hm).add ?_
  exact (show NearlyInternal
    (fun b : Bool => if b then s.L⁻¹ else 0) from ni_discrete .mv _).comp ni_side
    (mapsTo_univ _ _)

theorem col_succ (hi : i < N) : (i + 1).colNat = i.colNat + 1 :=
  (h.poly.mono hi.le).colNat_succ

theorem incr (hi : i < N) : t s (2 * i + 1 + 1) = t s (2 * i + 1) + s.w i.colNat * s.L⁻¹ := by
  rw [hop, t_eq, h.col_succ hi, s.t_step _ (h.mem hi.le), t_next]

theorem one_le (hi : i < N) : 1 ≤ s.w i.colNat :=
  s.w_ge _ (h.mem hi.le) (h.ne hi)

def line (h : Last s N) : Timeline where
  n := len N
  t := t s
  ni := h.ni_t
  pos := by unfold len; transfer k; omega
  step j hj := by
    have hL := inv_pos.mpr s.L_pos
    obtain ⟨i, rfl | rfl⟩ := legs j
    · rw [t_eq, t_next]
      exact lt_add_of_pos_right _ hL
    · have hi := next_lt.mp hj
      rw [h.incr hi]
      exact lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le (h.one_le hi)) hL)

theorem dur (i) : h.line.dur (2 * i) = s.L⁻¹ := by simp [Timeline.dur, line]

theorem dur_next (hi : i < N) : h.line.dur (2 * i + 1) = s.w i.colNat * s.L⁻¹ := by
  change t s _ - t s _ = _
  rw [h.incr hi, add_sub_cancel_left]

theorem norm (hj : j < len N) : ‖h.line.dur j‖ = ‖s.n‖⁻¹ := by
  obtain ⟨i, rfl | rfl⟩ := legs j
  · rw [dur, norm_inv, s.norm_L]
  · have hi := next_lt.mp hj
    have he : ‖s.w i.colNat‖ = 1 := by
      refine (s.norm_w _ (h.mem hi.le)).antisymm ?_
      simpa using norm_mono zero_le_one (h.one_le hi)
    rw [dur_next h hi, norm_mul, he, one_mul, norm_inv, s.norm_L]

theorem slots : Nonempty (Slots s) := by
  have e : (0 : Hyper ℕ) = 2 * 0 := (mul_zero _).symm
  exact ⟨{
    T := h.line
    poly := by
      change (len N).Poly
      rw [len, two_mul]
      exact (h.poly.add h.poly).succ
    cost := by
      change ‖(len N).colNat‖ ≤ _
      rw [len, two_mul, add_assoc, h.poly.colNat_add h.poly.succ, h.poly.colNat_succ]
      have e : N.colNat + 1 = s.n := by rw [h.eq, sub_add_cancel]
      rw [e]
      apply (IsUltrametricDist.norm_add_le_max ..).trans
      exact max_le (norm_mono h.poly.colNat_nonneg (e ▸ le_add_of_nonneg_right zero_le_one))
        le_rfl
    pair := pair
    side := side
    ni_pair := h.ni_pair.mono Iio_subset_Iic_self
    ni_side := ni_side
    start := by
      change t s 0 = _
      rw [e, t_eq, colNat_zero, s.t_zero]
    stop := by
      change t s (2 * N + 1) = _
      have ht := s.t_step _ s.last_mem
      rw [s.w_last, zero_mul, add_zero, sub_add_cancel, s.t_end] at ht
      rw [t_next, h.eq, ← ht]
    norm := h.norm
    mem := fun hj => h.mem (q_le hj.le)
    first := by rw [e, pair_eq, colNat_zero, side_double]; exact ⟨rfl, rfl⟩
    last := by
      intro j hj
      change j + 1 = 2 * N + 1 at hj
      have : j = 2 * N := add_right_cancel hj
      subst j; rw [pair_eq]
      exact ⟨h.eq, side_double _⟩
    follows := by
      intro j hj
      have hj' : j < len N := lt_trans (lt_add_one _) hj
      obtain ⟨i, rfl | rfl⟩ := legs j
      · left; simp
      · right; rw [hop]; simp [h.col_succ (next_lt.mp hj')]
    leg1 := by
      intro j _ hj u
      obtain ⟨i, rfl | rfl⟩ := legs j
      · rw [Timeline.stamp, dur, mul_comm _ u, pair_eq]
        exact (add_left_inj _).mpr (t_eq i)
      · simp at hj
    leg2 := by
      intro j hj hj'
      obtain ⟨i, rfl | rfl⟩ := legs j
      · simp at hj'
      · have hi := next_lt.mp hj
        rw [pair_next]
        refine ⟨h.ne hi, fun u => ?_⟩
        rw [Timeline.stamp, dur_next h hi, mul_comm _ u]
        exact (add_left_inj _).mpr (t_next i)
    has1 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := h.surj hx
      refine ⟨_, ?_, pair_eq i, side_double i⟩
      change 2 * i < 2 * N + 1
      transfer k [hi]
      omega
    has2 := by
      intro x hx hx'
      obtain ⟨i, hi, rfl⟩ := h.surj hx
      refine ⟨_, next_lt.mpr (hi.lt_of_ne ?_), pair_next i, side_next i⟩
      rintro rfl
      exact hx' h.eq
  }⟩

end Last

public theorem slots (s : Schedule) : Nonempty (Slots s) := by
  obtain ⟨_, hp, he⟩ := exists_colNat s.last_mem.1 s.last_mem.2.1
  exact Last.slots ⟨hp, he⟩

end Signature.Sig

end

end OAI.Analysis.AsymptoticField
