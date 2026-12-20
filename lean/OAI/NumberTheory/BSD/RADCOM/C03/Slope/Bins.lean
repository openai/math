module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Binning slope laws by chains of optimizers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Finset

variable {L : Type*} [ValLat L] [OrderBot L]

def Break (D : Deg L ℝ) (u x : L) : Prop :=
  x = ⊥ ∨ x = u ∨ ∃ t, D.Opt t x

variable {D : Deg L ℝ} {u : L}

namespace FullOn

lemma break_reg [TopologicalSpace L] (h : D.FullOn u) {x : L}
    (hx : D.Break u x) : D.Reg x := by
  rcases hx with rfl | rfl | ⟨_,o⟩
  · exact h.bot
  · exact h.top
  · exact o.1

variable [LenZero L]

section
variable [PseudoMetricSpace L] [DistRank L]
variable (h : D.FullOn u)
include h

lemma add_of_break {a b c : L} (ha : D.Reg a) (hb : D.Break u b) (hc : D.Reg c)
    (ab : a ≤ b) (bc : b ≤ c) :
    D.seg a c = D.seg a b + D.seg b c := by
  rcases hb with rfl | eq | ⟨_,o⟩
  · obtain rfl := le_bot_iff.mp ab
    rw [h.seg_self ha, zero_add]
  · subst b
    obtain rfl := bc.antisymm (h.le hc)
    rw [h.seg_self hc, add_zero]
  · exact (h.segment ha o.1 ab).add_of_opt (h.segment o.1 hc bc) o

lemma sum_seg {x : ℕ → L} {n : ℕ}
    (xm : Monotone x) (x₀ : x 0 = ⊥) (xn : x n = u) (hx : ∀ i, D.Break u (x i)) :
    ∑ i ∈ range n, D.seg (x i) (x (i+1)) = D.slope := by
  rw [← h.seg]
  conv_rhs => rw [← xn]
  clear xn
  induction n with
  | zero => rw [sum_range_zero, x₀, h.seg_self h.bot]
  | succ n ih =>
    rw [sum_range_succ, ih]
    exact (h.add_of_break h.bot (hx n) (h.break_reg (hx _))
      bot_le (xm (Nat.le_succ _))).symm

end
end FullOn

/-- Cuts for bins with centers s₀ ≥ ... ≥ sₙ.
Bins are indexed 0 through n+1 inclusive; the last center is reused for the last bin. -/
def bin (D : Deg L ℝ) (u : L) (n : ℕ) (s : ℕ → ℝ) : ℕ → L
  | 0 => ⊥
  | i+1 => if i ≤ n then D.hi (s i) else u

@[simp] lemma bin_zero (n) (s) : D.bin u n s 0 = ⊥ := rfl

@[simp] lemma bin_end (n) (s) : D.bin u n s (n+2) = u := by simp [bin]

variable [LenZero L] [MetricSpace L] [DistRank L] [IicComplete L]

namespace FullOn
variable (h : D.FullOn u)
include h

lemma break_bin (n) (s) (i) : D.Break u (D.bin u n s i) := by
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    rw [bin]; split
    · exact .inr (.inr ⟨_,h.hi_opt _⟩)
    · exact .inr (.inl rfl)

lemma mono_bin (n) {s} (sm : Antitone s) : Monotone (D.bin u n s) := by
  rintro (_|i) j le
  · exact bot_le
  cases j with
  | zero => omega
  | succ j =>
    conv_rhs => rw [bin]
    split
    · rw [bin, ite_eq_left (by omega)]
      exact h.antitone_hi (sm (by omega))
    · exact h.le (h.break_reg (h.break_bin ..))

lemma dev_bin {δ : ℝ} (hd : 0 ≤ δ) {n : ℕ} {s} (sm : Antitone s)
    (sd : ∀ i < n, s i - s (i+1) ≤ δ) :
    ∑ i ∈ range (n+2), (D.seg (D.bin u n s i) (D.bin u n s (i+1))).dev (s (min i n)) ≤
      D.slope.mass * δ + D.slope.call (s 0) + D.slope.put (s n) := by
  have m := h.mono_bin n sm
  let x := D.bin u n s
  have opt (i) (hi : i ≤ n) : D.Opt (s i) (x (i+1)) := by
    rw [show x (i+1) = D.hi (s i) by simp [x, bin, hi]]
    exact h.hi_opt _
  rw [← h.sum_seg m (bin_zero ..) (bin_end ..) (h.break_bin n s), SLaw.mass_sum,
    sum_mul, SLaw.call_sum, SLaw.put_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  replace hi := mem_range.mp hi
  have reg (i) : D.Reg (x i) := h.break_reg (h.break_bin ..)
  have p := h.segment (reg i) (reg (i+1)) (m (Nat.le_succ _))
  let a := D.seg (x i) (x (i+1))
  change a.dev (s (min i n)) ≤ a.mass * δ + a.call (s 0) + a.put (s n)
  have mp := mul_nonneg a.mass_nonneg hd
  have cp := a.call_nonneg (s 0)
  have pp := a.put_nonneg (s n)
  cases i with
  | zero =>
    have k : a.Lower (s 0) := p.lower_of_opt (opt 0 (Nat.zero_le _))
    rw [Nat.zero_min, ← a.call_add_put, k.put]
    linarith
  | succ i =>
    have k : a.Upper (s i) := p.upper_of_opt (opt i (by omega))
    rcases (show i ≤ n by omega).eq_or_lt with rfl|lt
    · rw [min_eq_right (Nat.le_succ _), ← a.call_add_put, k.call]
      linarith
    · rw [min_eq_left lt]
      have l : a.Lower (s (i+1)) := p.lower_of_opt (opt _ lt)
      apply (SLaw.dev_interval l k ⟨le_rfl, sm (Nat.le_succ _)⟩).trans
      linarith [mul_le_mul_of_nonneg_left (sd i lt) a.mass_nonneg]

open Filter in
lemma exists_bins {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (x : ℕ → L) (s : ℕ → ℝ),
      Monotone x ∧ x 0 = ⊥ ∧ x n = u ∧ (∀ i, D.Break u (x i)) ∧ Antitone s ∧
      ∑ i ∈ range n, (D.seg (x i) (x (i+1))).dev (s i) < ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨δ, hd, hd'⟩ := exists_pos_mul_lt p D.slope.mass
  obtain ⟨a, ha⟩ := (D.slope.call_tail.eventually (gt_mem_nhds p)).exists
  obtain ⟨b, hb⟩ := eventually_atBot.mp
    (D.slope.put_tail.eventually (gt_mem_nhds p))
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-b)/δ)
  let s (i : ℕ) := a - i * δ
  have sm : Antitone s := by intro i j le; unfold s; gcongr
  have sd (i) (_ : i < n) : s i - s (i+1) ≤ δ := by
    unfold s; push_cast; linarith
  refine ⟨n+2, _, (fun i => s (min i n)), h.mono_bin n sm, bin_zero .., bin_end ..,
    h.break_bin n s, (fun _ _ le => sm (min_le_min le le_rfl)), (h.dev_bin hd.le sm sd).trans_lt ?_⟩
  rw [show s 0 = a by simp [s]]
  have y : D.slope.put (s n) < ε / 3 :=
    hb _ (by unfold s; linarith [(div_lt_iff₀ hd).mp hn])
  change D.slope.call a < ε / 3 at ha
  linarith

end FullOn
end OAI.NumberTheory.BSD.RADCOM.Deg
