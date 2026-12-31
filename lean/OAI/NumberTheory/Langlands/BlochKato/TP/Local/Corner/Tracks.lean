module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Distinguishing two phases by jump routes (numerical lemma)

For JC stalk separation, it is important to be able to advance repeatedly
by (a frequency at) one phase, and advance by one step at the other phase,
ending at strictly distinct frequencies but closer than one's contact threshold.
We give the elementary arithmetic here; p prime is used.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

/-- A jump route of n steps each of nominal length t, starting on a unit-width
interval and ending near n*t, within aperture A and individual widths below w. -/
structure Route (A t : ℝ) (n : ℕ) (w : ℝ) where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  lo0 : lo 0 = 0
  hi0 : hi 0 = 1
  fits : ∀ i ≤ n, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ A
  size : ∀ i ≤ n, hi i - lo i ≤ w
  advance : ∀ i < n, lo (i+1) < lo i + t ∧ hi i + t < hi (i+1)

/-- Two routes whose last intervals are disjoint inside a common endpoint zone of
width w below both contact thresholds. Aperture a positive integer. -/
def Tracks (D t s : ℝ) : Prop :=
  ∃ (A : ℕ), 0 < A ∧
    ∃ (b w : ℝ), 0 ≤ b ∧ 1 ≤ w ∧ b + w ≤ A ∧ w < t - D ∧ w < s - D ∧
      ∃ (n : ℕ) (R : Route A t n w) (S : Route A s 1 w),
        b ≤ R.lo n ∧ R.hi n ≤ S.lo 1 ∧ S.hi 1 ≤ b + w

private def route (A t : ℝ) (n : ℕ) (w : ℝ)
    (ht : 1 < t) (hw : 2 * n + 1 ≤ w) (hA : n * (t+1) + 1 ≤ A) :
    Route A t n w where
  lo i := i * (t - 1)
  hi i := i * (t + 1) + 1
  lo0 := by simp
  hi0 := by simp
  fits i hi := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht.le), ?_, ?_⟩
    · linarith only [Nat.cast_nonneg (α := ℝ) i]
    exact le_trans (by
      simpa only [add_le_add_iff_right] using
        mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (show 0 ≤ t+1 by linarith)) hA
  size i hi := by
    linarith only [hw, Nat.cast_le (α := ℝ) |>.mpr hi]
  advance i _ := by push_cast; constructor <;> linarith

private theorem tracks_aux {D t s : ℝ} (n : ℕ) (hn : 1 ≤ n) (ht : 1 < t)
    (hl : 2*n + 3 < s - n*t) (hu : s - n*t + 2*n + 3 < t - D) :
    Tracks D t s := by
  obtain ⟨A,hA⟩ := exists_nat_gt (s + 2)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hst : t < s := by
    linarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ t by linarith)]
  have hA' : (0:ℝ) < A := by linarith
  refine ⟨A, by exact_mod_cast hA', n * (t - 1), s + 2 - (n * (t - 1)), ?_, ?_, ?_, ?_, ?_, n,
    route _ t n _ ht ?_ ?_, route _ s 1 _ (ht.trans hst) ?_ ?_, le_rfl, ?_, ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht.le)
  all_goals try simp only [route, Nat.cast_one]
  all_goals linarith

private theorem enlarge {p x y : ℝ} (hp : 1 < p) (hx : 0 < x) (hy : x < y)
    (h : ∀ n : ℕ, y ≠ n*x) (D : ℝ) :
    ∃ i : ℕ, Tracks D (p^i*x) (p^i*y) := by
  let n := ⌊y/x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using (one_le_div hx).mpr hy.le)
  have hl : 0 < y - n*x := by
    have : (n:ℝ) ≤ y/x := Nat.floor_le (div_nonneg (hx.trans hy).le hx.le)
    exact sub_pos.mpr (((le_div_iff₀ hx).mp this).lt_of_ne (h n).symm)
  have hu : 0 < x - (y - n*x) := by
    have : y/x < n + 1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ hx).mp this]
  obtain ⟨i,h1,h2⟩ : ∃ i : ℕ, 1 / x < p^i ∧
      max ((2*n+3) / (y - n*x)) ((2*n+3+D) / (x - (y - n*x))) < p^i := by
    simp only [← max_lt_iff]; apply pow_unbounded_of_one_lt _ hp
  rw [max_lt_iff, div_lt_iff₀ hl, div_lt_iff₀ hu] at h2
  exact ⟨i, tracks_aux n hn ((div_lt_iff₀ hx).mp h1)
    (by linarith only [h2.1]) (by linarith only [h2.2])⟩

private theorem tracks_ordered {p : ℕ} (hp : p.Prime) {x y : ℝ} (hx : 0 < x)
    (hy : x < y) (h : y < p*x) (D : ℝ) :
    (∃ i j : ℕ, Tracks D ((p:ℝ)^i*x) ((p:ℝ)^j*y)) ∨
    (∃ i j : ℕ, Tracks D ((p:ℝ)^i*y) ((p:ℝ)^j*x)) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  by_cases r : ∃ n : ℕ, y = n*x
  · right
    obtain ⟨n,hn⟩ := r
    have : ∀ m : ℕ, p*x ≠ m*y := by
      intro m hm
      rw [hn, ← mul_assoc, mul_comm (m:ℝ) n] at hm
      have hnmp : p = n*m := by exact_mod_cast mul_right_cancel₀ hx.ne' hm
      rcases hp.eq_one_or_self_of_dvd n ⟨m, hnmp⟩ with rfl|rfl
      · exact hy.ne (by simpa using hn.symm)
      · exact h.ne hn
    obtain ⟨i,hi⟩ := enlarge hp1 (hx.trans hy) h this D
    exact ⟨i,i+1, by rwa [pow_succ, mul_assoc]⟩
  · obtain ⟨i,hi⟩ := enlarge hp1 hx hy (not_exists.mp r) D
    exact Or.inl ⟨i,i,hi⟩

theorem exists_tracks {p : ℕ} (hp : p.Prime) {x y : ℝ}
    (hx : x ∈ Set.Ioc (1 / (p:ℝ)) 1) (hy : y ∈ Set.Ioc (1 / (p:ℝ)) 1) (hxy : x ≠ y)
    (D : ℝ) :
    (∃ i j : ℕ, Tracks D ((p:ℝ)^i*x) ((p:ℝ)^j*y)) ∨
    (∃ i j : ℕ, Tracks D ((p:ℝ)^i*y) ((p:ℝ)^j*x)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h := one_div_pos.mpr hp'
  rcases lt_or_gt_of_ne hxy with h'|h'
  · exact tracks_ordered hp (h.trans hx.1) h'
      (hy.2.trans_lt ((div_lt_iff₀' hp').mp hx.1)) D
  · exact (tracks_ordered hp (h.trans hy.1) h'
      (hx.2.trans_lt ((div_lt_iff₀' hp').mp hy.1)) D).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
