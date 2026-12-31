module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Radar

/-!
# Sample rounding and offset gap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Radar

variable {J : Type} (r : Radar K J) (p : ℕ) (e : Seam K) (i j : J)

lemma offset_mem : r.offset p e i j ∈ Set.Ico 0 1 :=
  (r.jitter p e i j).mem

lemma sample_error (t : (r.comb p e).I) :
    |r.sample p e i j t - factor p * r.X ((r.comb p e).tag t) i j| ≤ 1 := by
  obtain ⟨h, h'⟩ := r.offset_mem p e i j
  unfold sample
  set y := factor p * r.X ((r.comb p e).tag t) i j + r.offset p e i j with hy
  rw [abs_le]
  constructor
  · linarith [Int.lt_floor_add_one y]
  · linarith [Int.floor_le y]

def bad := (r.jitter p e i j).bad

lemma good {t} (ht : t ∉ r.bad p e i j) (n : ℤ) :
    1 / (4 * 2 ^ p) ≤
    |factor p * r.X ((r.comb p e).tag t) i j + r.offset p e i j - n| := by
  simpa only [offset, Nat.cast_pow, Nat.cast_ofNat] using (r.jitter p e i j).good ht n

lemma bad_le :
    ∑ t ∈ r.bad p e i j, ((r.comb p e).F t).moment ≤
      (∑ t, ((r.comb p e).F t).moment) / 2 ^ p := by
  simpa only [bad, Nat.cast_pow, Nat.cast_ofNat] using (r.jitter p e i j).le fun t =>
    MeasureTheory.integral_nonneg fun _ =>
      mul_nonneg (Real.exp_pos _).le (Profile.nonneg_apply _ _)

end Radar

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
