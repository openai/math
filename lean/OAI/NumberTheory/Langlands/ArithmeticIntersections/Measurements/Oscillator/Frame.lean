module

public import OAI.NumberTheory.Langlands.OC.Scale

/-! Scaling for Paper 1 oscillator measurements. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Filter

structure Frame (s : Scale) where
  /-- Manuscript's scaling integer s. -/
  m : ℕ
  m_pos : 0 < m

namespace Frame

variable {s : Scale} (f : Frame s)

/-- Manuscript's K after scaling, so entry cost is log norm divided by k. -/
def k (i : s.ι) : ℕ := max 1 (s.K i / f.m)

lemma k_pos (i : s.ι) : 0 < f.k i := Nat.succ_le_iff.mp (le_max_left ..)

lemma k_le (i : s.ι) : f.k i ≤ s.K i :=
  max_le (s.K_pos i) (Nat.div_le_self ..)

lemma mul_k : ∀ᶠ i in s.U, f.m * f.k i = s.K i := by
  filter_upwards [s.dvd _ f.m_pos] with i h
  have h' : f.m ∣ s.K i := h.trans (dvd_pow_self _ (by decide))
  have h'' := Nat.div_pos (Nat.le_of_dvd (s.K_pos i) h') f.m_pos
  rw [k, max_eq_right (show 1 ≤ _ from h''), Nat.mul_div_cancel' h']

lemma k_dvd (n : ℕ) (hn : 0 < n) : ∀ᶠ i in s.U, n ∣ f.k i := by
  filter_upwards [f.mul_k, s.dvd _ (Nat.mul_pos f.m_pos hn)] with i h h'
  rw [← Nat.mul_dvd_mul_iff_left f.m_pos, h]
  exact h'.trans (dvd_pow_self _ (by decide))

lemma k_grows : Tendsto f.k s.U atTop := by
  refine tendsto_atTop.2 (fun n ↦ ?_)
  filter_upwards [f.k_dvd (n+1) (Nat.succ_pos _)] with i h
  exact (Nat.le_succ n).trans (Nat.le_of_dvd (f.k_pos i) h)

end Frame

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
