module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Job.Rare

/-!
# Pointwise motion of the three patterns' supports

In global coordinates; the offsets wrt top heat support are, for a
reading job, `D`, `max γ (κγ) (eD)`, `κD`. Here γ comes from
vertical translation, D−γ is nonnegative (zero for record support).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

open Set

namespace Show
variable (g : Show)

def γ (s : ℕ) (q : Plane) := -(g.H s) * q.im

def via (c D : ℝ) := max (max c (g.κ * c)) (g.e * D)

lemma via_same (c : ℝ) :
    g.via c c = max c (g.κ * c) := by
  apply max_eq_left
  rcases le_total 0 c with h|h
  · exact le_max_of_le_left (mul_le_of_le_one_left h g.e_lt.le)
  · exact le_max_of_le_right (mul_le_mul_of_nonpos_right g.κ_lt.le h)

lemma via_up {c D} (h : c ≤ D) (hD : 0 ≤ D) :
    0 ≤ g.κ * D ∧ g.κ * D ≤ g.via c D ∧ g.via c D ≤ D := by
  have hk := g.κ_pos.le
  have he := mul_le_mul_of_nonneg_right g.κ_lt.le hD
  have hd := mul_le_of_le_one_left hD g.e_lt.le
  exact ⟨mul_nonneg hk hD, le_max_of_le_right he,
    max_le (max_le h ((mul_le_mul_of_nonneg_left h hk).trans (he.trans hd))) hd⟩

lemma via_down {c D} (h : c ≤ D) (hD : D ≤ 0) :
    D ≤ g.via c D ∧ g.via c D ≤ g.κ * D ∧ g.κ * D ≤ 0 := by
  have hk := g.κ_pos.le
  have he := mul_le_mul_of_nonpos_right g.κ_lt.le hD
  have hd : D ≤ g.e * D := by nlinarith [g.e_lt]
  exact ⟨le_max_of_le_right hd, max_le (max_le (h.trans (hd.trans he))
    (mul_le_mul_of_nonneg_left h hk)) he, mul_nonpos_of_nonneg_of_nonpos hk hD⟩

lemma via_left {c D} (h : c ≤ D) (b : ℝ) :
    b + g.via c D ∈ uIcc (b + D) b := by
  rcases le_total 0 D with hD|hD
  · obtain ⟨h₁,h₂,h₃⟩ := g.via_up h hD
    exact mem_uIcc_of_ge (by linarith) (by linarith)
  · obtain ⟨h₁,h₂,h₃⟩ := g.via_down h hD
    exact mem_uIcc_of_le (by linarith) (by linarith)

lemma via_right {c D} (h : c ≤ D) (b : ℝ) :
    b + g.κ * D ∈ uIcc (b + g.via c D) b := by
  rcases le_total 0 D with hD|hD
  · obtain ⟨h₁,h₂,h₃⟩ := g.via_up h hD
    exact mem_uIcc_of_ge (by linarith) (by linarith)
  · obtain ⟨h₁,h₂,h₃⟩ := g.via_down h hD
    exact mem_uIcc_of_le (by linarith) (by linarith)

end Show

namespace Job

variable (r : Job) (g : Show) (s : ℕ) (u : Rise)

def base (q : Plane) := r.M * q.re⁺

def step (q : Plane) := g.γ s q + r.T * tent u r.a r.b q.re

/-- Bottom pattern outer supports, `v` = 1 or κ. -/
def frame (v : ℝ) (q : Plane) := r.base q + v * g.γ s q

def readHead (v : ℝ) (q : Plane) := r.base q + v * r.step g s u q

/-- Bottom pattern middle supports. -/
def frameMid (q : Plane) := -(g.h s) * q.im + r.roofLine g s q

def readMid (f : Plane → ℝ) (q : Plane) := -(g.h s) * q.im + r.cap g s f q

lemma frameMid_via (q : Plane) :
    r.frameMid g s q = r.base q + g.via (g.γ s q) (g.γ s q) := by
  rw [Show.via_same, frameMid, roofLine, base]
  simp only [Show.γ, Show.h, Show.D, add_max]
  ring_nf

variable {r}

lemma Valid.gamma_le_step (h : r.Valid) (q : Plane) :
    g.γ s q ≤ r.step g s u q :=
  le_add_of_nonneg_right (mul_nonneg h.T_pos.le (tent_nonneg ..))

lemma Valid.readMid_via (h : r.Valid) (q : Plane) :
    r.readMid g s (r.ideal g s u) q =
      r.base q + g.via (g.γ s q) (r.step g s u q) := by
  rw [readMid, cap]
  rcases le_total 0 q.re with hq|hq
  · rw [add_max, ← frameMid, frameMid_via, Show.via_same, Show.via]
    unfold ideal tilt base step Show.h Show.d Show.γ
    rw [posPart_eq_self.mpr hq]
    simp only [add_max]
    ring_nf
  · rw [ideal, step, tent_of_nonpos _ _ _ hq, max_eq_left (h.tilt_low ..), mul_zero,
      add_zero, ← frameMid, frameMid_via]

variable (r)

lemma frame_left (q : Plane) :
    r.frameMid g s q ∈ uIcc (r.frame g s 1 q) (r.base q) := by
  rw [frameMid_via, frame, one_mul]
  exact g.via_left le_rfl _

lemma frame_right (q : Plane) :
    r.frame g s g.κ q ∈ uIcc (r.frameMid g s q) (r.base q) := by
  rw [frameMid_via]
  exact g.via_right le_rfl _

lemma Valid.read_left {r : Job} (h : r.Valid) (q : Plane) :
    r.readMid g s (r.ideal g s u) q ∈ uIcc (r.readHead g s u 1 q) (r.base q) := by
  rw [h.readMid_via, readHead, one_mul]
  exact g.via_left (h.gamma_le_step ..) _

lemma Valid.read_right {r : Job} (h : r.Valid) (q : Plane) :
    r.readHead g s u g.κ q ∈ uIcc (r.readMid g s (r.ideal g s u) q) (r.base q) := by
  rw [h.readMid_via]
  exact g.via_right (h.gamma_le_step ..) _

lemma frame_ref (q : Plane) :
    max (r.frameMid g s q) (r.base q) = r.base q + (g.γ s q)⁺ := by
  rw [frameMid_via, Show.via_same]
  rcases le_total 0 (g.γ s q) with hp|hp
  · rw [posPart_eq_self.mpr hp,
      max_eq_left (mul_le_of_le_one_left hp (g.κ_lt.trans g.e_lt).le),
      max_eq_left (le_add_of_nonneg_right hp)]
  · rw [posPart_eq_zero.mpr hp, add_zero, max_eq_right]
    exact add_le_of_nonpos_right
      (max_le hp (mul_nonpos_of_nonneg_of_nonpos g.κ_pos.le hp))

lemma Valid.read_off {r : Job} (h : r.Valid) {q} (hq : q ∉ r.band) :
    r.readMid g s (r.ideal g s u) q = r.frameMid g s q := by
  rw [h.readMid_via, step, tent_of_out u hq, mul_zero, add_zero, ← frameMid_via]

end Job


end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
