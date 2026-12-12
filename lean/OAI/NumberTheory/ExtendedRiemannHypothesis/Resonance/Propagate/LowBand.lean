module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Band
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-!
# The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

/-- Use this window for both Tag and Peel. -/
def lowWindow (p : Params q) : Window p where
  left := 1 / p.k - (p.B ^ 4)⁻¹
  right := 1 / p.k + (p.B ^ 4)⁻¹
  left_bound := by pulse_bound p
  right_bound := by pulse_bound p

variable (p : Params q) {f : ℝ}

/-- Support from the low-copy destination across the window. -/
lemma lowWindow_dest (hf : f ∈ (lowWindow p).trims 0) :
    1 ≤ 10 * p.k * f := by
  rw [Window.trims_zero] at hf
  have hlo : 1 / p.k - (p.B ^ 4)⁻¹ ≤ f := hf.1
  pulse_bound p [hlo]

/-- The trimmed output window still contains the target. -/
lemma lowWindow_out {h : ℕ} (hh : h ≤ 4 * p.k) :
    1 / (p.k : ℝ) ∈ (lowWindow p).trims h := by
  have ht : h * (p.B ^ 8)⁻¹ ≤ (p.B ^ 4)⁻¹ := by pulse_bound p [hh]
  simp only [Window.trims, lowWindow, Set.mem_Icc]
  constructor <;> linarith

/-- On the low window, every test scale uses the fundamental band `L`
dilated by `k⁻¹`. -/
lemma lowWindow_low {sa : ScaleParams} (s : Scale q sa)
    (hB : (s.m : ℝ) ^ 100 ≤ p.B)
    {l : ℝ} (hl : l ∈ s.core.carrier)
    (hf : f ∈ (lowWindow p).trims 0) :
    l * f * p.k ∈ s.L.carrier := by
  rw [Window.trims_zero] at hf
  have herr : |f - 1 / p.k| ≤ (p.B ^ 4)⁻¹ := by
    obtain ⟨ha, hb⟩ := hf
    simp only [lowWindow] at ha hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply interior_subset
  apply s.regL.buffer l hl
  have e : l * f * p.k - l = l * p.k * (f - 1 / p.k) := by
    have : 0 < (p.k : ℝ) := by exact_mod_cast p.k_pos
    field_simp
  rw [e, abs_mul]
  have hlpos := s.core.pos_of_mem hl
  have hlm : l ≤ s.m :=
    (s.regL.subset (s.regL.core_subset hl)).2.trans (by exact_mod_cast s.b_le_m)
  generalize |f - 1 / p.k| = δ at *
  pulse_bound p [hlpos, hlm, s.m_ge, hB, herr]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
