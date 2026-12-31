module

public import OAI.NumberTheory.Langlands.BlochKato.World.Fires
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Flare moments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ProbabilityTheory _root_.MeasureTheory

def moment (b : ℝ → ℝ) : ℝ := ∫ t, b t ^ 2 ∂gaussianReal 0 1

/-- Scaled target and upper approx, as functions of standardized marker. -/
structure Bulb (M d : ℝ) (b c : ℝ → ℝ) : Prop where
  pos : 0 < M
  nonneg (t) : 0 ≤ b t
  le (t) : b t ≤ c t
  cap (t) : c t ≤ M
  mono : Monotone b
  mono' : Monotone c
  lip (s t) : s ≤ t → b t - b s ≤ d * (t - s)
  finite : (Set.range c).Finite

variable {M d : ℝ} {b c : ℝ → ℝ}

namespace Bulb
variable (h : Bulb M d b c)
include h

theorem c_mem (t) : c t ∈ Set.Icc (0 : ℝ) M :=
  ⟨(h.nonneg t).trans (h.le t),h.cap t⟩

theorem b_mem (t) : b t ∈ Set.Icc (0 : ℝ) M :=
  ⟨h.nonneg t,(h.le t).trans (h.cap t)⟩

omit h in
private theorem int {f : ℝ → ℝ} (h : Monotone f) (hm : ∀ t, f t ∈ Set.Icc 0 M) :
    Integrable (fun t => f t ^ 2) (gaussianReal 0 1) := by
  apply (integrable_const (M ^ 2)).mono' (h.measurable.pow_const _).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f t))]
    exact pow_le_pow_left₀ (hm t).1 (hm t).2 _

theorem moment_int : Integrable (fun t => b t ^ 2) (gaussianReal 0 1) :=
  int h.mono h.b_mem

theorem moment_int' : Integrable (fun t => c t ^ 2) (gaussianReal 0 1) :=
  int h.mono' h.c_mem

theorem moment_le : moment b ≤ moment c :=
  integral_mono h.moment_int h.moment_int' fun t =>
    pow_le_pow_left₀ (h.nonneg t) (h.le t) _

theorem moment_gap {δ : ℝ} (hd : ∀ t, c t ≤ b t + δ) :
    moment c - moment b ≤ δ * (2 * M) := by
  unfold moment
  rw [← integral_sub h.moment_int' h.moment_int]
  apply (integral_mono (h.moment_int'.sub h.moment_int)
    (integrable_const (δ * (2 * M))) ?_).trans
  · simp
  intro t
  change c t ^ 2 - b t ^ 2 ≤ δ * (2 * M)
  rw [sq_sub_sq,mul_comm δ]
  apply mul_le_mul _ _ (sub_nonneg.mpr (h.le t)) (by have := h.pos; positivity)
  · linarith only [h.cap t,(h.b_mem t).2]
  · linarith only [hd t]

end Bulb

theorem tune (hM : 0 < M) (hd : 0 < d) (hb : FlameLaw M b) (R : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ c, Flare M δ b c →
      Bulb M d (b <| d * ·) (c <| d * ·) ∧
      R * (moment (c <| d * ·) - moment (b <| d * ·)) ≤ ε := by
  let R' := max R 1
  have hr : 0 < R' := lt_max_of_lt_right one_pos
  refine ⟨ε / (R' * (2 * M)),by positivity,fun c hc => ?_⟩
  have m := monotone_id.const_mul hd.le
  have h : Bulb M d (b <| d * ·) (c <| d * ·) := {
    pos := hM
    nonneg := fun t => (hb.mem _).1
    le := fun _ => hc.ge _
    cap := fun _ => hc.le _
    mono := hb.mono.comp m
    mono' := hc.mono.comp m
    lip := fun s t e => by rw [mul_sub]; exact hb.lip _ _ (m e)
    finite := hc.finite.subset (Set.range_comp_subset_range _ _)
  }
  refine ⟨h,(mul_le_mul (le_max_left R 1) (h.moment_gap (fun t => hc.near (d*t)))
    (sub_nonneg.mpr h.moment_le) hr.le).trans ?_⟩
  exact le_of_eq (by change R' * _ = _; field_simp)

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
