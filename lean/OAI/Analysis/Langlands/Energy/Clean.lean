module

public import OAI.Analysis.Langlands.Energy.MeshBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JumpDefs
import OAI.Analysis.Langlands.Energy.Decay

/-!
# Clean jumps

Abstracting logarithmic tails and mesh boundary control together.
-/

public section

namespace OAI.Analysis.Langlands.Energy

open NumberTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections TimeGroup Real
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {α : Type*}

/-- Neighborhood of clean jumps at scale u. -/
structure Tidy (label : TimeGroup G → α) (u : ℝ) (s : Set (TimeGroup G)) : Prop where
  nhds : s ∈ 𝓝 (1 : TimeGroup G)
  short : ∀ z ∈ s, |z.1.toAdd| ≤ exp (-u)
  stable (x : ℝ) :
    kappa G ({w | w ∈ band x 1 ∧ ∃ z ∈ s, label (w*z) ≠ label w}) ≤
      ENNReal.ofReal (exp (-u))

structure Clean (Ω : Measure (TimeGroup G)) (label : TimeGroup G → α) (A L : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  L_nonneg : 0 ≤ L
  tidy (u : ℝ) (hu : 1 ≤ u) :
    ∃ s, Tidy label u s ∧ Ω (window G 1 \ s) ≤ ENNReal.ofReal (A * (L + u))

variable {Ω : Measure (TimeGroup G)} {label : TimeGroup G → α} {A L : ℝ}

lemma Clean.decay (h : Clean Ω label A L)
    {n v B : ℝ} (hn : 1 ≤ n) (hv : exp (-n) ≤ v) (hB : 0 ≤ B)
    {f : TimeGroup G → ℝ} (hm : Measurable f) (hb : ∀ z, f z ≤ B * v)
    (ht : ∀ {u}, 1 ≤ u → ∀ {s}, Tidy label u s → ∀ z ∈ s, f z ≤ B * exp (n-u)) :
    (∫⁻ z in window G 1, ENNReal.ofReal (f z) ∂Ω) ≤
      ENNReal.ofReal (A * (B * v) * (6 * (L + n))) := by
  have hL := h.L_nonneg
  have hv' : 0 ≤ v := le_trans (by positivity) hv
  rw [show 6 * (L + n) = 3 * (2 * (L + n)) by ring]
  apply lintegral_decay (by positivity) h.A_nonneg (by linarith) hm.aemeasurable hb
  intro t ht'
  let u := 2*n + t
  have hu : 1 ≤ u := by dsimp [u]; linarith
  obtain ⟨s,hs,hΩ⟩ := h.tidy u hu
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hm)]
  refine (measure_mono ?_).trans (hΩ.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (by dsimp [u]; linarith) h.A_nonneg)))
  rintro z ⟨(hz : _ < f z),hw⟩
  refine ⟨hw, fun hzs ↦ hz.not_ge ((ht hu hs z hzs).trans ?_)⟩
  rw [show n-u = -n + -t by dsimp [u]; ring, exp_add, mul_assoc]
  gcongr

end OAI.Analysis.Langlands.Energy
