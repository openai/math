module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chart
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Analyticity for pods on the disk

Weak-subharmonic image lengths. Derive Gauss law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod

open Cyc Topology Filter

variable {p : ℕ} [Fact p.Prime] {B : Cloud}
variable (P : Pod B (chart p))

/-- Every polynomial image length reading, through fixed width, is
classically continuous and weakly subharmonic. -/
structure Warm : Prop where
  cont {X Y : B.N} {f : Pt p → B.W.Mat X Y} (hf : P.Poly f) (d : ℝ) :
    Continuous (fun z => B.W.crk d (f z))
  wpsh {X Y : B.N} {f : Pt p → B.W.Mat X Y} (hf : P.Poly f) (d : ℝ) :
    Pt.wpsh (fun z => B.W.crk d (f z))

namespace Warm

variable {P} (h : P.Warm)
variable {X Y : B.N} {f : Pt p → B.W.Mat X Y} {c : ℝ}

include h

lemma upper (hf : P.Poly f) (hc : 0 < c) (d : ℝ) (z : Pt p) (hz : c ≤ (chart p).val z) :
    B.W.crk d (f z) ≤ P.gauss c d f :=
  chart_peak hc (h.wpsh hf _) (h.cont hf _) ⟨_, fun _ => (len B.C).rk_le_src _⟩ z hz

lemma lim (hf : P.Poly f) (hc : 0 < c) (d : ℝ) :
    Tendsto (fun z => B.W.crk d (f z)) ((chart p).gauss c).f (𝓝 (P.gauss c d f)) := by
  rw [gauss, chart_read hc (h.wpsh hf _) (h.cont hf _)]
  exact chart_tendsto hc (h.wpsh hf _) (h.cont hf _)

lemma law : P.Law where
  upper hf := h.upper hf
  lim hf := h.lim hf
  cont {_ _ _} hf {_} hc d := chart_cont hc (h.wpsh hf d) (h.cont hf d)
  rot {_ _ _} hf {c} hc d g := by
    let D := chart p
    have he : ∀ᶠ z in (D.gauss c).f, c ≤ D.val z := by
      filter_upwards [(D.sample c hc).eventually eventually_mem_nhdsWithin] with z hz
        using le_of_lt hz
    apply le_antisymm
    · apply le_of_tendsto (h.lim (hf.rot g) hc d)
      filter_upwards [he] with z hz using
        h.upper hf hc d (D.rot g z) (by rwa [DiskChart.rot_val])
    · apply le_of_tendsto (h.lim hf hc d)
      filter_upwards [he] with z hz
      have hle := h.upper (hf.rot g) hc d (D.rot g⁻¹ z) (by rwa [DiskChart.rot_val])
      rw [← DiskChart.rot_mul, mul_inv_cancel, DiskChart.rot_one] at hle
      exact hle

end Warm
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod
