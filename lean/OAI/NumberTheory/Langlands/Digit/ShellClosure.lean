module

public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Digit.Proof.FiberLength
import OAI.NumberTheory.Langlands.Digit.ShellProof.ShellArea
import OAI.NumberTheory.Langlands.StepOn.Approx
import OAI.NumberTheory.Langlands.StepOn.Calculus

/-! # Closure of ShellAPI -/

public section

namespace OAI.NumberTheory.Langlands.Digit

open ShellProof MeasureTheory Filter Set in
open scoped Topology in
theorem shellAPI : ShellAPI := by
  have : Sampling := {
    meas h := h.aestronglyMeasurable measurableSet_Ioc
    sample := by
      intro E _ a b f hf
      obtain ⟨g, hg, he⟩ := hf
      obtain ⟨s, cs, hs⟩ := hg.isSeparable_range
      have : Countable s := cs
      -- Use distances to a countable family dense on the range.
      let d (x : ℝ) (z : s) := dist (g x) z.val
      have hd : Measurable d :=
        Measurable.of_eval (fun z => (hg.dist stronglyMeasurable_const).measurable)
      have good : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ {x | f x = g x} := he
      let := TopologicalSpace.metrizableSpaceMetric (s → ℝ)
      obtain ⟨σ, hσ, h, lim⟩ := (StepOn.const ()).sample_ae good hd
      refine ⟨σ, hσ, fun n x hx => (h n x hx).1.1, ?_⟩
      filter_upwards [lim, he, ae_restrict_mem measurableSet_Ioc] with x hx eq hx'
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.mp (hs (mem_range_self x)) _ (half_pos hε)
      filter_upwards [(tendsto_pi_nhds.mp hx ⟨z,hz⟩).eventually (gt_mem_nhds close)] with n hn
      have e : f (σ n x) = g (σ n x) := (h n x hx').1.2
      rw [e, eq]
      exact (dist_triangle_right _ _ z).trans_lt ((add_lt_add hn close).trans_eq (add_halves ε))
  }
  let := Proof.fiberAPI
  exact ShellProof.shellAPI

end OAI.NumberTheory.Langlands.Digit
