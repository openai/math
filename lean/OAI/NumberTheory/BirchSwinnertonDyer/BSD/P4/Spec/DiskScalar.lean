module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Substitution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SpecScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.HasCurvature.ExpMean

/-!
# Exponential means in the disk conventions
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports

open Ports.Disk P3

theorem exp_mean {f : ℂ → ℝ} {μ : Mass} {p : ℂ} {L : ℝ}
    (hf : Curvature f μ) (ha : Near p f L) :
    μ.val {p} = 0 ∧ ExpMean f p L := by
  have h : Potential.HasCurvature f ⟨μ.pos, μ.neg⟩ :=
    ⟨isOpen_univ, MeasureTheory.locallyIntegrableOn_univ.mpr hf.locallyIntegrable,
      ⟨fun _ h _ => (μ.finite _ h).1, fun _ h _ => (μ.finite _ h).2⟩,
      fun φ a b _ => hf.test φ a b⟩
  exact h.exp_mean (Set.mem_univ p) (near_iff.mp ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
