module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic

/-!
# Crystalline local claims
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Filter
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open P3.Potential

theorem central_iff {f : ℂ → ℝ} {z : ℂ} {r v : ℝ} :
    Central f z r v ↔ AtomicAt f z ∧ residue f z = r ∧ regular f z = v := by
  constructor
  · rintro ⟨g, hg, rfl, e⟩
    exact AtomicAt.of_model hg e
  · rintro ⟨h, rfl, rfl⟩
    exact h.exists_model

theorem sparks_iff {f r : ℂ → ℝ} :
    Sparks f r ↔ Atomic f ∧ residue f = r := by
  simp only [Sparks, central_iff, Atomic, AtomicOn, Set.mem_univ, forall_true_left]
  simp [funext_iff, forall_and]

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
