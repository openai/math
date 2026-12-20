module
public import OAI.NumberTheory.BSD.C10.Stage.Sample
public import OAI.NumberTheory.BSD.C11.B.Noise

/-!
# Pair sampling

This adapter is split into a tiny file to keep the public dependencies
of the pair-stage interface minimal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Noise

/-- As a compact sample space. -/
abbrev sample (N : Noise) : Sample where
  pts := Θ
  law := N.law

theorem mean_pow_eq_E (N : Noise) {I : Type} [Fintype I] {f : (I → Θ) → ℝ}
    (hf : Continuous f) : (N.sample.pow I).mean f = N.E f :=
  (N.sample.pow I).mean_eq_cont hf

end OAI.NumberTheory.BSD.C10.Noise
