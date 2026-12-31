module

public import OAI.Analysis.AsymptoticField.StandardScale.Calculus
public import OAI.Analysis.AsymptoticField.Offset

/-!
# Radial saturation of sharp step bounds

If a `JetBound` controls all the steps in an open sharp ball (positive radius), then it controls
the closed ball as well. As a corollary we can turn `VJet` bounds on ordinary
or polylogarithmic balls into `JetBound` bounds on the analogous sharp balls.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section

namespace AsymptoticField

open Filter Set
open scoped Topology

variable [Scale]

section

variable {F : Type} {F₀ : ℕ → Type} [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [Model F F₀]

/-- Allow steps in a larger set by radial saturation. -/
lemma JetBound.radialSaturate
    {E : Type} {E₀ : ℕ → Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [Model E E₀]
    {P Q : Set E} {f : E → F} {x b}
    (hf : JetBound P f x b) (h : ∀ c : 𝓡, ‖c‖ < 1 → ∀ d ∈ Q, c • d ∈ P) :
    JetBound Q f x b := by
  apply of_shrink
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  obtain ⟨c, rfl⟩ := exists_norm_col_eq hr.1
  exact ⟨c, rfl, hf.mono_set (by rintro _ ⟨_, hd, rfl⟩; exact h _ hr.2 _ hd)⟩

end

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]

variable {f : X → Y} {x : X} {v : VScale} {a b : 𝓡}

theorem VJet.sharp (hf : VJet v (v.ball a) f x b) :
    JetBound {d | ‖d‖ ≤ ‖a‖} f x ‖b‖ := by
  refine hf.cjet.radialSaturate fun c hc d hd => ?_
  change ‖d‖ ≤ ‖a‖ at hd
  by_cases h : d = 0
  · rw [h, smul_zero]; exact v.czero _
  apply v.of_arch
  apply Arch.of_norm_lt
  rw [norm_cmag, norm_smul]
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) hc).trans_le hd

theorem VJetOffset.sharp (hf : VJetOffset v (v.ball a) f x b) :
    CJetOffset {d | ‖d‖ ≤ ‖a‖} f x ‖b‖ := VJet.sharp hf.offset

variable [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀]

omit [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] in
theorem AvRegAt.sharp (hf : AvRegAt f x) : JetBound {d | ‖d‖ ≤ 1} f x 1 := by
  simpa only [norm_one] using VJet.sharp (hf.jetNorm_ball .arch)

omit [FiniteDimensional ℝ X₀] in
theorem AvMapAt.sharp (hf : AvMapAt f x) : CJetOffset {d | ‖d‖ ≤ 1} f x 1 := by
  simpa only [norm_one] using VJetOffset.sharp (hf.jetNorm_ball .arch)

end AsymptoticField

end

end OAI.Analysis
