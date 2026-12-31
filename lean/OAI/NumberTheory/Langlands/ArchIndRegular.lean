module

public import OAI.NumberTheory.Langlands.IndSpec.CompactBanach
public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.HaarBase
public import OAI.NumberTheory.Langlands.ParabolicLie
import OAI.LieTheory.Langlands.Units

/-!
# Geometric hypotheses on a Lie induction specification

Interfaces `CanInduct` (general theorem about induction) and
`HasLowerRegular` (regularity of lower induction). Used to decouple
the core, tower and cell proof blocks.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace IndSpec

open LieTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  [IsMatrixLie G] [IsMatrixLie P]

structure Regular (s : IndSpec G P M) : Prop extends s.Geometry where
  split : ∃ j : M →ₜ* P, ∀ m, s.proj (j m) = m
  unimodular : Unimodular G
  normalized (p : P) : s.half p ^ 2 = (modularCharacter p : ℝ)

omit [IsMatrixLie G] in
lemma Geometry.smooth_half {s : IndSpec G P M} (d : s.Geometry) :
    Smooth (fun p => (s.half p : ℂ)) := by
  let χ : P →ₜ* ℝˣ :=
    ⟨s.half.toHomUnits, Units.isEmbedding_val₀.continuous_iff.mpr d.half⟩
  have h : Smooth s.half := isC_val.comp_hom χ
  exact h.clm Complex.ofRealCLM

end IndSpec

class CanInduct : Prop where
  sound {G P M : Type} [Group G] [Group P] [Group M]
    [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
    [IsMatrixLie G] [IsMatrixLie P] [IsMatrixLie M]
    {s : IndSpec G P M} (d : s.Regular) : s.Sound

class HasLowerRegular : Prop where
  lower_regular {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    (s.lowerSpec K).Regular

namespace IndSpec.Regular
export CanInduct (sound)
end IndSpec.Regular

namespace Blocks
export HasLowerRegular (lower_regular)
end Blocks

lemma HasArchInd.of_regular [CanInduct] [HasLowerRegular] : HasArchInd where
  lower_sound s K := (s.lower_regular K).sound

end OAI.NumberTheory.Langlands
