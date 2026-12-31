module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Temperature
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.TempJoint

/-!
# Harbor

Record the comparison-reaching consequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Function Scale
open scoped ENNReal

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]

theorem injective_temp (T : Zoom E) (A : ACloud E X) (B : ACloud E Y)
    (f : B.tame →ₗ[E.R] A.tame) (fa : A.rank ≠ ⊤) (fb : B.rank ≠ ⊤) (inj : Injective f) :
    B.rank ≤ A.rank ∧
    (A.rank ≤ B.rank → Bijective (B.tmap T A f)) := by
  have la := A.temp_length T fa
  have lb := B.temp_length T fb
  have i := B.tmap_injective T A f fb fa inj
  have l := T.target.length_le_of_injective _ i
  rw [lb, la] at l
  refine ⟨l, fun h ↦ ⟨i, LinearMap.range_eq_top.mp ?_⟩⟩
  apply (A.temp_stone T fa).eq_of_length_le ((B.temp_stone T fb).linear_range _) _ le_top
  · rwa [T.target.length_top, T.target.length_range_of_injective _ i, la, lb]
  · rwa [T.target.length_range_of_injective _ i, lb]

/-- Arch rank vs a ceiling (e.g., observed mass).

If that ceiling is attained, we gain a link to the comparison
(`link`, instantiated by `Ferry`). -/
structure Harbor (_T : Zoom E) (A : ACloud E X) (ceiling : ℝ≥0∞) (link : Prop) : Prop where
  finite : A.rank ≠ ⊤
  upper : A.rank ≤ ceiling
  moored : ceiling ≤ A.rank → link

variable {T : Zoom E} {A : ACloud E X} {ceiling : ℝ≥0∞} {link : Prop}

theorem Harbor.lower (h : Harbor T A ceiling link)
    (B : ACloud E Y) (f : B.tame →ₗ[E.R] A.tame) (fin : B.rank ≠ ⊤)
    (inj : Injective f) : B.rank ≤ A.rank :=
  (injective_temp T A B f h.finite fin inj).1

/-- Reaching the ceiling by an actual injected object:
then this same arrow becomes invertible under temperature. -/
theorem Harbor.reaches (h : Harbor T A ceiling link)
    (B : ACloud E Y) (f : B.tame →ₗ[E.R] A.tame) (fin : B.rank ≠ ⊤)
    (inj : Injective f) (le : ceiling ≤ B.rank) :
    A.rank = ceiling ∧ Bijective (B.tmap T A f) := by
  obtain ⟨l, k⟩ := injective_temp T A B f h.finite fin inj
  exact ⟨h.upper.antisymm (le.trans l), k (h.upper.trans le)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
