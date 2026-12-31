module

public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Tactic.Jets.EstimateJets

/-!
# `jets` support for `JetBound`

See `Tactic.Jets` for tactic documentation. Ordinary arithmetic, tuples,
projections, directional derivatives, `![...]`, `wave`, etc.
Use lambda syntax (`fun y => f y + g y`, **not** `f + g`).
No automatic rule for the identity (directions arbitrary): give a leaf, e.g. via
`JetBound.id`. No rule for generic composition: give the result for each leaf of the
expression tree. For constants use their actual norm rather than splitting arithmetic;
this avoids unnecessary side conditions and is often stronger.

`jets` leaves side conditions and a goal comparing the inferred bound to the requested
one (even if definitionally equal).

Example:
```
open MathematicalPhysics.NavierStokes AsymptoticField

example [Scale] {P : Set 𝓡} {x v : 𝓡} {f : 𝓡 → 𝓡} {A : ℝ}
    (hf : JetBound P f x A) (hv : v ∈ P) :
    JetBound P (fun y => cd Set.univ v f y + f y * f y) x (max A (A * A)) := by
  jets
  · exact hv
  · exact le_rfl
```
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section
namespace AsymptoticField

attribute [jet_pred f] JetBound
attribute [jet_mono] JetBound.mono

attribute [jet_rule]
  JetBound.add JetBound.neg JetBound.sub JetBound.mul
    JetBound.div JetBound.pow JetBound.inv JetBound.smul
  JetBound.prod JetBound.fst JetBound.snd JetBound.clm
  JetBound.cd JetBound.cds
  JetBound.cre JetBound.cim JetBound.star JetBound.ofReal JetBound.wave

attribute [jet_rule 1100] JetBound.const

namespace JetBound

variable [Scale]
variable {X Y ι : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {P : Set X} {x : X} {A B : ℝ}

-- Function application (specialize `JetBound.apply` to ordinary function
-- spaces for easier unification).
@[jet_rule low]
theorem apply_rule [Fintype ι] {f : X → ι → Y}
    (hf : JetBound P f x A) (i : ι) : JetBound P (fun y => f y i) x A :=
  hf.apply i

-- Decompose vectors fully (even for a constant tail).
@[jet_rule 1200]
theorem vecCons_rule {n : ℕ} {f : X → Y} {g : X → Fin n → Y}
    (hf : JetBound P f x A) (hg : JetBound P g x B) :
    JetBound P (fun y => Matrix.vecCons (f y) (g y)) x (max A B) := by
  refine pi (f := fun y => Matrix.vecCons (f y) (g y))
    (hf.nonneg.trans (le_max_left ..)) ?_
  intro i
  induction i using Fin.cases with
  | zero => simpa using hf.mono (le_max_left _ B)
  | succ i => simpa using (hg.apply i).mono (le_max_right A _)

@[jet_rule 1200]
theorem vecEmpty_rule :
    JetBound P (fun _ => (Matrix.vecEmpty : Fin 0 → Y)) x 0 :=
  pi (f := fun _ => Matrix.vecEmpty) le_rfl (fun i => Fin.elim0 i)

end JetBound
end AsymptoticField

end

end OAI.Analysis
