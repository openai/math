module

public import OAI.NumberTheory.Langlands.Digit.Physical
public import OAI.NumberTheory.Langlands.Study.StudyWitt

/-!
# Analytically generated families of digit lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open BLine

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
local notation "K" => Tilt p (Cp p)

/-- On each of finitely many frequency cells, the lattice is generated
integrally by finitely many regular vectors. Does not imply the
bounds / validity (lattice, shell) or cost constancy hypotheses.
Intended with `V` open in study region. -/
structure GenOn (S : Study K) (V : Set (BLine K)) (U : K → DShell p D) : Prop where
  step : StepOn (fun u z ↦ U z u) (slit p)
  gen (u) (hu : u ∈ slit p) : ∃ (ι : Type) (_ : Finite ι) (a : ι → K → DA p D),
    (∀ i, S.MRegOn V (a i)) ∧
    ∀ z, pt z ∈ V →
      U z u = (Submodule.span (AinfC p) (Set.range (fun i ↦ a i z))).map (inc p _)

end OAI.NumberTheory.Langlands.Digit

