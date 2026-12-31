module

public import OAI.NumberTheory.Langlands.PeriodRings
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import Mathlib.Data.Matrix.Mul

/-!
# Criterion input to monodromy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]

/-- A Cp-trivialized p-adic representation is potentially trivialized
over `BSt`. (No continuity precondition needed.) -/
def Criterion (π : G →* Gp p) : Prop :=
  ∀ {i : Type} [Fintype i] [DecidableEq i] (ρ : G →* Matrix i i ℚ_[p])
    (B : Matrix i i (Cp p)), IsUnit B →
    (∀ g, (ρ g).map (algebraMap _ (Cp p)) * B.map (fun x => π g • x) = B) →
    ∃ M : Matrix i i (BSt p), IsUnit M ∧
      ∀ᶠ g in 𝓝 (1 : G),
        (ρ g).map (algebraMap _ (BSt p)) * M.map (fun x => π g • x) = M

end OAI.ArithmeticGeometry.Langlands.PeriodRR

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

/-- Criterion globally. -/
class CriterionWitness [PeriodRings] : Prop where
  criterion {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (π : G →* Gp p) (hπ : Continuous π) (inj : Function.Injective π)
    (op : IsOpen (π.range : Set (Gp p))) :
    Criterion π

end OAI.ArithmeticGeometry.Langlands.PeriodRR
