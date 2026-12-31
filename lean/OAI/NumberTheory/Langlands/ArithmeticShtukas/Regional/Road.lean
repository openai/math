module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fleets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Alley

/-!
# Near and far alleys
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable (v : LongVisit g K I) (x : Ramp g.clock I)
variable {δ : Nat.Primes} (l : g.setup.Scope δ)

theorem alley_near :
    Alley v x id (v.hover x l).base :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem alley_far :
    Alley v x (fun j : Dawnfold.Late I => j.1) (v.hover x l).lifted where
  colors j a := by
    rw [Dawnfold.Hover.lifted, LongVisit.lift_hover]
    rfl
  side j a := by
    rw [Dawnfold.Hover.lifted, LongVisit.lift_hover]
    rfl
  tags j n m := by
    rw [Dawnfold.Hover.lifted, LongVisit.lift_hover]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
