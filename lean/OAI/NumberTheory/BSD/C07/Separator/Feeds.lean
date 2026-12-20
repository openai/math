module

public import OAI.NumberTheory.BSD.C07.Trial.Reading
public import OAI.NumberTheory.BSD.C07.Profile.Masks
public import OAI.NumberTheory.BSD.C07.Separator.Billed

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Masks
open C07.Trial OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} {pr : Set Nat.Primes} {x : RDiag A pr}

/-- The raw masks agree with readings that have the cost estimate. -/
def Feeds (M : Masks x ⊤) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ B : Box,
    ∃ (C : Ctx B (x.slot B B.m).DCut) (O : Reading C),
      O.IsUnit ∧
      (∀ {b : Box} (hb : b ≤ B), C.slot b = toDual (x.res hb B.m).fiber.ker) ∧
      (∀ s, MeasurableSet s → O.D.Represents (toDual (M.mask B B.m s)) (O.z ⁻¹' s)) ∧
      ∀ i : Index, Billed K B (x.slot B B.m) i.1.1 (C.hit (C.batch i))

end OAI.NumberTheory.BSD.Masks
