module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreWindow

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Route
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Experiment.Valid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectScenario
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.PhysicalComes

/-!
# Production theorem (interface)

From the raw core, pulse construction, and optical selection, produce an
experiment satisfying both the formation/concealment and law conclusions.
This is for one fixed background, over the interval (l,1) × disk.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
open Set

open SmoothBranching

class ProduceAPI : Prop where
  experiment : ∃ D ∈ Backdrop.spinning, ∀ {j : ℕ} {w : Law.Payoff} {a : Hearth}
    {l : ℝ} {disk : Set (V 3)} {R : Optics.Run} {S : Optics.Scenario} {f B},
    200 ≤ j →
    a.Valid → a.c.lam = 0 → (∃ k ≥ 100, CoreOut.Cert k a.c) →
    CoreOut.Windowable a.c j → w.Success a.c →
    IsOpen disk → disk.Nonempty → Ioo l 1 ×ˢ disk ⊆ Optics.box 3 →
    R.Reg → S.Valid R l disk →
    (∀ z ∈ Ioo l 1 ×ˢ disk, S.d z ∈ D) →
    (∀ y ∈ disk, a.b.addr a.f.G (S.birthAddress R y) ∈ w.safe) →
    (∀ y ∈ disk, a.b.addr a.f.G (S.address R y) ∈ w.safe) →
    Route a S.d l disk f R.toPatterns B →
    ∃ sol, (Experiment.mk sol S.B S.C).Valid j l disk f ∧
      (Experiment.mk sol S.B S.C).Law w.parameters l disk ∧
      ∀ z ∈ Ioo l 1 ×ˢ disk, ∀ P zeroTT, (B z).Comes P zeroTT →
        HasADM (sol z).g (sol z).R P zeroTT

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
