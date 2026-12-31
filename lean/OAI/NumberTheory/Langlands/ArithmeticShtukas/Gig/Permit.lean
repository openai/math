module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Reign

/-!
# The policy from annual reign

Login at the actual plate is a width-independent part of hearth
service. The sticker buyer uses exactly ignition and high crowns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Oasis Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

lemma permit {R : Rig s o l} {D : Daylight S}
    (warm : R.plate.Warm (B.fuel S))
    (reign : ∀ g : Dial l a, Reign D R g) :
    Policy o (l := l) (a := a) D R.ask where
  login := by
    intro I U d f T under season valid
    exact (warm.hearth (e := fun _ => 1) season (.of_forall fun _ => le_rfl)).can under valid
  sell := by
    intro I U w g ok _ t focal hi
    exact ⟨(reign g).crown ok ⟨focal,hi⟩,
      ((reign g).gate.opens ok).ignite ⟨focal,hi⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
