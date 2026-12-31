module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Patio
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Greeter

/-!
# Stationary greeting by the desk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Rush
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

theorem greeting (W : Palace S) [W.Installed] [Solo.Desk W] [Solo.Patio W] : Greeter W where
  backs {P a t} v := by
    intro I U d g m k
    have same : ∀ {f : Face}, f.Nonempty → d.Covers f → (P.pulp t).RankDeck f d m :=
      fun n c => ⟨⟨n,k.under,c⟩,k.ok⟩
    have h := v.duty
    refine ⟨?_,P.office_opens t U,?_⟩
    · exact {
        keyed := Solo.Patio.keyed (P.pulp t)
        under := k.under
        ok := k.ok
        fueled := v.toFits.fueled U
        age := fun n c => (same n c).age h.toAwake
        fluid := fun n c => Solo.Patio.fluid v (same n c) }
    intro J V b w far
    exact {
      fitting := v.fits.const V
      wide := far.lim
      done := h.done (far.post (stageStep V))
      finale := h.finale far }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
