module

public import OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound
public import OAI.NumberTheory.EffectiveVojta.Transfer.Northcott
public import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianLimit
public import OAI.NumberTheory.EffectiveVojta.Transfer.RationalJacobianBound
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTransfer

/-!
# Transferring the Jacobian and bounded height estimates

Starting with the integer Jacobian bound, form the rational estimate and
its limit in a Galois extension. Descent gives the Jacobian estimate
over the internal number field. Galois invariance also reduces the
bounded height assertion to the rational case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

/-- From the integer Jacobian estimate to transfer. -/
def transfer_of_integerJacobianBound (h : Jacobian.IntegerJacobianBound) : ArithmeticEvent := by
  intro C F _ _
  let X := Extension.chosen F
  event_upwards [X.bounded, nf .rat, nf X.N, nfHom F X.N, nfHom .rat X.N,
    Galois.symmetry F X.N, markers X.N, Northcott.rational C,
    rationalLogJacobianBound h, hasLimits X.N]
    with M hb _ _ _ _ sym marker rat jac limits
  intro _ _
  have symm (hd : ∃ n : ℕ, M.degree F ≤ n) := sym (hb hd)
  constructor
  · exact numberFieldJacobianBound_of_limits (fun hd => ⟨symm hd, marker (hb hd)⟩) (limits jac)
  · intro hd
    obtain ⟨S⟩ := symm hd
    exact Northcott.algebraic rat S

end OAI.NumberTheory.EffectiveVojta.Transfer
