module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Depths on measured ultralimits (API)

In a measured step with balanced input lengths converging to length at the
step, there is an induced depth structure, transferring both depth and
annihilator. Here we do not assume central depth scalars.

Statement of the construction.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Depths

universe u v

variable [Serre.Available.{max u v}]

namespace ULPlan

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
    [∀ i, Depths (C i)] (P : ULPlan U C)

/-- Transfer of depth subobjects. -/
structure PreservesDepth [Depths P.cat] : Prop where
  sub_D (t : ℝ) (X : P.cat) : P.sub X (fun i => D t (X.rep i)) = D t X
  sub_K (t : ℝ) (X : P.cat) : P.sub X (fun i => K t (X.rep i)) = K t X

end ULPlan

-- The two universe parameters occur separately in the class fields.
set_option linter.checkUnivs false in
/-- Statement: depth steps in a balanced finite-length setting. -/
class DepthStepping : Prop where
  exists_depths {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
      [∀ i, Depths (C i)] (P : ULPlan U C) [P.FiniteMass]
      (ℓ : ∀ i, Length (C i) ℝ)
      (balance : ∀ i, (ℓ i).Balanced)
      (length : P.Transfers ℓ (len P.cat)) :
      ∃ _ : Depths P.cat, P.PreservesDepth ∧ (len P.cat).Balanced

end OAI.NumberTheory.Langlands
