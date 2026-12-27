module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pantry.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry

/-!
# Restricted torsion of projected Bloch: access

Rewrite the amount via the internal projector and the selected plant.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec Abelian Ports _root_.CategoryTheory CategoryTheory Common Relative
open scoped TensorProduct

lemma center_iff (B : Basin) (S : Finset Nat.Primes)
    (A : AV ℚ) (b : A.spec.Coeff) (τ : ℝ) :
    pantry.center (machine B) S A.spec A.spec_isAV b τ ↔
      ∃ (hs : Guarded S) (hg : Entry S A.G.primary),
        let U := plant B S hs
        let G := present A.G hg
        Restricted (U.ambient G)
          (U.lane G G (cofTensor (endAsHom (A.Gact (coeffEquiv _ b))))) τ := by
  rw [← lift_eq A b]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
