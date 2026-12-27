module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl

/-!
# Lie of a smooth group scheme
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {R : Type} [CommRing R] (G : GS R) [G.IsSmooth]

theorem lie_finite_projective :
    Module.Finite R G.Lie ∧ Module.Projective R G.Lie := by
  exact Impl.lie_finite_projective G

theorem isBaseChange_lieExtend (S : Type) [CommRing S] [Algebra R S] :
    IsBaseChange S (G.lieExtend S) := by
  exact Impl.isBaseChange_lieExtend G S

instance : Module.Finite R G.Lie := G.lie_finite_projective.1

instance : Module.Projective R G.Lie := G.lie_finite_projective.2

instance (priority := low) {A : Type*} [CommSemiring A] [Algebra A R] [Module.Finite A R] :
    Module.Finite A G.Lie := Module.Finite.trans R G.Lie

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
