module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs

/-!
# Interface for compatibility at crystalline places over ℚ

See the [applications at crystalline places](../Cris.lean).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common.GS

open Hodge

variable (G : GS ℚ) [G.FiniteType] [G.IsSmooth] (p : Nat.Primes)

/-- Local rational Tate module at the coefficient prime. -/
abbrev localVpRep : CRep ℚ_[p] (Gp p) :=
  (G.bc (algebraMap ℚ ℚ_[p])).VpRep p

/-- Action of an endomorphism on local crystalline periods. -/
abbrev mapCris (f : G ⟶ G) :
    Module.End ℚ_[p] (Cris (base p) (G.localVpRep p)) :=
  Cris.map (base p) ((f.bc (algebraMap ℚ ℚ_[p])).onVpRep p)

/-- Crystalline Frobenius on periods of the local rational Tate module. -/
abbrev phi : Module.End ℚ_[p] (Cris (base p) (G.localVpRep p)) :=
  Cris.phi (base p) (G.localVpRep p)

/-- Crystallinity, compatibility including all mixed traces, and semisimplicity. -/
structure CrisCompatible : Prop where
  isCris : IsCris (base p) (G.localVpRep p)
  euler [FiniteDimensional ℚ_[p] (Cris (base p) (G.localVpRep p))] [Algebra ℚ_[p] ℂ] :
    G.euler (ratPlace p) = (G.phi p).charpoly.map (algebraMap ℚ_[p] ℂ)
  mixed [Algebra ℚ_[p] ℂ] (n : ℕ) (f : End G) :
    G.mixedTrace (ratPlace p) n ((1 : ℂ) ⊗ₜ f) =
      algebraMap ℚ_[p] ℂ (LinearMap.trace _ _ (G.mapCris p f * G.phi p ^ n))
  semisimple : ∃ P : Polynomial ℚ, P.Separable ∧
    Polynomial.aeval (G.phi p) (P.map (algebraMap ℚ ℚ_[p])) = 0

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
