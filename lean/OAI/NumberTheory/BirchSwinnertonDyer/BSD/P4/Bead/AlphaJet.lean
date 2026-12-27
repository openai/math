module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaAccess

/-!
# Finite comparison for scalar lifts — API

The formal scalar action is compatible with the jet action
via a small square-zero coefficient ring. This allows comparison
of points in schemes with coefficients in both `Formal` and `GJet`.
In particular, the actions agree on algebraic numbers.
The formal augmentation ideal lowers the short-layer filtration.

Multiplicity `τ` one or two.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Common.Hodge Log P5.Lie
variable {C : Context} (B : Bead C) (p : Nat.Primes) (τ : ℕ)

def finiteFormalMap : Formal →ₙₐ[ℚ] End ((B.S τ).finite p) :=
  let Φ := (Raw.baseChange (C.R.af p)).mapEndRingHom (B.S τ).rational
  (Φ.toRatAlgHom : End _ →ₙₐ[ℚ] End _).comp (B.formalMap τ)

@[simp] theorem finiteFormalMap_apply (z) :
    (B.finiteFormalMap p τ z).coeHom = (B.formal z τ).toFinite p := rfl

/-- Restrict scalars. -/
def jetQ : GJet p τ →ₙₐ[ℚ] End ((B.S τ).finite p) :=
  let t : GJet p τ →ₐ[ℚ] End ((B.S τ).finite p) := (B.jet p τ).toRingHom.toRatAlgHom
  t

theorem jetQ_apply (x) : B.jetQ p τ x = B.jet p τ x := rfl

variable {τ}

/-- Joint realization of the two actions. -/
theorem formal_jet [NeZero τ] (h : τ = 1 ∨ τ = 2) :
    ∃ P : FormalPhase ((GJet.res p τ).toRingHom.toRatAlgHom) (GJet.embed p τ),
      P.Compatible (B.finiteFormalMap p τ) (B.jetQ p τ) := by
  rw [finiteFormalMap, formalMap_impl]; exact AlphaImpl.phase B p h

theorem alpha_jet (h : τ = 1 ∨ τ = 2) (x) :
    (B.alpha x τ).toFinite p = (B.jet p τ (GJet.embed p τ x)).coeHom := by
  have : NeZero τ := ⟨by omega⟩
  obtain ⟨P, r, hr, hr'⟩ := B.formal_jet p h
  rw [alpha_eq, ← finiteFormalMap_apply, ← hr, P.canon, hr', jetQ_apply]

theorem formal_nil {z} (hz : Formal.res z = 0) : B.formal z = 0 := by
  rw [formal_impl]; exact AlphaImpl.formal_nil B hz

@[reassoc] theorem incH_formal_nil {z} (hz : Formal.res z = 0) :
    B.incH.rational ≫ B.formal z 2 = 0 := by
  rw [formal_impl]; exact AlphaImpl.incH_formal_nil B hz

@[reassoc] theorem formal_nil_short {z} (hz : Formal.res z = 0) :
    B.formal z 2 ≫ B.shortS.rational = 0 := by
  rw [formal_short, formal_nil B hz, Limits.comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
