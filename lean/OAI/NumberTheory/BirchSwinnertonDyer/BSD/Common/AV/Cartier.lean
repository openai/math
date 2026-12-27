module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IsKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochChar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CartierVp

/-!
# Cartier duality at finite and Tate levels

This file states the existential forms used downstream.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct BSD.ModuleTop

namespace BSD.Common

variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
variable (A : AV K)

open GS

/-- Equivariant characters of the torsion, in terms of divisions on the dual. -/
theorem AV.bloch_character (q : ι → A.dual.pts K) (n : ℕ) [NeZero n] :
    Nonempty (
     {χ : ntors ((A.bloch q).pts (AlgebraicClosure K)) n →+
         (Gm K).pts (AlgebraicClosure K) //
       ∀ (σ : GalAbs K) x y, σ • x.val = y.val → σ • χ x = χ y}
     ≃
     {d : (ι → ZMod n) × A.dual.pts K //
       n • d.2 = ∑ j, (d.1 j).val • q j}) := by
  exact ⟨A.blochCharFixedEquiv q n⟩

variable [DecidableEq ι] (p : Nat.Primes)
variable {Y : GS K} [Y.IsSemiAV] {u : splitTorus K ι ⟶ Y} {v : Y ⟶ A.toGS}

/-- Dual-to-line exact sequence. Its extension columns are Kummer. -/
theorem AV.cartier_vp (h : SmoothExact u v)
    {L : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] L] [IsModuleTopology ℚ_[p] L]
    (e : (Gm K).VpRep p ≅ L) :
    let X := (Y.VpRep p).linHom L
    ∃ (i : A.dual.VpRep p ⟶ X)
      (π : X ⟶ CRep.of (Representation.trivial ℚ_[p] (GalAbs K)
        (ι → ℚ_[p])) continuous_snd),
      CRep.StrictSES i π ∧
      ∀ j : ι, ∃ (y : A.dual.pts K) (τ : GalAbs K → A.dual.Tp p) (z : X),
        A.dual.IsKummer p y τ ∧ π z = Pi.single j (1 : ℚ_[p]) ∧
        ∀ g, X.ρ g z - z = i ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] τ g) := by
  exact Cartier.vp A p h e

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
