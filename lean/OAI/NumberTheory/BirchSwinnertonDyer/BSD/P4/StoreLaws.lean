module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WardCrystal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Rain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Integral crystalline basis

Existence, and integral chart comparison on beads.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Module Filter

variable {C : Context} {V : Primary} {p : Nat.Primes} {τ : ℕ}
  {e : Basis V.obj.ι ℚ_[p] (V.dR p)}

namespace Bead

lemma crystal (B : Bead C) (he : V.CrystalBasis e) (ht : τ ≤ (p : ℕ)) :
    (B.jetD V p τ).IntegralAt (C.R.fi p) e ∧
    (B.jetN V p τ).IntegralAt (C.R.fi p) e.dualBasis := by
  exact Result.crystal B he ht

end Bead
namespace Primary

lemma exists_crystalBasis (h : (V.obj.localRep p).IsCris) :
    ∃ e : Basis V.obj.ι ℚ_[p] (V.dR p), V.CrystalBasis e := by
  exact Vapor.exists_crystalBasis V h

lemma eventually_crystalBasis (V : Primary) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∃ e : Basis V.obj.ι ℚ_[p] (V.dR p), V.CrystalBasis e := by
  filter_upwards [V.eventually_goodAt] with p hp
  exact exists_crystalBasis hp.isCris

end Primary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
