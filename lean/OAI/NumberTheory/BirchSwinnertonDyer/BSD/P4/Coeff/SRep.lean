module
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp

/-!
# Coefficients realized on a restricted Galois group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Common
open scoped _root_.Matrix
namespace Coeff

variable (X Y : Coeff) (S : Finset Nat.Primes) (p : Nat.Primes)

/-- Galois module in the fixed coordinates. -/
abbrev rep := (X.matRep p).toCRep

/-- Unramified outside S (for one realization). -/
def Small : Prop :=
  (X.rep p).UnramOutside S

/-- Realization on the restricted Galois group. -/
abbrev repS {S : Finset Nat.Primes} {p : Nat.Primes} (h : X.Small S p) :
    CRep ℤ_[p] (GalS ℚ S) :=
  (X.rep p).descend h

variable {X Y S}

abbrev Hom.rep (f : X ⟶ Y) : X.rep p ⟶ Y.rep p :=
  (f.isEquivariant.matRep p).hom


variable {p}

abbrev Hom.repS (f : X ⟶ Y) (hx : X.Small S p) (hy : Y.Small S p) :
    X.repS hx ⟶ Y.repS hy :=
  (f.rep p).descend hx hy

lemma loc_repS (hx : X.Small S p) (q : Nat.Primes) :
    (X.repS hx).loc (Ref.canon ℚ) (.finite (ratPlace q)) =
      (X.atPrime q p).toCRep := rfl

/-- Archimedean lattice. -/
abbrev archRep (X : Coeff) (p : Nat.Primes) :=
  (X.rep p).res ratInf.loc

private lemma conj_apply (x : X.ι → ℤ_[p]) :
    (X.archRep p).ρ ratInf.localConj x = (X.conj.castInt ℤ_[p]) *ᵥ x := by
  change X.act p ratInf.conj *ᵥ x = _
  rw [IPlace.ratInf_conj,X.act_conj]

lemma invariance_iff (x : X.ι → ℤ_[p]) :
    (∀ σ, (X.archRep p).ρ σ x = x) ↔ X.conj.castInt ℤ_[p] *ᵥ x = x := by
  rw [← conj_apply]
  refine ⟨fun h => h _,fun h σ => ?_⟩
  rcases ratInf.local_eq_or σ with rfl | rfl
  · rw [map_one];rfl
  · exact h

lemma invariant_cast (x : X.ι → ℤ) (h : X.conj *ᵥ x = x) :
    ∀ σ, (X.archRep p).ρ σ (fun i => (x i : ℤ_[p])) = fun i => (x i : ℤ_[p]) := by
  rw [invariance_iff]
  funext i
  simp [Matrix.mulVec, dotProduct, ← Int.cast_mul, ← Int.cast_sum]
  exact congrFun h i

end Coeff
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
