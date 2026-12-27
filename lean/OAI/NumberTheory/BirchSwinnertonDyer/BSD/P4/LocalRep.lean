module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

/-!
# Local matrix representations at p
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.Common CategoryTheory

/-- Local continuous p-adic representation in lattice coordinates. -/
abbrev LocalRep (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  MatRep ℤ_[p] (GalAbs ℚ_[p]) ι

namespace MatRep

variable {p : Nat.Primes} {G H ι κ : Type}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (X : MatRep ℤ_[p] G ι) (Y : MatRep ℤ_[p] G κ)

/-- Rationalization. -/
def rational : MatRep ℚ_[p] G ι := X.map (algebraMap ℤ_[p] ℚ_[p]) continuous_subtype_val

/-- Associated p-adic representation. -/
abbrev V : CRep ℚ_[p] G := X.rational.toCRep

lemma rational_act (g : G) : X.rational.act g = (X.act g).map (algebraMap ℤ_[p] ℚ_[p]) := rfl

lemma rational_res (ρ : H →ₜ* G) : (X.res ρ).rational = X.rational.res ρ := rfl

lemma res_V (ρ : H →ₜ* G) : (X.res ρ).V = X.V.res ρ := rfl

lemma rational_tensor : (X.tensor Y).rational = X.rational.tensor Y.rational :=
  X.map_tensor Y _ _

lemma rational_sum : (X.sum Y).rational = X.rational.sum Y.rational := X.map_sum Y _ _

lemma rational_dual [ContinuousInv G] : X.dual.rational = X.rational.dual := X.map_dual _ _

lemma rational_triv : (triv ℤ_[p] G ι).rational = triv ℚ_[p] G ι := map_triv _ _

variable {X Y} {A : Matrix κ ι ℤ_[p]}

lemma IsEquivariant.rational (h : X.IsEquivariant Y A) :
    X.rational.IsEquivariant Y.rational (A.map (algebraMap ℤ_[p] ℚ_[p])) :=
  h.map _ _

/-- Rational morphism corresponding to an equivariant integral matrix. -/
abbrev IsEquivariant.Vhom (h : X.IsEquivariant Y A) : X.V ⟶ Y.V := h.rational.hom

end MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
