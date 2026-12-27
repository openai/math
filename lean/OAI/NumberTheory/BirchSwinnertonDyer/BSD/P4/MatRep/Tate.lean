module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Char
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs

/-!
# Local Tate twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (X : LocalRep p ι) (Y : LocalRep p κ)

/-- Local cyclotomic character. -/
def tateChar (p : Nat.Primes) : GalAbs ℚ_[p] →ₜ* ℤ_[p] :=
  ⟨(Units.coeHom _).comp (cyc _ p), Units.continuous_val.comp (cyc_continuous ..)⟩

/-- Tate twist. -/
def tateTwist : LocalRep p ι := X.twist (tateChar p)

variable (p ι) in
/-- Copies of the Tate line. -/
def tate : LocalRep p ι := (triv _ _ _).tateTwist

/-- Cartier dual. -/
def cartier : LocalRep p ι := X.dual.tateTwist

lemma tateTwist_act (g : GalAbs ℚ_[p]) :
    X.tateTwist.act g = (cyc _ p g : ℤ_[p]) • X.act g := rfl

lemma tate_act (g : GalAbs ℚ_[p]) :
    (tate p ι).act g = (cyc _ p g : ℤ_[p]) • 1 := rfl

lemma cartier_cartier : X.cartier.cartier = X :=
  (X.dual.twist_dual_twist _).trans X.dual_dual

variable {X Y} {A : Matrix κ ι ℤ_[p]}

lemma IsEquivariant.tateTwist (h : X.IsEquivariant Y A) :
    X.tateTwist.IsEquivariant Y.tateTwist A :=
  h.twist _

lemma IsEquivariant.cartier (h : X.IsEquivariant Y A) :
    Y.cartier.IsEquivariant X.cartier A.transpose :=
  h.dual.tateTwist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
