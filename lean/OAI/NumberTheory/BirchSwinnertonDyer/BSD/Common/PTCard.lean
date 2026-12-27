module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cartier
public import Mathlib.NumberTheory.Padics.PadicNumbers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ForgetAb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Euler

/-!
# The Euler characteristic and top degree
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory

variable {R : Type} [CommRing R]

namespace CRep

lemma card_ab_H {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : CRep R G) (i : ℤ) : Nat.card (M.ab.H i) = Nat.card (M.H i) :=
  Nat.card_congr (M.HAb i).toLinearEquiv.toEquiv

section Local
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (M : CRep R (GalAbs F)) [DiscreteTopology M] [Finite M]

lemma euler_local (p : Nat.Primes) [NormedAlgebra ℚ_[p] F] :
    (Nat.card (M.H 0) : ℝ) * Nat.card (M.H 2) =
      ‖(Nat.card M : F)‖ ^ Module.finrank ℚ_[p] F * Nat.card (M.H 1) := by
  rw [← M.card_ab_H, ← M.card_ab_H 2, ← M.card_ab_H 1]
  exact eulerLocal p M.ab

lemma card_H_local_two_hom {n : ℕ} [NeZero n] (k : KilledBy n M) :
    Nat.card (M.H 2) = Nat.card (M.ab ⟶ muRep F n) := by
  rw [← card_ab_H, card_H_local_two M.ab (n := n) k]
  exact Nat.card_congr ((M.ab.cartier _).h0Equiv.toEquiv.trans
    (M.ab.cartierInvariants _).toEquiv)

end Local
end CRep

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} {n : ℕ}

namespace CRep
variable (M : CRep R (GalS K S)) (r : Ref K)

lemma card_ab_Hc (i : ℤ) : Nat.card (M.ab.Hc r i) = Nat.card (M.Hc r i) :=
  Nat.card_congr (M.HcAb r i).toLinearEquiv.toEquiv

variable [DiscreteTopology M]

/-- The compactly supported Euler product is one. -/
lemma euler_compact (h : Admissible S M) :
    Nat.card (M.Hc r 1) * Nat.card (M.Hc r 3) = Nat.card (M.Hc r 2) := by
  rw [← M.card_ab_Hc, ← M.card_ab_Hc r 3, ← M.card_ab_Hc r 2]
  exact eulerCompact M.ab h r

variable [Finite M]

lemma card_Hc_three_hom (hn : SupportedOn S n) (k : KilledBy n M) :
    Nat.card (M.Hc r 3) = Nat.card (M.ab ⟶ muS K n hn) := by
  rw [← card_ab_Hc, card_Hc_three M.ab r hn k]
  exact Nat.card_congr ((M.ab.cartier _).h0Equiv.toEquiv.trans
    (M.ab.cartierInvariants _).toEquiv)

lemma card_Hc_three_hom_abs (hn : SupportedOn S n) (k : KilledBy n M) :
    Nat.card (M.Hc r 3) = Nat.card (M.absGal.ab ⟶ muRep K n) := by
  rw [card_Hc_three_hom M r hn k]
  exact Nat.card_congr ({
    toFun := Hom.absGal
    invFun := ofRes (X := M.ab) (Y := muS K n hn) (GalS.proj K S) (GalRam.proj_surjective K S)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  } : (M.ab ⟶ muS K n hn) ≃ (M.absGal.ab ⟶ muRep K n))

end CRep

lemma muS.card_Hc_three (hn : SupportedOn S n) (r : Ref K) :
    Nat.card ((muS K n hn).Hc r 3) = n := by
  let Y := muS K n hn
  have : NeZero n := ⟨hn.ne_zero⟩
  have h : CyclicOf n Y := ⟨hn.ne_zero, inferInstance, muS.card ..⟩
  have : Nat.card ((Y.cartier Y).H 0) = Nat.card (Y ⟶ Y) :=
    Nat.card_congr ((Y.cartier Y).h0Equiv.toEquiv.trans (Y.cartierInvariants Y).toEquiv)
  exact (Y.card_Hc_three r hn h.killed).trans (this.trans (CRep.card_end_cyclic h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
