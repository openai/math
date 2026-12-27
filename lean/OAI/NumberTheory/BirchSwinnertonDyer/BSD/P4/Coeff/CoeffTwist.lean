module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops

/-!
# Local realization of Tate twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open BSD.Common

lemma cyc_loc_ratPlace (p ℓ : Nat.Primes) (g : GalAbs ℚ_[p]) :
    cyc ℚ ℓ ((ratPlace p).loc g) = cyc _ ℓ g :=
  (cyc_restrict ℓ g _ (ratPlace p).prolong.toRingHom
    (fun x => ((Place.finite (ratPlace p)).loc_apply g x).symm)).symm

lemma localRep_twist (A : Coeff) (p : Nat.Primes) :
    A.twist.localRep p = (A.localRep p).tateTwist := by
  apply MatRep.ext
  intro g
  rw [MatRep.tateTwist_act, atPrime_act, twist_act, cyc_loc_ratPlace]
  rfl

lemma localRep_cartier (A : Coeff) (p : Nat.Primes) :
    A.cartier.localRep p = (A.localRep p).cartier :=
  localRep_twist A.dual p

lemma localRep_tate (p : Nat.Primes) :
    tate.localRep p = MatRep.tate p Unit :=
  localRep_twist unit p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
