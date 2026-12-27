module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CrossPerfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Luff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cup

/-!
# Twisted duality for elliptic coefficients
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Common

namespace EC

open P4 _root_.Matrix Matrix

variable (E : EC ℚ) (q p : Nat.Primes)

/-- The local pairing. -/
@[expose] def cofPairAt : CRep.Pair (E.cof.atPrime q p).V (E.cof.atPrime q p).V
    (tateQ ℚ_[q] p 1) :=
  let h : Coeff.CrossZ p E.cof E.cof (E.luff.castInt ℤ_[p]) := E.luff_act p
  h.pairQAt (K := ℚ_[q]) (ratPlace q).prolong.toRingHom

lemma luff_cast_det (R : Type) [CommRing R] :
    (E.luff.castInt R).det = 1 := by
  change ((Int.castRingHom R).mapMatrix E.luff).det = 1
  rw [← RingHom.map_det, E.det_luff, map_one]

lemma cofPairAt_apply (x y) :
    (E.cofPairAt q p).map x y = x ⬝ᵥ E.luff.castInt ℚ_[p] *ᵥ y := by
  let f := algebraMap ℤ_[p] ℚ_[p]
  change x ⬝ᵥ ((E.luff.castInt ℤ_[p]).map f) *ᵥ y = _
  rw [show (E.luff.castInt ℤ_[p]).map f = E.luff.castInt ℚ_[p] by ext; simp]

lemma cofPairAt_perfect : (E.cofPairAt q p).PerfectOn
    (E.cof.atPrime q p).zLattice (E.cof.atPrime q p).zLattice := by
  have h : Coeff.CrossZ p E.cof E.cof (E.luff.castInt ℤ_[p]) := E.luff_act p
  exact h.perfectAt (K := ℚ_[q]) (by rw [E.luff_cast_det]; exact isUnit_one)
    (ratPlace q).prolong.toRingHom

def selfDualAt : (E.cof.atPrime q p).V ≅ (E.cof.atPrime q p).V.tateDual p :=
  (E.cofPairAt q p).tateDualIso (E.cofPairAt_perfect q p).bijective

end EC

namespace CRep.Pair

variable {K : Type} [Field K] {p : Nat.Primes}
    {V X : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] X] [IsModuleTopology ℚ_[p] X]

open scoped BSD.ModuleTop

/-- Twisted duality, when the base is self-dual. -/
def dualTwistIso (P : Pair V V (tateQ K p 1))
    (h : Function.Bijective P.map) (n : ℤ)
    (i : X ≅ V.tateTwist p n) : X.tateDual p ≅ V.tateTwist p (-n) := by
  let e : X ≃ₗ[ℚ_[p]] V := (forgetModule.mapIso i).toLinearEquiv
  have he g y : e (X.ρ g y) = tateChar K p ℚ_[p] n g • V.ρ g (e y) :=
    i.hom.comm g y
  let j : V ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] X :=
    (LinearEquiv.ofBijective P.map h).trans e.dualMap
  let Q : Pair (V.tateTwist p (-n)) X (tateQ K p 1) := {
    map := j
    comm g x y := by
      change P.map (tateChar K p ℚ_[p] (-n) g • V.ρ g x) (e (X.ρ g y)) = _
      rw [map_smul, he, LinearMap.smul_apply, map_smul, smul_smul,
        ← tateChar_add, neg_add_cancel, tateChar_zero, one_smul, P.comm]
      rfl
    cont := IsModuleTopology.continuous_bilinear_of_finite_left _
  }
  exact (Q.tateDualIso j.bijective).symm

end CRep.Pair

namespace EC

variable (E : EC ℚ) (q p : Nat.Primes)

def dualTwist {X : CRep ℚ_[p] (GalAbs ℚ_[q])}
    [Module.Finite ℚ_[p] X] [IsModuleTopology ℚ_[p] X] (n : ℤ)
    (i : X ≅ (E.cof.atPrime q p).V.tateTwist p n) :
    X.tateDual p ≅ (E.cof.atPrime q p).V.tateTwist p (-n) :=
  (E.cofPairAt q p).dualTwistIso (E.cofPairAt_perfect q p).bijective n i

end EC

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
