module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgebraicTheory

/-!
# Cup products on de Rham theories

The same conventions as `Theory`. Cup and comparison laws are strict,
including associativity and unit (we make no commutativity claim here).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic
variable {R S : Type} [CommRing R] [CommRing S]

namespace Boundary

variable {X : QP R} (D : Boundary X) (v : View R)

lemma rMul_assoc (a b c) :
    (D.mul v).RΓ ((D.mul v).RΓ a b) c = (D.mul v).RΓ a ((D.mul v).RΓ b c) :=
  (D.mul v).RΓ_assoc (D.mul v) (D.mul v) (D.mul v) (fun _ => D.mul_associative v) a b c

lemma rOne_left (a) : (D.mul v).RΓ (D.rOne v) a = a :=
  Sheaf.Γ.ext fun x => (D.mul v).R_unit_left (D.deg_one v) (fun _ => D.one_left v) x (a x)

lemma rOne_right (a) : (D.mul v).RΓ a (D.rOne v) = a :=
  Sheaf.Γ.ext fun x => (D.mul v).R_unit_right
    (t := D.one v) (fun _ => D.one_right v) x (a x)

end Boundary

namespace Alg

variable (R)

/-- Cup product. -/
@[instance_reducible]
def cup : (Alg R).Pair (Alg R) (Alg R) :=
  (View.alg (R := R)).ordinaryCup.rTh

lemma cup_app (X) : (cup R).app X = ((Boundary.none X).mul .alg).RΓ := rfl

lemma cup_bilinear : (cup R).Bilinear R :=
  (LogQP.cup_bilinear (View.alg (R := R))).rTh.pre (LogQP.bare R)

lemma cup_assoc (X x y z) :
    (cup R).app X ((cup R).app X x y) z = (cup R).app X x ((cup R).app X y z) :=
  (Boundary.none X).rMul_assoc .alg x y z

lemma one_cup (X x) : (cup R).app X (one X) x = x :=
  (Boundary.none X).rOne_left .alg x

lemma cup_one (X x) : (cup R).app X x (one X) = x :=
  (Boundary.none X).rOne_right .alg x

end Alg

namespace HolDR

/-- Cup product. -/
@[instance_reducible]
def cup : HolDR.Pair HolDR HolDR :=
  View.analytic.ordinaryCup.rTh

lemma cup_app (X) : cup.app X = ((Boundary.none X).mul .analytic).RΓ := rfl

lemma cup_bilinear : cup.Bilinear ℂ :=
  (LogQP.cup_bilinear View.analytic).rTh.pre (LogQP.bare ℂ)

lemma cup_assoc (X x y z) :
    cup.app X (cup.app X x y) z = cup.app X x (cup.app X y z) :=
  (Boundary.none X).rMul_assoc .analytic x y z

lemma one_cup (X x) : cup.app X (one X) x = x :=
  (Boundary.none X).rOne_left .analytic x

lemma cup_one (X x) : cup.app X x (one X) = x :=
  (Boundary.none X).rOne_right .analytic x

end HolDR

namespace AlgLog

variable (R)

/-- Cup product. -/
@[instance_reducible]
def cup : (AlgLog R).Pair (AlgLog R) (AlgLog R) :=
  (View.alg (R := R)).compactCup.rTh

lemma cup_app (X) : (cup R).app X = (X.D.mul .alg).RΓ := rfl

lemma cup_bilinear : (cup R).Bilinear R :=
  (LogQP.cup_bilinear (View.alg (R := R))).rTh.pre (LogQP.compact R)

lemma cup_assoc (X x y z) :
    (cup R).app X ((cup R).app X x y) z = (cup R).app X x ((cup R).app X y z) :=
  X.D.rMul_assoc .alg x y z

lemma one_cup (X x) : (cup R).app X (one X) x = x :=
  X.D.rOne_left .alg x

lemma cup_one (X x) : (cup R).app X x (one X) = x :=
  X.D.rOne_right .alg x

end AlgLog

namespace HolLog

/-- Cup product. -/
@[instance_reducible]
def cup : HolLog.Pair HolLog HolLog :=
  View.analytic.compactCup.rTh

lemma cup_app (X) : cup.app X = (X.D.mul .analytic).RΓ := rfl

lemma cup_bilinear : cup.Bilinear ℂ :=
  (LogQP.cup_bilinear View.analytic).rTh.pre (LogQP.compact ℂ)

lemma cup_assoc (X x y z) :
    cup.app X (cup.app X x y) z = cup.app X x (cup.app X y z) :=
  X.D.rMul_assoc .analytic x y z

lemma one_cup (X x) : cup.app X (one X) x = x :=
  X.D.rOne_left .analytic x

lemma cup_one (X x) : cup.app X x (one X) = x :=
  X.D.rOne_right .analytic x

end HolLog

namespace Alg

lemma cup_bc (a : R →+* S) :
    (cup R).CommSq ((cup S).pre (QP.baseChange a)) (bc a) (bc a) (bc a) :=
  (LogQP.cup_formsBC a).rTh.pre (LogQP.bare R)

lemma cup_toHol : (cup ℂ).CommSq HolDR.cup toHol toHol toHol :=
  (LogQP.cup_formsHol (.id ℂ)).rTh.pre (LogQP.bare ℂ)

end Alg

namespace AlgLog

lemma cup_bc (a : R →+* S) :
    (cup R).CommSq ((cup S).pre (SNC.baseChange a)) (bc a) (bc a) (bc a) :=
  (LogQP.cup_formsBC a).rTh.pre (LogQP.compact R)

lemma cup_toHol : (cup ℂ).CommSq HolLog.cup toHol toHol toHol :=
  (LogQP.cup_formsHol (.id ℂ)).rTh.pre (LogQP.compact ℂ)

end AlgLog

namespace AlgLog

variable (R)

lemma cup_restrict :
    (cup R).CommSq ((Alg.cup R).pre (SNC.inside R)) (restrict R) (restrict R) (restrict R) :=
  (View.alg (R := R)).cup_restrict.rTh

end AlgLog

namespace HolLog

lemma cup_restrict :
    cup.CommSq (HolDR.cup.pre (SNC.inside ℂ)) restrict restrict restrict :=
  View.analytic.cup_restrict.rTh

end HolLog
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
