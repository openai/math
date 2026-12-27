module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DRCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Alg.PerImpl

/-!
# Algebraic periods

Period transformation from algebraic de Rham to Betti for quasi-projective
diagrams. Constructed via comparison of forms with smooth forms followed
by smooth period comparison.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Sing

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {D E K : Dia (QP R)} {k l : ℤ}
variable {C C' : Dia (SNC R)} {X Y Z : QP R} {P Q : SNC R}
variable {r s : R →+* ℂ}

namespace Alg

noncomputable def period (r : R →+* ℂ) :
    (Alg R).Route ((Sing ℂ).pre (QP.ptFunctor r)) := by
  exact Actual.period r

theorem period_semilinear (r : R →+* ℂ) : (period r).Semilinear r := by
  exact Actual.period_semilinear r

theorem period_comp (a : R →+* S) (b : S →+* ℂ) :
    period (b.comp a) = ((period b).pre (QP.baseChange a)).comp (bc a).route := by
  exact Actual.period_comp a b

theorem period_cup (r : R →+* ℂ) :
    (cup R).Transport ((tCup ℂ).pre (QP.ptFunctor r))
      (period r) (period r) (period r) := by
  exact Actual.period_cup r

theorem period_one (r : R →+* ℂ) (X : QP R) :
    (period r).vertex X X.dOne = bOne (X.pt r) ℂ := by
  exact Actual.period_one r X

theorem period_conj (D : Dia (QP R)) (h : (starRingEnd ℂ).comp r = s) (x) :
    (D.ptConj h).hom.B ℂ ((period s).ev D x) =
      (D.pt r).extB (starRingEnd ℂ) ((period r).ev D x) := by
  exact Actual.period_conj D h x

end Alg

namespace Dia

/-- Period map. -/
@[expose, instance_reducible]
def per (D : Dia (QP R)) (r : R →+* ℂ) :
    D.dR.Hom ((D.pt r).B ℂ) :=
  (Alg.period r).ev D

lemma per_dR (f : D.Hom E k) (r : R →+* ℂ) (x) :
    D.per r (f.dR x) = (f.pt r).B ℂ (E.per r x) :=
  (Alg.period r).natural f x

variable (D E)

lemma per_semilinear (r : R →+* ℂ) : (D.per r).Semilinear r :=
  Alg.period_semilinear r D

@[simp] lemma per_smul (r : R →+* ℂ) (t : R) (x) :
    D.per r (t • x) = r t • D.per r x :=
  D.per_semilinear r t x

lemma per_extDR (a : R →+* S) (b : S →+* ℂ) (x) :
    (D.bc a).per b (D.extDR a x) = D.per (b.comp a) x :=
  congrArg (fun g => g.ev D x) (Alg.period_comp a b).symm

lemma ptTransport_per (h : r = s) (x) :
    (D.ptTransport h).hom.B ℂ (D.per s x) = D.per r x := by
  subst s; simp

lemma ptConj_per (h : (starRingEnd ℂ).comp r = s) (x) :
    (D.ptConj h).hom.B ℂ (D.per s x) = (D.pt r).extB (starRingEnd ℂ) (D.per r x) :=
  Alg.period_conj D h x

lemma per_dCup (r : R →+* ℂ) (x y) :
    (D.tensor E).per r (D.dCup E x y) = D.ptCup E r ℂ (D.per r x) (E.per r y) :=
  Alg.period_cup r D E x y

end Dia

namespace QP

/-- Period map. -/
@[expose, instance_reducible]
def per (X : QP R) (r : R →+* ℂ) : X.dR.Hom (Betti (X.pt r) ℂ) :=
  (Alg.period r).vertex X

lemma per_dR (f : X ⟶ Y) (r : R →+* ℂ) (x) :
    X.per r (f.dR x) = bPull (f.pt r).hom.continuous ℂ (Y.per r x) :=
  (Alg.period r).vertex_natural f x

variable (X)

lemma per_semilinear (r : R →+* ℂ) : (X.per r).Semilinear r :=
  Alg.period_semilinear r (.of X)

@[simp] lemma per_smul (r : R →+* ℂ) (t : R) (x) :
    X.per r (t • x) = r t • X.per r x :=
  X.per_semilinear r t x

lemma per_extDR (a : R →+* S) (b : S →+* ℂ) (x) :
    (X.bc a).per b (X.extDR a x) = X.per (b.comp a) x :=
  (Dia.of X).per_extDR a b x

lemma ptTransport_per (h : r = s) (x) :
    bPull ((ptTransport h).hom.app X).hom.continuous ℂ (X.per s x) = X.per r x :=
  (Dia.of X).ptTransport_per h x

lemma ptConj_per (h : (starRingEnd ℂ).comp r = s) (x) :
    bPull ((ptConj h).hom.app X).hom.continuous ℂ (X.per s x) =
      bCoeff _ (starRingEnd ℂ).toAddMonoidHom (X.per r x) :=
  (Dia.of X).ptConj_per h x

@[simp] lemma per_dOne (r : R →+* ℂ) : X.per r X.dOne = bOne (X.pt r) ℂ :=
  Alg.period_one r X

lemma per_dCup (r : R →+* ℂ) (x y) :
    X.per r (X.dCup x y) = bCup (X.pt r) ℂ (X.per r x) (X.per r y) :=
  (Alg.period_cup r).vertex X x y

end QP

lemma Dia.per_of (X : QP R) (r : R →+* ℂ) :
    (of X).per r = X.per r := rfl

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
