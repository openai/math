module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LogQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamily.SheafFamilyR

/-!
# Algebraic and holomorphic de Rham theories

Definitions, unary maps, units.

These are short wrappers on logarithmic forms families and their derived
global sections. The common source is `LogQP.forms v` over
non-necessarily-proper strict normal crossings pairs; this file provides
the four Theory-facing APIs (ordinary vs log, algebraic vs holomorphic).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev View.analytic : View ℂ := .hol (.id ℂ)

section
variable (R)

/-- Algebraic de Rham. -/
@[instance_reducible]
def Alg : Theory (QP R) :=
  (View.alg (R := R)).ordinary.rTh

/-- Holomorphic de Rham. -/
@[instance_reducible]
def HolDR : Theory (QP ℂ) :=
  View.analytic.ordinary.rTh

/-- Algebraic logarithmic de Rham. -/
@[instance_reducible]
def AlgLog : Theory (SNC R) :=
  (View.alg (R := R)).compact.rTh

/-- Holomorphic logarithmic de Rham. -/
@[instance_reducible]
def HolLog : Theory (SNC ℂ) :=
  View.analytic.compact.rTh

end

namespace Boundary

variable {X : QP R}

/-- Unit hypersection. -/
abbrev rOne (D : Boundary X) (v : View R) : (D.forms v).RΓ :=
  (D.forms v).η.Γ (D.one v)

lemma deg_rOne (D : Boundary X) (v : View R) : (D.forms v).RΓ.Deg 0 (D.rOne v) :=
  DG.Hom.deg₀ _ (D.deg_one v)

lemma cycle_rOne (D : Boundary X) (v : View R) : (D.forms v).RΓ.Cycle (D.rOne v) :=
  DG.Hom.cycle _ (D.cycle_one v)

lemma Acts.rOne {Y : QP S} {D : Boundary X} {E : Boundary Y}
    {v : View R} {w : View S} {u} {g : (D.forms v).Map u (E.forms w)} {L}
    (h : Acts g L) : g.RΓ (D.rOne v) = E.rOne w := by
  rw [Boundary.rOne, Sheaf.Map.RΓ_η, h.one]

lemma rBC_id (D : Boundary X) :
    (D.formsBC (.id R)).RΓ = (D.forms .alg).RΓ.id :=
  (congrArg Sheaf.Map.RΓ D.formsBC_id).trans (Sheaf.Map.RΓ_id _)

lemma rBC_comp (D : Boundary X) (a : R →+* S) (b : S →+* T) :
    (D.formsBC (b.comp a)).RΓ =
      ((D.bc a).formsBC b).RΓ.comp (D.formsBC a).RΓ :=
  (congrArg Sheaf.Map.RΓ (D.formsBC_comp a b)).trans (Sheaf.Map.RΓ_comp _ _)

end Boundary

namespace Alg

instance (X) : Module R ((Alg R).obj X) :=
  (inferInstance : Module R ((View.alg (R := R)).ordinary.rTh.obj X))

instance : (Alg R).Linear R :=
  (inferInstance : (View.alg (R := R)).ordinary.rTh.Linear R)

lemma obj_eq (X) : (Alg R).obj X = ((Boundary.none X).forms .alg).RΓ := rfl

lemma pull_eq {X Y : QP R} (f : X ⟶ Y) :
    (Alg R).pull f = ((Boundary.none X).formsPull _ .alg f (Boundary.mapsTo_none _ _)).RΓ := rfl

lemma ge (X) : ((Alg R).obj X).GE 0 :=
  ((Boundary.none X).forms_ge .alg).RΓ

@[instance_reducible]
def one (X) : (Alg R).obj X := (Boundary.none X).rOne .alg

lemma deg_one (X) : ((Alg R).obj X).Deg 0 (one X) :=
  (Boundary.none X).deg_rOne .alg

lemma cycle_one (X) : ((Alg R).obj X).Cycle (one X) :=
  (Boundary.none X).cycle_rOne .alg

lemma pull_one {X Y} (f : X ⟶ Y) : (Alg R).pull f (one Y) = one X :=
  ((Boundary.none X).actsPull _ .alg f (Boundary.mapsTo_none _ _)).rOne

end Alg

namespace HolDR

instance (X) : Module ℂ (HolDR.obj X) :=
  (inferInstance : Module ℂ (View.analytic.ordinary.rTh.obj X))

instance : HolDR.Linear ℂ :=
  (inferInstance : View.analytic.ordinary.rTh.Linear ℂ)

lemma obj_eq (X) : HolDR.obj X = ((Boundary.none X).forms .analytic).RΓ := rfl

lemma pull_eq {X Y : QP ℂ} (f : X ⟶ Y) :
    HolDR.pull f = ((Boundary.none X).formsPull _ .analytic f (Boundary.mapsTo_none _ _)).RΓ := rfl

lemma ge (X) : (HolDR.obj X).GE 0 :=
  ((Boundary.none X).forms_ge .analytic).RΓ

@[instance_reducible]
def one (X) : HolDR.obj X := (Boundary.none X).rOne .analytic

lemma deg_one (X) : (HolDR.obj X).Deg 0 (one X) :=
  (Boundary.none X).deg_rOne .analytic

lemma cycle_one (X) : (HolDR.obj X).Cycle (one X) :=
  (Boundary.none X).cycle_rOne .analytic

lemma pull_one {X Y} (f : X ⟶ Y) : HolDR.pull f (one Y) = one X :=
  ((Boundary.none X).actsPull _ .analytic f (Boundary.mapsTo_none _ _)).rOne

end HolDR

namespace AlgLog

instance (X) : Module R ((AlgLog R).obj X) :=
  (inferInstance : Module R ((View.alg (R := R)).compact.rTh.obj X))

instance : (AlgLog R).Linear R :=
  (inferInstance : (View.alg (R := R)).compact.rTh.Linear R)

lemma obj_eq (X) : (AlgLog R).obj X = (X.D.forms .alg).RΓ := rfl

lemma pull_eq {X Y : SNC R} (f : X ⟶ Y) :
    (AlgLog R).pull f = (X.D.formsPull _ .alg _ f.mapsTo).RΓ := rfl

lemma ge (X) : ((AlgLog R).obj X).GE 0 :=
  (X.D.forms_ge .alg).RΓ

@[instance_reducible]
def one (X) : (AlgLog R).obj X := X.D.rOne .alg

lemma deg_one (X) : ((AlgLog R).obj X).Deg 0 (one X) :=
  X.D.deg_rOne .alg

lemma cycle_one (X) : ((AlgLog R).obj X).Cycle (one X) :=
  X.D.cycle_rOne .alg

lemma pull_one {X Y} (f : X ⟶ Y) : (AlgLog R).pull f (one Y) = one X :=
  (X.D.actsPull _ .alg _ f.mapsTo).rOne

end AlgLog

namespace HolLog

instance (X) : Module ℂ (HolLog.obj X) :=
  (inferInstance : Module ℂ (View.analytic.compact.rTh.obj X))

instance : HolLog.Linear ℂ :=
  (inferInstance : View.analytic.compact.rTh.Linear ℂ)

lemma obj_eq (X) : HolLog.obj X = (X.D.forms .analytic).RΓ := rfl

lemma pull_eq {X Y : SNC ℂ} (f : X ⟶ Y) :
    HolLog.pull f = (X.D.formsPull _ .analytic _ f.mapsTo).RΓ := rfl

lemma ge (X) : (HolLog.obj X).GE 0 :=
  (X.D.forms_ge .analytic).RΓ

@[instance_reducible]
def one (X) : HolLog.obj X := X.D.rOne .analytic

lemma deg_one (X) : (HolLog.obj X).Deg 0 (one X) :=
  X.D.deg_rOne .analytic

lemma cycle_one (X) : (HolLog.obj X).Cycle (one X) :=
  X.D.cycle_rOne .analytic

lemma pull_one {X Y} (f : X ⟶ Y) : HolLog.pull f (one Y) = one X :=
  (X.D.actsPull _ .analytic _ f.mapsTo).rOne

end HolLog

lemma Theory.Hom.app_ext {C : Type*} [Category* C] {T U : Theory C} {k}
    {f g : T.Hom U k} (h : ∀ X, f.app X = g.app X) : f = g :=
  Theory.Hom.ext (fun X x => by rw [h X])

namespace Alg

variable (a : R →+* S)

/-- Base change. -/
@[instance_reducible]
def bc : (Alg R).Hom ((Alg S).pre (QP.baseChange a)) :=
  (LogQP.formsBC a).rTh.pre (LogQP.bare R)

lemma bc_app (X) : (bc a).app X = ((Boundary.none X).formsBC a).RΓ := rfl

lemma bc_semilinear : (bc a).Semilinear a :=
  fun X => ((Boundary.none X).formsBC_semilinear a).RΓ

lemma bc_one (X) : (bc a).app X (one X) = one (X.bc a) :=
  ((Boundary.none X).actsBC a).rOne

lemma bc_id : bc (.id R) = (Alg R).id :=
  Theory.Hom.app_ext (fun X => (Boundary.none X).rBC_id)

lemma bc_comp (b : S →+* T) :
    bc (b.comp a) = ((bc b).pre (QP.baseChange a)).comp (bc a) :=
  Theory.Hom.app_ext (fun X => (Boundary.none X).rBC_comp a b)

end Alg

namespace AlgLog

variable (a : R →+* S)

/-- Base change. -/
@[instance_reducible]
def bc : (AlgLog R).Hom ((AlgLog S).pre (SNC.baseChange a)) :=
  (LogQP.formsBC a).rTh.pre (LogQP.compact R)

lemma bc_app (X) : (bc a).app X = (X.D.formsBC a).RΓ := rfl

lemma bc_semilinear : (bc a).Semilinear a :=
  fun X => (X.D.formsBC_semilinear a).RΓ

lemma bc_one (X) : (bc a).app X (one X) = one (X.bc a) :=
  (X.D.actsBC a).rOne

end AlgLog

namespace AlgLog

variable (R)

/-- Restriction to the interior. -/
@[instance_reducible]
def restrict : (AlgLog R).Hom ((Alg R).pre (SNC.inside R)) :=
  (View.alg (R := R)).restrict.rTh

lemma restrict_linear : (restrict R).Linear R :=
  (View.alg (R := R)).restrict_linear.rTh

lemma restrict_app (K) :
    (restrict R).app K =
      ((Boundary.none K.U).formsPull _ .alg K.j K.good.mapsTo).RΓ :=
  rfl

lemma restrict_one (K) :
    (restrict R).app K (one K) = Alg.one K.U :=
  ((Boundary.none K.U).actsPull _ .alg K.j K.good.mapsTo).rOne

end AlgLog

namespace HolLog

/-- Restriction to the interior. -/
@[instance_reducible]
def restrict : HolLog.Hom (HolDR.pre (SNC.inside ℂ)) :=
  View.analytic.restrict.rTh

lemma restrict_linear : restrict.Linear ℂ :=
  View.analytic.restrict_linear.rTh

lemma restrict_app (K) :
    restrict.app K =
      ((Boundary.none K.U).formsPull _ .analytic K.j K.good.mapsTo).RΓ :=
  rfl

lemma restrict_one (K) :
    restrict.app K (one K) = HolDR.one K.U :=
  ((Boundary.none K.U).actsPull _ .analytic K.j K.good.mapsTo).rOne

end HolLog

namespace Alg

/-- Passage to holomorphic forms. -/
@[instance_reducible]
def toHol : (Alg ℂ).Hom HolDR :=
  (LogQP.formsHol (.id ℂ)).rTh.pre (LogQP.bare ℂ)

lemma toHol_app (X) : toHol.app X = ((Boundary.none X).formsHol (.id ℂ)).RΓ := rfl

lemma toHol_linear : toHol.Linear ℂ :=
  fun X => ((Boundary.none X).formsHol_semilinear (.id ℂ)).RΓ

lemma toHol_one (X) : toHol.app X (one X) = HolDR.one X :=
  ((Boundary.none X).actsHol (.id ℂ)).rOne

end Alg

namespace AlgLog

/-- Passage to holomorphic forms. -/
@[instance_reducible]
def toHol : (AlgLog ℂ).Hom HolLog :=
  (LogQP.formsHol (.id ℂ)).rTh.pre (LogQP.compact ℂ)

lemma toHol_app (X) : toHol.app X = (X.D.formsHol (.id ℂ)).RΓ := rfl

lemma toHol_linear : toHol.Linear ℂ :=
  fun X => (X.D.formsHol_semilinear (.id ℂ)).RΓ

lemma toHol_one (X) : toHol.app X (one X) = HolLog.one X :=
  (X.D.actsHol (.id ℂ)).rOne

end AlgLog

namespace AlgLog

lemma bc_restrict (a : R →+* S) :
    ((Alg.bc a).pre (SNC.inside R)).comp (restrict R) =
      ((restrict S).pre (SNC.baseChange a)).comp (bc a) :=
  Theory.Hom.ext fun K =>
    (LogQP.formsBC a).rTh.natural ((LogQP.incl R).app K)

lemma toHol_restrict :
    (Alg.toHol.pre (SNC.inside ℂ)).comp (restrict ℂ) =
      HolLog.restrict.comp toHol :=
  Theory.Hom.ext fun K =>
    (LogQP.formsHol (.id ℂ)).rTh.natural ((LogQP.incl ℂ).app K)

end AlgLog
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
