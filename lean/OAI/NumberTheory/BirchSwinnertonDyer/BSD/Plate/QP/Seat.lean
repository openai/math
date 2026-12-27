module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs

/-!
# Sections and complex endpoints
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common
open scoped Common.Analytic

variable {R R' : Type} [CommRing R] [CommRing R']
variable {k : Type} [Field k]

namespace QP

/-- A strict section. -/
abbrev Seat (X : QP R) := trivial R ⟶ X

@[instance_reducible] def seat (X : QP R) (x : X.space.pt (.id R)) : X.Seat :=
  (trivial R).const x

/-- The complex point of a strict section. -/
@[instance_reducible] def Hom.tip {X : QP R} (x : trivial R ⟶ X) (e : R →+* ℂ) : X.pt e :=
  x.hom.app e ()

lemma tip_seat (X : QP R) (x : X.space.pt (.id R)) (e : R →+* ℂ) :
    (X.seat x).tip e = X.space.map e rfl x := rfl

@[simp] lemma tip_seat_id (X : QP ℂ) (x : X.space.pt (.id ℂ)) :
    (X.seat x).tip (.id ℂ) = x := X.space.map_id x

lemma tip_bc {X : QP R} (x : X.Seat) (i : R →+* R') (e : R' →+* ℂ) :
    (x.bc i).tip e = x.tip (e.comp i) := rfl

end QP

namespace QP

abbrev AffCurve (X : QP k) := X.space.IsAffineCurve

instance (X : QP k) [X.AffCurve] {l : Type} [Field l] (i : k →+* l) :
    (X.bc i).AffCurve := inferInstanceAs (X.space.bc i).IsAffineCurve

lemma Hom.tip_comp {X Y : QP R} (x : X.Seat) (f : X ⟶ Y) (e : R →+* ℂ) :
    (x ≫ f).tip e = f.pt e (x.tip e) := rfl


lemma tip_injective (X : QP ℂ) :
    Function.Injective (fun x : X.Seat => x.tip (.id ℂ)) := by
  exact X.trivialHomEquiv.injective

end QP

lemma QP.seat_surjective (X : QP R) : Function.Surjective X.seat :=
  X.trivialHomEquiv.symm.surjective

lemma QP.Hom.tip_eq {X Y : QP R} (f : X ⟶ Y)
    {x : X.Seat} {y : Y.Seat} (h : x ≫ f = y) (e : R →+* ℂ) :
    f.pt e (x.tip e) = y.tip e := by rw [← h, tip_comp]

/-- The path module at specified complex realization. -/
abbrev QP.tPath (X : QP R) (e : R →+* ℂ) (d : ℕ) (x y : X.Seat) :=
  TruncPath.P ℚ d (x.tip e) (y.tip e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
