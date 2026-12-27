module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Linked
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.MapOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.PathBuild

/-!
# The path realization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

/-! ## The path cord -/

section
open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]

namespace QP

@[no_expose] noncomputable def pathKit
    (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d : ℕ) (x y : X.Seat) :
    Cord.Kit (geo b) (fun v => X.tPath (arch (b v)) d x y) := by
  exact ((Bar.Reader.std x y).build b d).choose

variable (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d : ℕ) (x y : X.Seat)

/-- Realization on the truncated path module from x to y. -/
abbrev path : Cord (geo b) :=
  (X.pathKit b d x y).cord

abbrev pathQ (X : QP ℚ) [X.Linked] (d : ℕ) (x y : X.Seat) : Cord meshQ :=
  X.path placeQ d x y

end QP

end

/-! ## Point transport on paths -/

section
open Common TruncPath Mesh
open scoped Common.Analytic

variable {k V : Type} [Field k]


namespace QP

variable {R S : Type} [CommRing R] [CommRing S] {r s : R →+* ℂ}

lemma tip_transport {X : QP R} (x : X.Seat) (h : r = s) :
    (ptTransport h).hom.app X (x.tip r) = x.tip s := by
  subst s
  rw [ptTransport_rfl]
  rfl

@[instance_reducible] def pathTransport (X : QP R) (h : r = s) (d : ℕ) (x y : X.Seat) :
    X.tPath r d x y ≃ₗ[ℚ] X.tPath s d x y :=
  mapEquiv (TopCat.homeoOfIso ((ptTransport h).app X))
    (tip_transport x h) (tip_transport y h)


variable (X : QP R) (h : r = s) (d : ℕ) (x y : X.Seat)

lemma pathTransport_apply (p) :
    X.pathTransport h d x y p =
      mapTo ((ptTransport h).hom.app X).hom (tip_transport x h) (tip_transport y h) p := rfl

lemma pathTransport_rfl :
    X.pathTransport (r := r) rfl d x y = LinearEquiv.refl .. := by
  ext p : 1
  exact mapTo_id (by rw [ptTransport_rfl]; intro; rfl) p

/-- Covariant version of the base-change seam. -/
@[instance_reducible] def pathSeam (φ : R →+* S) {a : S →+* Qbar} {b : R →+* Qbar}
    (h : a.comp φ = b) (d : ℕ) (x y : X.Seat) :
    (X.bc φ).tPath (arch a) d (x.bc φ) (y.bc φ) ≃ₗ[ℚ] X.tPath (arch b) d x y :=
  X.pathTransport (congrArg arch h) d x y

end QP

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
