import OAI.Geometry.ExoticSphere.Width.SeamCharge
import OAI.Geometry.Skein.AnnularTrace

/-!
A multiplicative quasi-isomorphism to an endomorphism algebra lets a left or right module restrict
to the chosen object.
-/

namespace OAI.CategoryTheory.BigradedDG.EndAlgebra

noncomputable section
open Function Set OAI.Algebra.BigradedComplex OAI.Geometry.Skein BigradedDG TensorCategory
open GradedRetract OAI.Geometry.ExoticSphere.Width.SeamCharge

variable {U : SeamDiagram} {V : UnitalCategory} (D : CutModel V U)

structure DGAlgebra where
 carrier : Type
 [ring : Ring carrier]
 [algebra : _root_.Algebra ℂ carrier]
 differentialAlgebra : Algebra.BigradedComplex.DGAlgebra ℂ carrier
attribute [instance] EndAlgebra.DGAlgebra.ring EndAlgebra.DGAlgebra.algebra
namespace DGAlgebra
variable (V : EndAlgebra.DGAlgebra)

abbrev complex := OneObject.cylinder V.differentialAlgebra

end DGAlgebra

structure EndAction (w : UnitalCategory) (x : w.Obj) (R : EndAlgebra.DGAlgebra) where
 map : BigradedDG.Hom R.complex (w.category.homComplex x x)
 map_one : map (show R.carrier from 1) = w.units.u x
 map_mul (a b : R.carrier) : map (a*b) = (w.category.comp x x x).e (map a) (map b)

variable {R : EndAlgebra.DGAlgebra}

structure EndModel (R : EndAlgebra.DGAlgebra) (V : UnitalCategory) (x : V.Obj) where
 map : EndAction V x R
 quasiIso : map.map.QuasiIso

namespace EndModel
variable {x : V.Obj} (U : EndModel R V x)

attribute [local implicit_reducible] OneObject.index

attribute [local implicit_reducible] Cochain.bundle

def restrictLeftModule {L : BigradedDG.LeftModule V.category} (p : L.Unital V.units) :
    Algebra.BigradedComplex.LeftModule R.differentialAlgebra (L.C x).V where
 toComplex := (L.C x).cx
 act := ((L.act _ _).arg₁ U.map.map).e
 unital y := by
   erw [Pairing.e_arg₁, U.map.map_one]; exact p x y
 assoc a b y := by
   change (L.act x x).e (U.map.map a) ((L.act _ _).e (U.map.map b) y) =
     (L.act _ _).e (U.map.map (a*b)) y
   rw [U.map.map_mul, L.assoc']
 act_mem _ _ _ _ a b := ((L.act _ _).arg₁ U.map.map).deg b a
 leibniz _ _ h y := ((L.act _ _).arg₁ U.map.map).diff h y

def restrictRightModule {L : BigradedDG.RightModule V.category} (p : L.Unital V.units) :
    Algebra.BigradedComplex.RightModule R.differentialAlgebra (L.C x).V where
 toComplex := (L.C x).cx
 act := ((L.act _ _).arg₂ U.map.map).e
 unital y := by
   erw [Pairing.e_arg₂, U.map.map_one]; exact p x y
 assoc y a b := by
   change (L.act x x).e ((L.act _ _).e y (U.map.map a)) (U.map.map b) = (L.act _ _).e y
     (U.map.map (a*b))
   rw [U.map.map_mul, L.assoc']
 act_mem _ _ _ _ a b := ((L.act _ _).arg₂ U.map.map).deg a b
 leibniz _ _ h y := ((L.act _ _).arg₂ U.map.map).diff h y

end EndModel

end

end OAI.CategoryTheory.BigradedDG.EndAlgebra

namespace OAI.CategoryTheory.BigradedDG.EndAlgebra

open Function Set OAI.Algebra.BigradedComplex OAI.Geometry.Skein BigradedDG
  OAI.Geometry.Skein.SeparatingCut
open OAI.Geometry.Skein.AnnularTrace
open OAI.Geometry.ExoticSphere.Width EndAlgebra
open TensorCategory GradedRetract
open OAI.Geometry.ExoticSphere.Width.SeamCharge
noncomputable section

abbrev cylinderCategory (V : UnitalCategory) := CylinderCategory.mk V.category V.units

private abbrev ofCylinderAlgebra (A : AnnularTrace.DGAlgebra) : DGAlgebra := { carrier := A.carrier, differentialAlgebra := A.differentialAlgebra }

def endAlgebra (V : UnitalCategory) (x : V.Obj) :=
  ofCylinderAlgebra ((cylinderCategory V).endAlgebra x)

def identityModel (V : UnitalCategory) (x : V.Obj) : EndModel (endAlgebra V x) V x :=
  ⟨⟨(V.category.homComplex x x).id, rfl, fun _ _ => rfl⟩, CochainMap.quasiIso_id _⟩

variable {R : EndAlgebra.DGAlgebra} {V : UnitalCategory} {v : V.Obj} (S : EndModel R V v)

def includeDegreeZero (V : UnitalCategory) (v : V.Obj) :
    (endAlgebra V v).differentialAlgebra.DegreeZero →ₗ[ℂ] GradedRetract.Hom V v v :=
  (V.category.homComplex v v).includeDegree 0

lemma includeDegreeZero_mul (x y : (endAlgebra V v).differentialAlgebra.DegreeZero) :
    includeDegreeZero V v (x*y) =
    compose V (includeDegreeZero V v x) (includeDegreeZero V v y) := by
  obtain ⟨x, v, rfl⟩ := DGAlgebra.exists_degreeZeroClass x; obtain ⟨y, w, rfl⟩ := DGAlgebra.exists_degreeZeroClass y; rfl

end

end OAI.CategoryTheory.BigradedDG.EndAlgebra
