import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.CategoryTheory.BigradedDG.LeftResolution
import OAI.Geometry.ExoticSphere.Incidence

/-!
Annular closure takes traces of endomorphisms of tensor words in the standard GL₂ representation,
its dual, and determinant powers.
-/

/-! ## End conventions at the cuts -/

namespace OAI.Geometry.Skein.AnnularTrace

open Function OAI.CategoryTheory.BigradedDG OAI.Algebra.BigradedComplex

noncomputable section

structure DGAlgebra where
  carrier : Type
  [ring : Ring carrier]
  [algebra : _root_.Algebra ℂ carrier]
  differentialAlgebra : Algebra.BigradedComplex.DGAlgebra ℂ carrier

attribute [instance] AnnularTrace.DGAlgebra.ring AnnularTrace.DGAlgebra.algebra

abbrev DGAlgebra.of {A : Type} [Ring A] [Algebra ℂ A] (d : Algebra.BigradedComplex.DGAlgebra ℂ A) :
    DGAlgebra :=
  { carrier := A, differentialAlgebra := d }

abbrev DGAlgebraHom (A B : AnnularTrace.DGAlgebra) :=
  DGAlgHom A.differentialAlgebra B.differentialAlgebra

structure CylinderCategory where
  category : Semicategory
  units : category.Units

namespace CylinderCategory

variable (D : CylinderCategory)

abbrev Obj := D.category.Obj

abbrev homComplex := D.category.homComplex

private abbrev endRing (a : D.Obj) : Ring (D.homComplex a a) :=
  { (inferInstance : AddCommGroup (D.homComplex a a)) with
    mul := fun x y => (D.category.comp a a a).e x y
    one := D.units.u a
    left_distrib := fun x y z => ((D.category.comp a a a).e x).map_add y z
    right_distrib := fun x y z => ((D.category.comp a a a).e.flip z).map_add x y
    mul_zero := fun x => map_zero _
    zero_mul := fun x => map_zero ((D.category.comp a a a).e.flip x)
    mul_one := D.units.before a a
    one_mul := D.units.after a a
    mul_assoc := fun x y z => (D.category.assoc' x y z).symm }

def endAlgebra (a : D.Obj) : DGAlgebra := by
  letI r := D.endRing a
  letI m : Module ℂ (D.homComplex a a) := (D.homComplex a a).mod
  letI : Algebra ℂ (D.homComplex a a) := Algebra.ofModule
    (fun t x y => map_smul ((D.category.comp a a a).e.flip y) t x)
    (fun t x y => map_smul ((D.category.comp a a a).e x) t y)
  exact DGAlgebra.of {
    (D.homComplex a a).cx with
    one_mem := D.units.deg a
    mul_mem := @(D.category.comp a a a).deg
    leibniz := @(D.category.comp a a a).diff }

abbrev HomCohomology (a b : D.Obj) := (D.homComplex a b).cx.TotalCohomology

def compCohomology (a b c : D.Obj) :
    D.HomCohomology b c →ₗ[ℂ] D.HomCohomology a b →ₗ[ℂ] D.HomCohomology a c :=
  (D.category.comp a b c).H.e

abbrev HomZero (a b : D.Obj) := (D.homComplex a b).cx.Cohomology (0 : Degree)

def idZero (a : D.Obj) : D.HomZero a a :=
  (D.homComplex a a).cx.cycleClass (i := 0) (D.units.u a) ⟨D.units.deg a, D.units.d a⟩

def compZero (a b c : D.Obj) : D.HomZero b c →ₗ[ℂ] D.HomZero a b →ₗ[ℂ] D.HomZero a c :=
  (((D.compCohomology a b c).compl₁₂ ((D.homComplex b c).cx.includeDegree 0)
        ((D.homComplex a b).cx.includeDegree 0)).compr₂
    ((D.homComplex a c).cx.extractDegree 0))

structure IsoZero (a b : D.Obj) where
  hom : D.HomZero a b
  inv : D.HomZero b a
  inv_comp_hom : D.compZero a b a inv hom = D.idZero a
  hom_comp_inv : D.compZero b a b hom inv = D.idZero b

def endAlgebraHom {a : D.Obj} {A : AnnularTrace.DGAlgebra}
    (f : CochainMap (D.homComplex a a).cx A.differentialAlgebra.toComplex)
    (h : f (D.units.u a) = 1) (composes : ∀ x y : D.homComplex a a,
      f ((D.category.comp a a a).e x y) = f x * f y) : DGAlgebraHom (D.endAlgebra a) A :=
  { toAlgHom := AlgHom.ofLinearMap f.map h composes
    comm := f.comm
    preservesDegree := @(f.preservesDegree) }

end CylinderCategory

end

end OAI.Geometry.Skein.AnnularTrace

/-! ## Coefficient comparison for parallel cores (matrix side) -/

namespace OAI.Geometry.Skein.AnnularTrace

open scoped Matrix Kronecker
open Function

noncomputable section

inductive GL2Word
| trivial | standard | dual | det | detInv | tensor (a b : GL2Word)

abbrev M₂ (S : Type) := Matrix (Fin 2) (Fin 2) S

namespace GL2Word

def weight : GL2Word → ℤ
| trivial => 0
| standard => 1
| dual => -1
| det => 2
| detInv => -2
| tensor a b => weight a + weight b

abbrev standardDual := tensor standard dual

abbrev BasisIndex : GL2Word → Type
| trivial => Fin 1
| standard => Fin 2
| dual => Fin 2
| det => Fin 1
| detInv => Fin 1
| tensor a b => BasisIndex a × BasisIndex b

instance fintypeBasisIndex : ∀ a : GL2Word, Fintype a.BasisIndex
| trivial | det | detInv => inferInstanceAs (Fintype (Fin 1))
| standard | dual => inferInstanceAs (Fintype (Fin 2))
| tensor a b =>
  let _ := fintypeBasisIndex a
  let _ := fintypeBasisIndex b
  inferInstanceAs (Fintype (BasisIndex a × BasisIndex b))

instance decidableEqBasisIndex : ∀ a : GL2Word, DecidableEq a.BasisIndex
| trivial | det | detInv => inferInstanceAs (DecidableEq (Fin 1))
| standard | dual => inferInstanceAs (DecidableEq (Fin 2))
| tensor a b =>
  let _ := decidableEqBasisIndex a
  let _ := decidableEqBasisIndex b
  inferInstanceAs (DecidableEq (BasisIndex a × BasisIndex b))

abbrev HomMatrix (S : Type) (a b : GL2Word) := Matrix (BasisIndex b) (BasisIndex a) S

variable {S : Type} [CommRing S]

def determinant (g : (M₂ S)ˣ) : Sˣ := Units.map Matrix.detMonoidHom g

def action (g : (M₂ S)ˣ) : ∀ c : GL2Word, HomMatrix S c c
| trivial => 1
| standard => g.val
| dual => (g⁻¹).val.transpose
| det => (determinant g).val • 1
| detInv => ((determinant g)⁻¹).val • 1
| tensor a b => Matrix.kronecker (action g a) (action g b)

def IntertwinesOver (S : Type) [CommRing S] [Algebra ℂ S] (a b : GL2Word) (u : HomMatrix ℂ a b) :=
  ∀ g : (M₂ S)ˣ, u.map (algebraMap ℂ S)*action g a = action g b*u.map (algebraMap ℂ S)

def Intertwines (a b : GL2Word) (u : HomMatrix ℂ a b) :=
  ∀ (S : Type) [CommRing S] [Algebra ℂ S], IntertwinesOver S a b u

end GL2Word

end

end OAI.Geometry.Skein.AnnularTrace

/-! ## Local geometric *inputs* to calibration, and the trace computation -/

namespace OAI.Geometry.Skein.AnnularTrace

open scoped Matrix Kronecker Function
open Function OAI.Algebra.BigradedComplex

noncomputable section

open GL2Word hiding trivial

/-- The local parallel-core comparison. -/
structure CoreRepresentation where
  category : CylinderCategory
  obj : GL2Word → category.Obj
  matrix (a b) : category.HomZero (obj a) (obj b) →ₗ[ℂ] GL2Word.HomMatrix ℂ a b
  intertwines_matrix {a b} (x) : Intertwines a b (matrix a b x)
  matrix_injective (a b) : Injective (matrix a b)
  exists_of_intertwines {a b f} (h : Intertwines a b f) : ∃ x, matrix a b x = f
  matrix_id a : matrix a a (category.idZero (obj a)) = 1
  matrix_comp a b c (x y) :
    matrix a c (category.compZero (obj a) (obj b) (obj c) y x) = matrix b c y * matrix a b x
  tensor {a b c d} : category.HomZero (obj a) (obj b)→ₗ[ℂ] category.HomZero (obj c) (obj d)→ₗ[ℂ]
    category.HomZero (obj (GL2Word.tensor a c)) (obj (GL2Word.tensor b d))
  matrix_tensor {a b c d} (x : category.HomZero (obj a) (obj b)) (y : category.HomZero (obj c) (obj d)) :
    matrix (GL2Word.tensor a c) (GL2Word.tensor b d) (tensor x y) = matrix a b x ⊗ₖ matrix c d y

namespace CoreRepresentation
variable (P : CoreRepresentation)

abbrev Coupon (a b : GL2Word) := P.category.HomZero (P.obj a) (P.obj b)

abbrev idCoupon (a : GL2Word) := P.category.idZero (P.obj a)

end CoreRepresentation

/-- Chosen (unlifted) enhanced torus band. -/
structure AnnularClosure (P : CoreRepresentation) where
  category : CylinderCategory
  empty : category.Obj
  close (a : P.category.Obj) : P.category.HomCohomology a a →ₗ[ℂ] (category.endAlgebra empty).differentialAlgebra.CohomologyRing
  close_mem {a x i} : x ∈ (P.category.homComplex a a).cx.cohomologyGrading.component i →
    close a x ∈ (category.endAlgebra empty).differentialAlgebra.ringGrading.component i
  closeZero (a : P.category.Obj) : P.category.HomZero a a →ₗ[ℂ] (category.endAlgebra empty).differentialAlgebra.DegreeZero
  close_incl a x : close a ((P.category.homComplex a a).cx.includeDegree 0 x) = DGAlgebra.DegreeZero.inclusion _ (closeZero a x)
  cyclic {a b : P.category.Obj} (x : P.category.HomZero a b) (y : P.category.HomZero b a) :
    closeZero a (P.category.compZero a b a y x) = closeZero b (P.category.compZero b a b x y)
  close_tensor {a b : GL2Word} (x : P.Coupon a a) (y : P.Coupon b b) :
    closeZero (P.obj a) x * closeZero (P.obj b) y = closeZero (P.obj (GL2Word.tensor a b)) (P.tensor x y)
  close_trivial : closeZero _ (P.idCoupon .trivial) = 1

namespace AnnularClosure
variable {P : CoreRepresentation} (A : AnnularClosure P)

abbrev endAlgebra := A.category.endAlgebra A.empty

end AnnularClosure

end

end OAI.Geometry.Skein.AnnularTrace

/-! ## Through lifts -/

namespace OAI.Geometry.Skein.AnnularTrace

noncomputable section
open Function OAI.Algebra.BigradedComplex
open scoped DirectSum

/-- Use on a (possibly cone-filled) seam or on a band. -/
structure PhaseCover (U : CylinderCategory) (e : U.Obj) where
  category : CylinderCategory
  Deck : Type
  [group : AddCommGroup Deck]
  [decidableEqDeck : DecidableEq Deck]
  vacuum : Deck → category.Obj
  forget (a b : Deck) : CochainMap (category.homComplex (vacuum a) (vacuum b)).cx (U.homComplex e e).cx
  forget_id a : forget a a (category.units.u (vacuum a)) = U.units.u e
  forget_comp (a b c) (y x) :
    forget a c ((category.category.comp (vacuum a) (vacuum b) (vacuum c)).e y x) =
      (U.category.comp e e e).e (forget b c y) (forget a b x)
  bijective_orbitMap (a i) : Bijective (DirectSum.toModule ℂ Deck ((U.homComplex e e).cx.Cohomology i)
    (fun b => (forget a b).cohomologyMap i))

attribute [instance] PhaseCover.group PhaseCover.decidableEqDeck

namespace PhaseCover
variable {U : CylinderCategory} {e : U.Obj} (L : PhaseCover U e)

abbrev endAlgebra (a : L.Deck) := L.category.endAlgebra (L.vacuum a)

abbrev baseAlgebra := L.endAlgebra 0

def forgetAlgebraHom (a : L.Deck) : DGAlgebraHom (L.endAlgebra a) (U.endAlgebra e) :=
  L.category.endAlgebraHom (A := U.endAlgebra e) (L.forget a a) (L.forget_id a)
    (L.forget_comp a a a)

end PhaseCover

open GL2Word hiding trivial
open OAI.Algebra.BigradedComplex.DGAlgebra (DegreeZero)

structure LiftedClosure {P : CoreRepresentation} (A : AnnularClosure P) where
  cover : PhaseCover A.category A.empty
  closeZero (a : GL2Word) : weight a = 0 → P.Coupon a a →ₗ[ℂ] cover.baseAlgebra.differentialAlgebra.DegreeZero
  forget_close (a) (w : weight a = 0) (x) : (cover.forgetAlgebraHom 0).degreeZeroHom (closeZero a w x) = A.closeZero _ x

namespace LiftedClosure
variable {P : CoreRepresentation} {A : AnnularClosure P} (L : LiftedClosure A)

abbrev endAlgebra := L.cover.baseAlgebra

end LiftedClosure

end

end OAI.Geometry.Skein.AnnularTrace

/-!
## DG conventions for slot actions

Central sewing uses the following notions of chain homotopy and centrality.
-/

namespace OAI.Geometry.Skein.AnnularTrace

noncomputable section
open OAI.Algebra.BigradedComplex Function
open scoped DirectSum

variable {A B C : AnnularTrace.DGAlgebra}

def ChainHomotopic (f g : DGAlgebraHom A B) : Prop := ∃ u : A.carrier →ₗ[ℂ] B.carrier,
   (∀ ⦃i x⦄, x ∈ A.differentialAlgebra.component i → u x ∈ B.differentialAlgebra.component
       (i-step)) ∧ ∀ x : A.carrier, B.differentialAlgebra.d (u x)+u (A.differentialAlgebra.d x) =
     g.toAlgHom x-f.toAlgHom x

/-- Boundary slide of homogeneous cycles, before any localization. -/
def EvenCentral (f : DGAlgebraHom A B) :=
  ∀ i, sign ℂ i = 1 → ∀ x ∈ A.differentialAlgebra.cycles i, ∀ j y, y ∈
    B.differentialAlgebra.cycles j →
    f.toAlgHom x*y-y*f.toAlgHom x ∈ B.differentialAlgebra.boundaries (i+j)

end

end OAI.Geometry.Skein.AnnularTrace
