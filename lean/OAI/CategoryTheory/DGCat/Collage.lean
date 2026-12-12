import OAI.CategoryTheory.DG.DGCat.Limits

/-!
A bimodule supplies the morphisms between the two components of its collage.
-/

namespace OAI.CategoryTheory

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section

namespace DGCat.Collage

private def subsingletonComplex (ζ : Type) [AddCommGroup ζ] [Module ℂ ζ] [Subsingleton ζ] :
    Cochain :=
  Cochain.zeroDifferential (show Grading ℂ ζ from ⟨fun _ => 0, fun _ _ => Subsingleton.elim ..,
        fun _ _ _ _ => Subsingleton.elim .., fun _ _ b x => b 0 x (Subsingleton.elim ..)⟩)

private def zeroComplex : Cochain := subsingletonComplex ↥(⊥ : Submodule ℂ ℂ)
local instance : Subsingleton zeroComplex.V := inferInstanceAs (Subsingleton (⊥ : Submodule ℂ ℂ))

private def zeroPair (C D E : Cochain) : Pairing C D E where
 e := 0
 deg := by intros; exact Submodule.zero_mem _
 diff := by intros; simp

variable {A B : DGCategory} (P : Bimodule A.toSemicategory B.toSemicategory)

private abbrev Objects := A.Obj ⊕ B.Obj

private def homComplex : Objects (A := A) (B := B) → Objects (A := A) (B := B) → Cochain
 | .inl x, .inl y => A.homComplex x y
 | .inl x, .inr y => P.C x y
 | .inr _, .inl _ => zeroComplex
 | .inr x, .inr y => B.homComplex x y

private def comp :
    ∀ (x y z : Objects (A := A) (B := B)), Pairing (homComplex P y z) (homComplex P x y)
      (homComplex P x z)
 | .inl x,.inl y,.inl z => A.comp x y z
 | .inr x,.inr y,.inr z => B.comp x y z
 | .inl x,.inr y,.inr z => P.leftAct x y z
 | .inl x,.inl y,.inr z => P.rightAct x y z
 | _,_,_ => zeroPair ..

private lemma assoc :
    ∀ (x y z w : Objects (A := A) (B := B)) (a b c), (comp P x z w).e a ((comp P x y z).e b c) =
      (comp P x y w).e ((comp P y z w).e a b) c
 | .inl x,.inl y,.inl z,.inl t,a,b,c=> A.assoc' a b c
 | .inl x,.inl y,.inl z,.inr t,a,b,c=> P.assocRight t ..
 | .inl x,.inl y,.inr z,.inl t,a,b,c=> (DFunLike.congr_fun (map_zero (A.comp x y t).e) c).symm
 | .inl x,.inl y,.inr z,.inr t,a,b,c=> (P.assoc' a b c).symm
 | .inl x,.inr y,.inl z,.inl t,a,b,c=> map_zero ((A.comp x z t).e a)
 | .inl x,.inr y,.inl z,.inr t,a,b,c=> by
    change ((P.rightAct x z t).e a) (0 : A.homComplex x z) =
      ((P.leftAct x y t).e (0 : B.homComplex y t)) c
    exact (map_zero ((P.rightAct x z t).e a)).trans (DFunLike.congr_fun
        (map_zero (P.leftAct x y t).e) c).symm
 | .inl x,.inr y,.inr z,.inl t,a,b,c=> rfl
 | .inl x,.inr y,.inr z,.inr t,a,b,c=> P.assocLeft x ..
 | .inr x,.inl y,.inl z,.inl t,a,b,c=> show _ = (show zeroComplex from _) from Subsingleton.elim (α:=zeroComplex.V) _ _
 | .inr x,.inl y,.inl z,.inr t,a,b,c=> rfl
 | .inr x,.inl y,.inr z,.inl t,a,b,c=> show _ = (show zeroComplex from _) from Subsingleton.elim (α:=zeroComplex.V) _ _
 | .inr x,.inl y,.inr z,.inr t,a,b,c=> map_zero ((B.comp x z t).e a)
 | .inr x,.inr y,.inl z,.inl t,a,b,c=> show _ = (show zeroComplex from _) from Subsingleton.elim (α:=zeroComplex.V) _ _
 | .inr x,.inr y,.inl z,.inr t,a,b,c=> (DFunLike.congr_fun (map_zero (B.comp x y t).e) c).symm
 | .inr x,.inr y,.inr z,.inl t,a,b,c=> show _ = (show zeroComplex from _) from Subsingleton.elim (α:=zeroComplex.V) _ _
 | .inr x,.inr y,.inr z,.inr t,a,b,c=> B.assoc' a b c

private abbrev identity : ∀ x : Objects (A := A) (B := B), (homComplex P x x).V
 | .inl x => A.unit x
 | .inr x => B.unit x

def category (p : P.Unital A.units B.units) : DGCategory where
 Obj := A.Obj ⊕ B.Obj
 homComplex := homComplex P
 comp := comp P
 assoc' := assoc P _ _ _ _
 units := {
  u := identity P
  deg := fun x=> by cases x <;> first| exact A.units.deg _| exact B.units.deg _
  d := fun x=> by cases x <;> first| exact A.units.d _| exact B.units.d _
  before := fun x y c => by
   cases x <;> cases y
   · exact A.id_comp c
   · exact p.a _ _ c
   · exact Subsingleton.elim (α := zeroComplex.V) _ _
   · exact B.id_comp c
  after := fun x y c => by
   cases x <;> cases y
   · exact A.comp_id c
   · exact p.b _ _ c
   · exact Subsingleton.elim (α := zeroComplex.V) _ _
   · exact B.comp_id c }

variable (p : P.Unital A.units B.units)

def inl : DGFunctor A (category P p) where
 obj := Sum.inl
 map x y := (A.homComplex x y).id
 map_unit _ := rfl
 map_comp _ _ := rfl

def inr : DGFunctor B (category P p) where
 obj := Sum.inr
 map x y := (B.homComplex x y).id
 map_unit _ := rfl
 map_comp _ _ := rfl

end DGCat.Collage

namespace BigradedDG.Morita.Bimodule

open DGCat.Collage

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
variable (P : Morita.Bimodule A B)

def collage : IndexedCategory (J ⊕ I) :=
  IndexedCategory.ofCategory (category (A := B.toCategory) (B := A.toCategory) P.underlying
      P.unital)

def targetInclusion : DGFunctor B P.collage :=
  inl (A := B.toCategory) (B := A.toCategory) P.underlying P.unital

def sourceInclusion : DGFunctor A P.collage :=
  inr (A := B.toCategory) (B := A.toCategory) P.underlying P.unital

lemma targetInclusion_h {j j'} (x : B.cohomHom j j') :
    (toQuasiFunctor P.targetInclusion).mapCohomology x = x := by
  rw [toQuasiFunctor_cohomology]; obtain ⟨x, h, rfl⟩ := (B.homComplex ..).surj x; rfl

lemma sourceInclusion_h {i i'} (x : A.cohomHom i i') :
    (toQuasiFunctor P.sourceInclusion).mapCohomology x = x := by
  rw [toQuasiFunctor_cohomology]; obtain ⟨x, h, rfl⟩ := (A.homComplex ..).surj x; rfl

end BigradedDG.Morita.Bimodule

end

end OAI.CategoryTheory
