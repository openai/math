module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Firmament
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact

/-!
# Run on arithmetic inputs

Theory of bounded finite and integral coefficients. Finiteness of
cohomology, and completeness of the reduction tower (`Settled`),
for arm and compact cochains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {p : Nat.Primes}

section Scope
variable {E : Type*} [Category* E] [Preadditive E] {X : Bd E} {a b : ℤ}

/-- Support on [a,b]. -/
def Scope (X : Bd E) (a b : ℤ) : Prop :=
  ∀ i, i < a ∨ b < i → IsZero (X.obj.X i)

lemma Scope.map {E' : Type*} [Category* E'] [Preadditive E']
    (h : Scope X a b) (F : E ⥤ E') [F.Additive] :
    Scope ((Bd.map F).obj X) a b :=
  fun i hi ↦ F.map_isZero (h i hi)

lemma Scope.hull {D : Type*} [Category* D] [Abelian D]
    (h : Scope X a b) (A : Engine E D) :
    Hull (A.bi.obj X.obj) a b :=
  fun i hi ↦ A.F.map_isZero (h i hi)

lemma Scope.ge (h : Scope X a b) : X.obj.IsStrictlyGE a :=
  (isStrictlyGE_iff _ _).mpr fun i hi ↦ h i (.inl hi)

lemma exists_scope (X : Bd E) : ∃ a b, Scope X a b := by
  obtain ⟨a,b,xa,xb⟩ := X.bounded
  exact ⟨a,b,fun i hi ↦ hi.elim (X.obj.isZero_of_isStrictlyGE a i ·)
    (X.obj.isZero_of_isStrictlyLE b i ·)⟩

end Scope

variable (K S R p)

/-- Finite bounded coefficients. -/
abbrev FiniteBd := Bd (EFin K S R)

/-- Lattice bounded coefficients. -/
abbrev LatticeBd := Bd (LRep p (GalS K S))

variable {K S R p}

section Finite
variable (A : Engine (Domain K S R) (Modules R))

/-- Total functor, restricted to finite coefficients. -/
abbrev runFin := Bd.map (EFin.incl K S R) ⋙ A.run

/-- Finiteness at finite coefficients. -/
def FiniteCoho : Prop :=
  ∀ X i, Finite (((runFin A).obj X).homology i)

lemma finiteCoho_of_single (s : ∀ (M : EFin K S R) i, Finite ((A.F.obj M.obj).homology i)) :
    FiniteCoho A := by
  intro X i
  obtain ⟨a,b,h⟩ := exists_scope X
  refine of_columns (D := Modules R) (P := fun Y ↦ Finite (Y.homology i))
    ?_ ?_ ((h.map (EFin.incl K S R)).hull A) ?_
  · intro Y z
    have := ModuleCat.isZero_iff_subsingleton.mp
      (show IsZero (Y.homology i) from (homologyFunctor _ _ i).map_isZero z)
    infer_instance
  · intro _ _ _ _ _ t
    exact finite_of_exactPair (t.les.exact₂ i)
  · intro j _ _
    let M := X.obj.X j
    have := s M (i-j)
    exact Finite.of_equiv _ (columnH (A.F.obj M.obj) j i).symm.toLinearEquiv.toEquiv

variable (S R) (r : Ref K)

lemma compact_finite : FiniteCoho (compact S R r) :=
  finiteCoho_of_single _ (fun M ↦ M.obj.finite_Hc r (EFin.adm M))

variable {S}

lemma arm_finite (a : Arms K S) : FiniteCoho (arm R r a) := by
  apply finiteCoho_of_single
  intro M
  cases a
  · exact M.obj.finite_H_global (EFin.adm M)
  · rename_i v
    exact CRep.finite_H_place v.val (M.obj.loc r v)

end Finite


section Integral

variable (K S p)

/-- Reduction. -/
abbrev q (n : ℕ) := Bd.mapNat (LRep.toModPow p (GalS K S) n)

variable {S p} (hp : p ∈ S)

/-- Bounded coefficients as a function of precision. -/
abbrev paper : LatticeBd K S p ⥤ ℕᵒᵖ ⥤ FiniteBd K S ℤ_[p] :=
  (show ℕᵒᵖ ⥤ LatticeBd K S p ⥤ FiniteBd K S ℤ_[p] from {
    obj n := Bd.map (red K hp n.unop)
    map i := Bd.mapNat (redMap K hp (leOfHom i.unop))
    map_id n := by
      rw [redMap_refl, Bd.mapNat_id]
    map_comp i j := by
      rw [redMap_trans K hp (leOfHom j.unop) (leOfHom i.unop), Bd.mapNat_comp]
  }).flip

variable {K} (A : Engine (Domain K S ℤ_[p]) (Modules ℤ_[p]))

/-- Run on bounded lattice coefficients. -/
abbrev runLat := Bd.map (LRep.forget p (GalS K S)) ⋙ A.run

/-- Run at finite precisions. -/
abbrev runMod := paper K hp ⋙ post ℕᵒᵖ (runFin A)

/-- Reduction map. -/
abbrev runQ (X) (n : ℕ) :
    (runLat A).obj X ⟶ ((runMod hp A).obj X).obj (op n) :=
  A.run.map ((q K S p n).app X)

lemma runQ_natural {X Y : LatticeBd K S p} (f : X ⟶ Y) (n : ℕ) :
    (runLat A).map f ≫ runQ hp A Y n = runQ hp A X n ≫ ((runMod hp A).map f).app (op n) :=
  (Functor.whiskerRight (q K S p n) A.run).naturality f

/-- Complete reduction tower with finite cohomology at each precision. -/
def Settled : Prop :=
  ∀ X, Stable _ _ (runQ hp A X)

lemma settled_of_single (h : FiniteCoho A)
    (s : ∀ M : LRep p (GalS K S),
      IsReductionTower (fun n ↦ A.F.map (M.obj.modPowDesc (Nat.le_succ n)))
        (fun n ↦ A.F.map (M.obj.toModPow n))) :
    Settled hp A := by
  intro X
  refine ⟨?_, fun n ↦ h _⟩
  let Y := (paper K hp).obj X ⋙ Bd.map (EFin.incl K S ℤ_[p])
  exact tower_total (L := fun n ↦ A.bi.obj (Y.obj (op n)).obj)
    (fun n ↦ A.bi.map (Y.map (lower n)).hom)
    (fun n ↦ A.bi.map ((q K S p n).app X).hom)
    (fun i ↦ s (X.obj.X i))

variable (r : Ref K) (a : Arms K S)

lemma compact_settled : Settled hp (compact S ℤ_[p] r) :=
  settled_of_single _ _ (compact_finite S _ r) (fun M ↦ M.obj.compact_tower r)

lemma arm_settled : Settled hp (arm ℤ_[p] r a) :=
  settled_of_single _ _ (arm_finite _ r a) (fun M ↦ (M.obj.res (placeInto r a)).cochains_tower)

end Integral

section Exactness

/-- Short exact on terms. -/
def FinSES {X Y Z : FiniteBd K S R} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∀ i, ShortSeq (f.hom.f i).hom (g.hom.f i).hom

def LatSES {X Y Z : LatticeBd K S p} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∀ i, ShortSeq (f.hom.f i).hom (g.hom.f i).hom

lemma FinSES.strict {X Y Z : FiniteBd K S R} {f : X ⟶ Y} {g : Y ⟶ Z} (h : FinSES f g) (i : ℤ) :
    CRep.StrictSES (f.hom.f i).hom (g.hom.f i).hom :=
  good_range.strict (X.obj.X i).property (Y.obj.X i).property (Z.obj.X i).property _ _ (h i)

lemma FinSES.ab {X Y Z : FiniteBd K S R} {f : X ⟶ Y} {g : Y ⟶ Z} (h : FinSES f g) :
    FinSES ((Bd.map (EFin.ab K S R)).map f) ((Bd.map (EFin.ab K S R)).map g) :=
  fun i ↦ ⟨(h i).1,(h i).2⟩

variable {X Y Z : LatticeBd K S p} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma LatSES.strict (h : LatSES f g) (i : ℤ) :
    CRep.StrictSES (f.hom.f i).hom (g.hom.f i).hom :=
  lattice_range.strict (X.obj.X i).property (Y.obj.X i).property (Z.obj.X i).property _ _ (h i)

lemma LatSES.red (h : LatSES f g) (hp : p ∈ S) (n : ℕᵒᵖ) :
    FinSES (((paper K hp).map f).app n) (((paper K hp).map g).app n) :=
  fun i ↦
    have t := (h.strict i).modPow n.unop
    ⟨t.injective, t.exact, t.surjective⟩

attribute [local instance] Abelian.hasFiniteBiproducts

lemma run_isSES {C : Type*} [Category* C] [Preadditive C]
    {D : Type*} [Category* D] [Abelian D]
    (A : Engine C D) {X Y Z : Bd C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : ∀ i, IsSES (A.F.map (f.hom.f i)) (A.F.map (g.hom.f i))) :
    IsSES (A.run.map f) (A.run.map g) :=
  Bichain.mapSES (f := A.bi.map f.hom) (g := A.bi.map g.hom) (.of_f h)

lemma Firm.runFin {A : Engine (Domain K S R) (Modules R)} (a : Firm A)
    {U V W : FiniteBd K S R} {i : U ⟶ V} {j : V ⟶ W} (h : FinSES i j) :
    IsSES ((runFin A).map i) ((runFin A).map j) :=
  run_isSES A ((Bd.map (EFin.incl K S R)).map i) ((Bd.map (EFin.incl K S R)).map j)
    (fun k ↦ a (h.strict k))

lemma Firm.runLat {A : Engine (Domain K S ℤ_[p]) (Modules ℤ_[p])} (a : Firm A)
    (h : LatSES f g) :
    IsSES ((runLat A).map f) ((runLat A).map g) :=
  run_isSES A _ _ (fun i ↦ a (h.strict i))

end Exactness
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
