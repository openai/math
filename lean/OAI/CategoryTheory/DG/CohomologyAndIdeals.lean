import OAI.CategoryTheory.BigradedDG.Morita.Kunneth
import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.RepresentationTheory.Graded.Cohomology
import OAI.RepresentationTheory.Graded.EntryTests

/-!
Total cohomology as a braided functor and quotients by differential graded ideals.
-/

namespace OAI.CategoryTheory.DG.Truncation

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

namespace TotalCohomology

variable {A B C : DG.DGCat}

def ring (A : DG.DGCat) : DG.DGCat where
  Obj := A.Obj
  homComplex a b := (A.homComplex a b).coh
  comp a b c := (A.comp a b c).H
  assoc' {i j k l} x y z := (Morita.cohomComp_assoc (A := A.bundled.underlying) (i := i) (j := j) (k := k) (l := l) x y z).symm
  units := {
    u := A.bundled.underlying.one
    deg := A.bundled.underlying.one_degree
    d := fun _ => rfl
    before := fun i j => Morita.cohomComp_id (A := A.bundled.underlying) (i := i) (j := j)
    after := fun i j => Morita.id_cohomComp (A := A.bundled.underlying) (i := i) (j := j) }

def signElement (f : A ⟶ B) : ring A ⟶ ring B where
  obj := f.obj
  map a b := mapH (f.map a b)
  map_comp := by
    intro a b c x y
    obtain ⟨_, _, rfl⟩ := (A.homComplex b c).surj x
    obtain ⟨_, _, rfl⟩ := (A.homComplex a b).surj y
    exact Cochain.cl_congr _ (f.map_comp _ _)
  map_unit a := Cochain.cl_congr _ (f.map_unit a)

end TotalCohomology

def totalCohomology : DG.DGCat ⥤ DG.DGCat where
  obj := TotalCohomology.ring
  map := TotalCohomology.signElement
  map_id _ := DGCat.hom_ext (fun _ => rfl) fun _ _ => mapH_id
  map_comp f g := DGCat.hom_ext (fun _ => rfl) fun i j => mapH_comp (g.map _ _) (f.map i j)

namespace TotalCohomology

variable {A B C : DG.DGCat}

def eps : 𝟙_ DG.DGCat ⟶ totalCohomology.obj (𝟙_ DG.DGCat) where
  obj := id
  map _ _ := (𝟙_ Cochain).toCohomology fun _ => rfl
  map_comp _ _ := rfl
  map_unit _ := rfl

open BigradedDG

private theorem pair_tensor {X Y Z U V W : Cochain} (p : Pairing X Y Z) (q : Pairing U V W)
    (x : BigradedDG.tensor X.coh U.coh) (y : BigradedDG.tensor Y.coh V.coh) :
    Morita.Kunneth.tensorComparison _ _ ((Tensor.pair p.H q.H).e x y) =
    (Tensor.pair p q).H.e (Morita.Kunneth.tensorComparison _ _ x)
      (Morita.Kunneth.tensorComparison _ _ y) := by
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod a c =>
    induction y using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod b d =>
      induction c using U.coh.cx.toGrading.induction with
      | A => simp [*]
      | H _ c hc =>
        induction b using Y.coh.cx.toGrading.induction with
        | A => simp [*]
        | H _ b hb =>
          rw [Morita.Kunneth.tensorComparison_prod, Morita.Kunneth.tensorComparison_prod,
              Tensor.pair_eq p.H q.H hc hb,
            Morita.Kunneth.shuffle p q _ hc hb, CochainMap.map_smul, Morita.Kunneth.tensorComparison_prod]

def pair (A B : DG.DGCat) :
    totalCohomology.obj A ⊗ totalCohomology.obj B ⟶ totalCohomology.obj (A ⊗ B) where
  obj := id
  map x y := Morita.Kunneth.tensorComparison (A.homComplex x.1 y.1) (B.homComplex x.2 y.2)
  map_comp {x y z} := pair_tensor (A.comp x.1 y.1 z.1) (B.comp x.2 y.2 z.2)
  map_unit _ := rfl

private theorem ext {X Y : Cochain} {Z : Cochain} {f g : BigradedDG.tensor X.coh Y.coh ⟶ Z}
    (h : ∀ (x : X) (y : Y) hx hy, RepresentationTheory.Graded.chainMap f
        ((product _ _).e (X.cl x hx) (Y.cl y hy)) =
      RepresentationTheory.Graded.chainMap g ((product _ _).e (X.cl x hx) (Y.cl y hy))) : f = g := by
  refine CochainMap.eq_of_apply_eq fun z => ?_
  induction z using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod x y =>
    obtain ⟨x, _, rfl⟩ := X.surj x
    obtain ⟨y, _, rfl⟩ := Y.surj y
    exact h ..

private theorem natural_left (f : A ⟶ B) (C : DG.DGCat) :
    (totalCohomology.map f ▷ totalCohomology.obj C) ≫ pair B C = pair A C ≫
      totalCohomology.map (f ▷ C) :=
  DGCat.hom_ext (fun _ => rfl) fun x y =>
    ext (X := A.homComplex x.1 y.1) (Y := C.homComplex x.2 y.2) (fun _ _ _ _ => rfl)

private theorem natural_right (C : DG.DGCat) (f : A ⟶ B) :
    (totalCohomology.obj C ◁ totalCohomology.map f) ≫ pair C B = pair C A ≫
      totalCohomology.map (C ◁ f) :=
  DGCat.hom_ext (fun _ => rfl) fun x y =>
    ext (X := C.homComplex x.1 y.1) (Y := A.homComplex x.2 y.2) (fun _ _ _ _ => rfl)

private theorem tensor_ext {X Y Z : Cochain} {f g : BigradedDG.tensor X Y ⟶ Z}
    (h : ∀ x y, RepresentationTheory.Graded.chainMap f ((product X Y).e x y) =
        RepresentationTheory.Graded.chainMap g ((product X Y).e x y)) : f = g := by
  refine CochainMap.eq_of_apply_eq fun t => ?_
  induction t using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod x y => exact h x y

private theorem tensor3_ext {X Y Z W : Cochain} {f g : BigradedDG.tensor (BigradedDG.tensor X Y) Z ⟶
      W}
    (h : ∀ x y z, RepresentationTheory.Graded.chainMap f ((product _ Z).e ((product X Y).e x y) z) =
      RepresentationTheory.Graded.chainMap g ((product _ Z).e ((product X Y).e x y) z)) : f = g := by
  refine tensor_ext fun w z => ?_
  induction w using Tensor.induction with
  | _zero => simp
  | _add => simp only [map_add,LinearMap.add_apply, *]
  | _prod x y => exact h x y z

private theorem assoc_tensor (X Y Z : Cochain) :
    (((Morita.Kunneth.tensorComparison X Y : _ ⟶ _) ▷ Z.coh) ≫ Morita.Kunneth.tensorComparison
        (BigradedDG.tensor X Y) Z ≫
      (mapH ((α_ X Y Z).hom) : _ ⟶ _)) =
    ((α_ X.coh Y.coh Z.coh).hom ≫ (X.coh ◁ (Morita.Kunneth.tensorComparison Y Z : _ ⟶ _)) ≫
      (Morita.Kunneth.tensorComparison X (BigradedDG.tensor Y Z) : _ ⟶ _)) := by
  refine tensor3_ext fun x y z => ?_
  obtain ⟨x, _, rfl⟩ := X.surj x
  obtain ⟨y, _, rfl⟩ := Y.surj y
  obtain ⟨z, _, rfl⟩ := Z.surj z
  rfl

private def eps_chain : 𝟙_ Cochain ⟶ (𝟙_ Cochain).coh := (𝟙_ Cochain).toCohomology fun _ => rfl

private theorem left_tensor (X : Cochain) :
    (λ_ X.coh).hom = ((eps_chain ▷ X.coh) ≫ Morita.Kunneth.tensorComparison _ _ ≫
        mapH (λ_ X).hom) := by
  refine tensor_ext fun c x => ?_
  obtain ⟨x, hx, rfl⟩ := X.surj x
  exact (X.cl_smul hx c).symm

private theorem right_tensor (X : Cochain) :
    (ρ_ X.coh).hom = ((X.coh ◁ eps_chain) ≫ Morita.Kunneth.tensorComparison _ _ ≫
        mapH (ρ_ X).hom) := by
  refine tensor_ext fun x c => ?_
  obtain ⟨x, hx, rfl⟩ := X.surj x
  exact (DGCat.TensorUnit.rightUnitor_hom X.coh (X.cl x hx) c).trans
    ((X.cl_smul hx c).symm.trans (X.cl_congr (DGCat.TensorUnit.rightUnitor_hom X x c).symm))

abbrev lax : totalCohomology.LaxMonoidal where
  ε := eps
  μ := pair
  μ_natural_left := natural_left
  μ_natural_right := natural_right
  associativity A B C := DGCat.hom_ext (fun _ => rfl) fun x y =>
    assoc_tensor (A.homComplex x.1.1 y.1.1) (B.homComplex x.1.2 y.1.2) (C.homComplex x.2 y.2)
  left_unitality A := DGCat.hom_ext (fun _ => rfl) fun x y => left_tensor (A.homComplex x.2 y.2)
  right_unitality A := DGCat.hom_ext (fun _ => rfl) fun x y => right_tensor (A.homComplex x.1 y.1)

theorem braid_tensor (X Y : Cochain) :
    ((Morita.Kunneth.tensorComparison X Y : _ ⟶ _) ≫ mapH (β_ X Y).hom) =
    ((β_ X.coh Y.coh).hom ≫ Morita.Kunneth.tensorComparison Y X) := by
  refine tensor_ext fun x y => ?_
  change mapH (Tensor.symmH X Y) (Morita.Kunneth.tensorComparison X Y ((product _ _).e x y)) =
    Morita.Kunneth.tensorComparison Y X (Tensor.symmH _ _ ((product _ _).e x y))
  induction x using X.coh.cx.toGrading.induction with
  | A => simp [*]
  | H _ x hx =>
    induction y using Y.coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ y hy =>
      rw [Tensor.symmH_eq _ _ hx hy, CochainMap.map_smul, Morita.Kunneth.tensorComparison_prod,
          Morita.Kunneth.tensorComparison_prod]
      obtain ⟨x, hxx, hx', rfl⟩ := X.surj_G hx
      obtain ⟨y, hyy, hy', rfl⟩ := Y.surj_G hy
      exact (Cochain.cl_congr _ (Tensor.symmH_eq X Y hxx hyy)).trans (Cochain.cl_smul _ _ _)

end TotalCohomology

end

end OAI.CategoryTheory.DG.Truncation

namespace OAI.CategoryTheory.DG.Truncation

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

def chainIso {A B : Cochain} (f : A ⟶ B) (h : Function.Bijective
      (RepresentationTheory.Graded.chainMap f)) :
    A ≅ B :=
  let e := LinearEquiv.ofBijective _ h
  ⟨f, (RepresentationTheory.Graded.ChainCompatible.symm (f := e)
        (RepresentationTheory.Graded.chainCompatible_map f)).map,
      CochainMap.eq_of_apply_eq e.symm_apply_apply, CochainMap.eq_of_apply_eq e.apply_symm_apply⟩

def totalCohomologyIso {I : Type} (X Y : Morita.IndexedCategory I) (f : X.toCategory ⟶ Y.toCategory)
    (e : ∀ i, f.obj i = i)
    (h : ∀ i j, Function.Bijective (RepresentationTheory.Graded.chainMap (f.map i j))) :
      X.toCategory ≅ Y.toCategory := by
  let F (i j) := DGCat.on f (e i) (e j)
  have bij (i j) : Function.Bijective (RepresentationTheory.Graded.chainMap (F i j)) := by
    unfold F
    generalize_proofs hi hj

    suffices ∀ {i j k l} (u : f.obj i = k) (v : f.obj j = l),
        Function.Bijective (RepresentationTheory.Graded.chainMap (DGCat.on f u v)) from this hi hj
    rintro _ _ _ _ rfl rfl
    exact h _ _
  let g (i j) := (chainIso (F i j) (bij i j)).inv
  have rt (i j z) :
      RepresentationTheory.Graded.chainMap (F i j) (RepresentationTheory.Graded.chainMap
          (g i j) z) = z :=
    congrArg (fun w => RepresentationTheory.Graded.chainMap w z) (chainIso (F i j) _).inv_hom_id
  let k : Y.toCategory ⟶ X.toCategory := {
    obj := id
    map := g
    map_comp := by
      intro a b c x y
      apply (bij a c).1
      refine (rt _ _ _).trans ?_
      symm
      refine (DGCat.on_mul f (e a) (e b) (e c) _ _).trans ?_
      exact congrArg₂ (fun u v => (Y.toCategory.comp a b c).e u v) (rt _ _ _) (rt _ _ _)
    map_unit a := (bij a a).1 ((rt _ _ _).trans (DGCat.on_unit f (e a)).symm)
  }
  exact {
    hom := f
    inv := k
    hom_inv_id := DGCat.hom_ext e fun i j =>
      (DGCat.on_comp f k (e i) (e j) rfl rfl).symm.trans (chainIso (F i j) _).hom_inv_id
    inv_hom_id := DGCat.hom_ext e fun i j =>
      (DGCat.on_comp k f rfl rfl (e i) (e j)).symm.trans (chainIso (F i j) _).inv_hom_id
  }

namespace TotalCohomology

def core : totalCohomology.CoreMonoidal where
  εIso := totalCohomologyIso (𝟙_ DG.DGCat).bundled.underlying (totalCohomology.obj (𝟙_ DG.DGCat)).bundled.underlying eps (fun _ => rfl)
    (fun _ _ => (𝟙_ Cochain).toCohomology_bijective _)
  μIso A B :=
    totalCohomologyIso (totalCohomology.obj A ⊗ totalCohomology.obj B).bundled.underlying (totalCohomology.obj (A⊗B)).bundled.underlying
      (pair A B) (fun _ => rfl)
      (fun i j => @Morita.Kunneth.tensorComparison_bijective (A.homComplex i.1 j.1) (B.homComplex i.2 j.2))
  μIso_hom_natural_left := @CategoryTheory.Functor.LaxMonoidal.μ_natural_left _ _ _ _ _ _ totalCohomology lax
  μIso_hom_natural_right := @CategoryTheory.Functor.LaxMonoidal.μ_natural_right _ _ _ _ _ _ totalCohomology lax
  associativity := @CategoryTheory.Functor.LaxMonoidal.associativity _ _ _ _ _ _ totalCohomology lax
  left_unitality := @CategoryTheory.Functor.LaxMonoidal.left_unitality _ _ _ _ _ _ totalCohomology lax
  right_unitality := @CategoryTheory.Functor.LaxMonoidal.right_unitality _ _ _ _ _ _ totalCohomology lax

instance : totalCohomology.Braided where
  toMonoidal := core.toMonoidal
  braided A B := DGCat.hom_ext (fun _ => rfl) fun i j =>
    braid_tensor (A.homComplex i.1 j.1) (B.homComplex i.2 j.2)

attribute [local instance] DGCat.relativeDK

theorem ff_chain {A B : DG.DGCat} {f : A ⟶ B} (h : DGCat.QuasiFullyFaithful f) (i j) :
    Function.Bijective (RepresentationTheory.Graded.chainMap ((totalCohomology.map f).map i j)) :=
  (quasi_iff_total (f.map i j)).mp (h i j)

end TotalCohomology

end

end OAI.CategoryTheory.DG.Truncation

/-! A DG ideal and quotient. -/

namespace OAI.CategoryTheory.DG.Truncation

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open Function (Surjective)

structure DgIdeal (A : DG.DGCat) where
  ker (a b : A.Obj) : Submodule ℂ (A.homComplex a b)
  stable (a b) : RepresentationTheory.Graded.Subcomplex (A.homComplex a b).cx (ker a b)
  left {a b c} (x : A.homComplex b c) {y : A.homComplex a b} :
    y ∈ ker _ _ → (A.comp a b c).e x y ∈ ker a c
  right {a b c} {x : A.homComplex b c} (y : A.homComplex a b) :
    x ∈ ker _ _ → (A.comp a b c).e x y ∈ ker a c

namespace DgIdeal
variable {A B C : DG.DGCat} (P : DgIdeal A) {a b c : A.Obj}

abbrev quo (a b : A.Obj) : Cochain :=
  Cochain.bundle (P.stable a b).quot

abbrev post (a b : A.Obj) : A.homComplex a b ⟶ P.quo a b :=
  (P.stable a b).out.map

def prod (a b c : A.Obj) : P.quo b c →ₗ[ℂ] P.quo a b →ₗ[ℂ] P.quo a c := by
  let w := (RepresentationTheory.Graded.chainMap (P.post a c)).compRight _ ∘ₗ (A.comp a b c).e
  let r := (P.ker a b).liftQ w.flip (fun y hy => LinearMap.ext fun x =>
    (Submodule.Quotient.mk_eq_zero _).mpr (P.left x hy))
  exact (P.ker b c).liftQ r.flip (by
    intro x hx
    apply LinearMap.ext
    intro y
    obtain ⟨y, rfl⟩ := (P.ker a b).mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (P.right y hx))

theorem surj : Surjective (RepresentationTheory.Graded.chainMap (P.post a b)) :=
  (P.ker a b).mkQ_surjective

theorem piece {i} {x : P.quo a b} (h : x ∈ (P.quo a b).G i) :
    ∃ x' ∈ (A.homComplex a b).G i, RepresentationTheory.Graded.chainMap (P.post a b) x' = x :=
  (P.stable a b).out.grade.lift (P.surj x) h

def pair (a b c : A.Obj) : Pairing (P.quo b c) (P.quo a b) (P.quo a c) where
  e := P.prod a b c
  deg _ _ _ _ hx hy := by
    obtain ⟨_, hxx, rfl⟩ := P.piece hx
    obtain ⟨_, hyy, rfl⟩ := P.piece hy
    exact (P.stable a c).out.grade ((A.comp a b c).deg hxx hyy)
  diff _ _ hx y := by
    obtain ⟨x, hxx, rfl⟩ := P.piece hx
    obtain ⟨y, rfl⟩ := P.surj y
    change RepresentationTheory.Graded.chainMap (P.post a c) ((A.homComplex a c).d
        ((A.comp a b c).e x y)) = _
    rw [(A.comp a b c).diff hxx, map_add, map_smul]
    rfl

def quotientCategory : DG.DGCat where
  Obj := A.Obj
  homComplex := P.quo
  comp := P.pair
  assoc' {a b c d} x y z := by
    obtain ⟨x, rfl⟩ := P.surj x
    obtain ⟨y, rfl⟩ := P.surj y
    obtain ⟨z, rfl⟩ := P.surj z
    exact congrArg (RepresentationTheory.Graded.chainMap (P.post a d)) (A.assoc' x y z)
  units := {
    u := fun a => RepresentationTheory.Graded.chainMap (P.post a a) (A.unit a)
    deg := fun a => (P.stable a a).out.grade A.unit_deg
    d := fun a => by
      change RepresentationTheory.Graded.chainMap (P.post a a) ((A.homComplex a a).d (A.unit a)) = 0
      rw [A.unit_closed, map_zero]
    before := fun a b x => by
      obtain ⟨x, rfl⟩ := P.surj x
      exact congrArg (RepresentationTheory.Graded.chainMap (P.post a b)) (A.id_comp x)
    after := fun a b x => by
      obtain ⟨x, rfl⟩ := P.surj x
      exact congrArg (RepresentationTheory.Graded.chainMap (P.post a b)) (A.comp_id x)
  }

def projection : A ⟶ P.quotientCategory where
  obj := id
  map := P.post
  map_comp _ _ := rfl
  map_unit _ := rfl

theorem mem {x : A.homComplex a b} :
    x ∈ P.ker a b ↔ RepresentationTheory.Graded.chainMap (P.projection.map a b) x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).symm

instance : Epi P.projection where
  left_cancellation {B} f g e := by
    refine DGCat.hom_ext (fun a => DGCat.obj_congr e a) (fun a b => ?_)
    refine CochainMap.eq_of_apply_eq fun x => ?_
    obtain ⟨x, rfl⟩ := P.surj x
    have w :
        P.post a b ≫ DGCat.on f (DGCat.obj_congr e a) (DGCat.obj_congr e b) =
        P.post a b ≫ DGCat.on g rfl rfl :=
      (DGCat.on_comp P.projection f rfl rfl _ _).trans ((DGCat.on_congr e ..).trans
        (DGCat.on_comp P.projection g rfl rfl rfl rfl).symm)
    exact congrArg (fun r => RepresentationTheory.Graded.chainMap r x) w

def KillsIdeal (f : A ⟶ B) : Prop :=
  ∀ a b, P.ker a b ≤ (RepresentationTheory.Graded.chainMap (f.map a b)).ker

def liftQ (f : A ⟶ B) (h : P.KillsIdeal f) (a b : A.Obj) :
    P.quo a b ⟶ B.homComplex (f.obj a) (f.obj b) :=
  let l := (P.ker a b).liftQ (RepresentationTheory.Graded.chainMap (f.map a b)) (h a b)
  have hl :=
    (P.stable a b).out.cancel_right (g := l) P.surj (RepresentationTheory.Graded.chainCompatible_map
        (f.map a b))
  hl.map

def lift (f : A ⟶ B) (h : P.KillsIdeal f) : P.quotientCategory ⟶ B where
  obj := f.obj
  map := P.liftQ f h
  map_unit a := f.map_unit a
  map_comp x y := by
    obtain ⟨x, rfl⟩ := P.surj x
    obtain ⟨y, rfl⟩ := P.surj y
    exact f.map_comp x y

end DgIdeal

end

end OAI.CategoryTheory.DG.Truncation
