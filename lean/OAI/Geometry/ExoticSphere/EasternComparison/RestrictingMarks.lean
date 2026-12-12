import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.Transposition

/-!
Restriction of diagrams to a chosen point and lifts that respect the marked objects and full
inclusions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

section
open OAI.CategoryTheory.DG.DGCat
variable {A₀ A B₀ B C₀ C D₀ D : DGCat}

/-- Square lifting the first arrow through the last two. -/
structure Commutes (u : A₀ ⟶ A) (v : B₀ ⟶ B) (f : A ⟶ B) (g : A₀ ⟶ B₀) : Prop where
  eqn : g ≫ v = u ≫ f

namespace Commutes
variable {u : A₀ ⟶ A} {v : B₀ ⟶ B} {w : C₀ ⟶ C} {s : D₀ ⟶ D}
  {f : A ⟶ B} {g : A₀ ⟶ B₀}

lemma id (u : A₀ ⟶ A) : Commutes u u (𝟙 _) (𝟙 _) :=
  ⟨(id_comp _).trans (comp_id _).symm⟩

lemma map {f' : B ⟶ C} {g' : B₀ ⟶ C₀}
    (h : Commutes u v f g) (h' : Commutes v w f' g') :
    Commutes u w (f ≫ f') (g ≫ g') :=
  ⟨by rw [Category.assoc, h'.eqn, ← Category.assoc, h.eqn, Category.assoc]⟩

lemma compose {f' : C ⟶ D} {g' : C₀ ⟶ D₀}
    (h : Commutes u v f g) (h' : Commutes w s f' g') :
    Commutes (u ⊗ₘ w) (v ⊗ₘ s) (f ⊗ₘ f') (g ⊗ₘ g') :=
  ⟨by rw [tensorHom_comp_tensorHom, h.eqn, h'.eqn, tensorHom_comp_tensorHom]⟩

lemma pasteRight (h : Commutes u v f g) (w : C₀ ⟶ C) :
    Commutes (u ⊗ₘ w) (v ⊗ₘ w) (f ▷ C) (g ▷ C₀) := by
  simpa only [tensorHom_id] using h.compose (.id w)

lemma pasteLeft (h : Commutes u v f g) (w : C₀ ⟶ C) :
    Commutes (w ⊗ₘ u) (w ⊗ₘ v) (C ◁ f) (C₀ ◁ g) := by
  simpa only [id_tensorHom] using (id w).compose h

lemma associator (u : A₀ ⟶ A) (v : B₀ ⟶ B) (w : C₀ ⟶ C) :
    Commutes ((u ⊗ₘ v) ⊗ₘ w) (u ⊗ₘ v ⊗ₘ w)
      (α_ _ _ _).hom (α_ _ _ _).hom :=
  ⟨(associator_naturality ..).symm⟩

lemma leftUnitor (u : A₀ ⟶ A) :
    Commutes u (𝟙 (𝟙_ DGCat) ⊗ₘ u) (λ_ _).inv (λ_ _).inv :=
  ⟨by simp⟩

lemma rightUnitor (u : A₀ ⟶ A) :
    Commutes u (u ⊗ₘ 𝟙 (𝟙_ DGCat)) (ρ_ _).inv (ρ_ _).inv :=
  ⟨by simp⟩

end Commutes

inductive FullInclusion : {A₀ A : DGCat} → (A₀ ⟶ A) → Prop
  | ofInjectiveObjects {A : DGCat} {I : Type} (s : I → A.Obj) (h : Function.Injective s) :
      FullInclusion (inducedInclusion s)

namespace FullInclusion
variable {u : A₀ ⟶ A} {v : B₀ ⟶ B}

lemma tensor (h : FullInclusion u) (k : FullInclusion v) : FullInclusion (u ⊗ₘ v) := by
  cases h; cases k; rw [inducedInclusion_tensor]
  apply ofInjectiveObjects
  rename_i hs _ _ ht
  intro x y h
  exact Prod.ext (hs (congrArg Prod.fst h)) (ht (congrArg Prod.snd h))

lemma id (A : DGCat) : FullInclusion (𝟙 A) :=
  ofInjectiveObjects (A := A) _root_.id fun _ _ h => h

lemma mono (h : FullInclusion u) : Mono u := by
  cases h
  rename_i s hs
  exact ⟨fun _ _ h => inducedInclusion_ext s (fun a => hs (obj_congr h a)) h⟩

lemma fullyFaithful (h : FullInclusion u) : QuasiFullyFaithful u := by
  cases h; exact qff_inducedInclusion _

lemma covers (h : FullInclusion u) (f : B ⟶ A)
    (r : ∀ x, f.obj x ∈ Set.range u.obj) :
    ∃ g : B ⟶ A₀, g ≫ u = f := by
  cases h
  choose x e using r
  exact ⟨_, liftToInduced_point _ f x (fun i => (e i).symm)⟩

lemma ext (k : FullInclusion v) {f f' : A ⟶ B} {g g' : A₀ ⟶ B₀}
    (h : Commutes u v f g) (h' : Commutes u v f' g')
    (e : f = f') : g = g' := by
  have := k.mono
  exact (cancel_mono v).1 (by rw [h.eqn, h'.eqn, e])

lemma liftWeakEquivalence (h : FullInclusion u) (k : FullInclusion v)
    {f : A ⟶ B} {g : A₀ ⟶ B₀}
    (e : Commutes u v f g) (w : WeakEq f)
    (r : Function.Surjective g.obj) :
    WeakEq g := by
  refine ⟨QuasiFullyFaithful.left ?_ k.fullyFaithful, ?_⟩
  · rw [e.eqn]
    exact h.fullyFaithful.comp w.1
  · intro M m
    refine ((weakEq_morita _).mp (WeakEq.id B₀)).2 M (fun y => ?_)
    obtain ⟨x, rfl⟩ := r y
    exact m x

end FullInclusion
end

def unaryInclusion (loose : Bool) (x : VertexString Unit) :
    VertexString.ActiveMap loose (one ()) x where
  hom := ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => rfl⟩
  first := rfl
  final_of _ := rfl

lemma unaryInclusion_unique {loose} {x : VertexString Unit}
    (f g : VertexString.ActiveMap loose (one ()) x) : f = g :=
  VertexString.ActiveMap.ext (fun _ => Subsingleton.elim (α := Fin 1) ..)

lemma unaryInclusion_split {x l r : VertexString Unit} (p : CutAt x l r) (loose : Bool) :
    (CutAt.start (one ())).Fits p (unaryInclusion loose x) (unaryInclusion false l)
      (unaryInclusion loose r) :=
  ⟨hom_ext fun _ => Subsingleton.elim (α := Fin 1) ..,
    hom_ext fun _ => Subsingleton.elim (α := Fin 1) ..⟩

open OAI.CategoryTheory.DG.DGCat

namespace ConstantRestriction

variable (A : AlgebraDiagram Unit DGCat) {x y l r : VertexString Unit}

def unitObj : (A.obj (one ())).Obj := (CategoryTheory.inv (A.unit ())).obj ()

lemma vertex_only (a : (A.obj (one ())).Obj) : a = unitObj A :=
  (obj_bijective (A.unit ())).1 rfl

abbrev dot (x : VertexString Unit) :=
  (A.map (unaryInclusion false x)).obj (unitObj A)

lemma dot_one : dot A (one ()) = unitObj A := vertex_only ..

lemma dot_map (f : VertexString.ActiveMap false x y) :
    (A.map f).obj (dot A x) = dot A y :=
  obj_congr ((A.law.map_comp (unaryInclusion false x) f).symm.trans
    (congrArg A.map (unaryInclusion_unique _ (unaryInclusion false y)))) _

lemma dot_split (p : CutAt x l r) :
    (A.split p).obj (dot A x) = (dot A l, dot A r) :=
  (obj_congr (A.law.nat (unaryInclusion_split p false)) _).trans
    (congrArg (A.map (unaryInclusion false l) ⊗ₘ A.map (unaryInclusion false r)).obj
      (show _ = (unitObj A, unitObj A) from Prod.ext (vertex_only ..) (vertex_only ..)))

abbrev basepointFamily (x : VertexString Unit) : Unit → (A.obj x).Obj := fun _ => dot A x

abbrev obj (x : VertexString Unit) := induced (basepointFamily A x)

abbrev includePoint (x : VertexString Unit) := inducedInclusion (basepointFamily A x)

lemma fullInclusion (x : VertexString Unit) : FullInclusion (includePoint A x) :=
  .ofInjectiveObjects _ fun _ _ _ => rfl

def map (f : VertexString.ActiveMap false x y) : obj A x ⟶ obj A y :=
  liftToInduced _ (includePoint A x ≫ A.map f) id (fun _ => dot_map A f)

lemma commutesMap (f : VertexString.ActiveMap false x y) :
    Commutes (includePoint A x) (includePoint A y) (A.map f) (map A f) :=
  ⟨liftToInduced_point ..⟩

def split (p : CutAt x l r) : obj A x ⟶ obj A l ⊗ obj A r :=
  liftToInduced (A := A.obj l ⊗ A.obj r) (Prod.map (basepointFamily A l) (basepointFamily A r))
    (includePoint A x ≫ A.split p)
    (fun _ => ((), ())) (fun _ => dot_split A p)

lemma commutesSplit (p : CutAt x l r) :
    Commutes (includePoint A x) (includePoint A l ⊗ₘ includePoint A r) (A.split p) (split A p) :=
  ⟨by unfold includePoint; rw [inducedInclusion_tensor]; exact liftToInduced_point ..⟩

def unit (v : Unit) : obj A (one v) ⟶ 𝟙_ DGCat :=
  includePoint A (one v) ≫ A.unit v

lemma commutesUnit (v : Unit) :
    Commutes (includePoint A (one v)) (𝟙 _) (A.unit v) (unit A v) :=
  ⟨comp_id _⟩

def constantAlgebraDiagram : AlgebraDiagram Unit DGCat where
  obj := obj A
  map := map A
  split := split A
  unit := unit A
  law := {
    map_id x := (fullInclusion A x).ext (commutesMap ..) (.id _) (A.law.map_id _)
    map_comp f g := (fullInclusion A _).ext (commutesMap ..) ((commutesMap A f).map (commutesMap A g))
      (A.law.map_comp f g)
    nat e := ((fullInclusion A _).tensor (fullInclusion A _)).ext
      ((commutesMap A _).map (commutesSplit ..))
      ((commutesSplit A _).map ((commutesMap A _).compose (commutesMap ..)))
      (A.law.nat e)
    coassoc p q r s :=
      ((fullInclusion A _).tensor ((fullInclusion A _).tensor (fullInclusion A _))).ext
        ((commutesSplit A p).map (((commutesSplit A q).pasteRight _).map (.associator ..)))
        ((commutesSplit A r).map ((commutesSplit A s).pasteLeft _))
        (A.law.coassoc p q r s)
    start x := ((FullInclusion.id _).tensor (fullInclusion A x)).ext
      ((commutesSplit A _).map ((commutesUnit A _).pasteRight _))
      (.leftUnitor _) (A.law.start x)
    finish x := ((fullInclusion A x).tensor (.id _)).ext
      ((commutesSplit A _).map ((commutesUnit A _).pasteLeft _))
      (.rightUnitor _) (A.law.finish x)
    normal v := by
      have : IsIso (includePoint A (one v)) :=
        iso_inducedInclusion _ ⟨fun _ _ _ => rfl,
          fun y => ⟨(), (dot_one A).trans (vertex_only A y).symm⟩⟩
      unfold unit
      infer_instance
  }

theorem algebra_segal (s : A.Segal) : (constantAlgebraDiagram A).Segal :=
  fun _ _ _ p => (fullInclusion A _).liftWeakEquivalence ((fullInclusion A _).tensor
      (fullInclusion A _))
    (commutesSplit A p) (s p) (fun _ => ⟨(), rfl⟩)

def algebraInclusion : (constantAlgebraDiagram A).Hom A where
  app := includePoint A
  maps := ⟨fun f => (commutesMap A f).eqn, fun p => (commutesSplit A p).eqn.symm, fun _ => rfl⟩

variable {A} (X : ModuleDiagram A)

/-- Degeneracy, normalized at the vertex. -/
def mapAtVertex : (x : VertexString Unit) → (X.atVertex ()).Obj → (X.obj x).Obj
  | ⟨0, _⟩ => id
  | ⟨_+1, _⟩ => (X.map (unaryInclusion true _)).obj

lemma mapAtVertex_unaryInclusion (x : VertexString Unit) :
    mapAtVertex X x = (X.map (unaryInclusion true x)).obj := by
  rcases x with ⟨_ | n, _⟩
  · change id = (X.map (unaryInclusion true (one ()))).obj
    rw [unaryInclusion_unique (unaryInclusion true _) (VertexString.ActiveMap.id (one ())), X.law.map_id]; rfl
  rfl

lemma mapAtVertex_map (f : VertexString.ActiveMap true x y) (a) :
    (X.map f).obj (mapAtVertex X x a) = mapAtVertex X y a := by
  rw [mapAtVertex_unaryInclusion, mapAtVertex_unaryInclusion]
  exact obj_congr ((X.law.map_comp (unaryInclusion true x) f).symm.trans
    (congrArg X.map (unaryInclusion_unique _ (unaryInclusion true y)))) _

lemma mapAtVertex_inj (x : VertexString Unit) : Function.Injective (mapAtVertex X x) :=
  Function.LeftInverse.injective (g := (X.map (VertexString.ActiveMap.toInitial x)).obj)
    (mapAtVertex_map X (.toInitial x))

lemma start_obj (a) :
    (X.split (.start (one ()))).obj a = (unitObj A, a) :=
  Prod.ext (vertex_only ..)
    (by have h := congrArg Prod.snd (obj_congr (X.law.start (one ())) a); exact h)

lemma mapAtVertex_split (p : CutAt x l r) (a) :
    (X.split p).obj (mapAtVertex X x a) = (dot A l, mapAtVertex X r a) := by
  rw [mapAtVertex_unaryInclusion, mapAtVertex_unaryInclusion]
  exact (obj_congr (X.law.nat (unaryInclusion_split p true)) _).trans
    (congrArg (A.map (unaryInclusion false l) ⊗ₘ X.map (unaryInclusion true r)).obj (start_obj X a))

abbrev objX (x : VertexString Unit) := induced (mapAtVertex X x)

abbrev includePointX (x : VertexString Unit) := inducedInclusion (mapAtVertex X x)

lemma fullInclusionX (x : VertexString Unit) : FullInclusion (includePointX X x) :=
  .ofInjectiveObjects _ (mapAtVertex_inj X x)

def mapX (f : VertexString.ActiveMap true x y) : objX X x ⟶ objX X y :=
  liftToInduced _ (includePointX X x ≫ X.map f) id (mapAtVertex_map X f)

lemma commutesMapX (f : VertexString.ActiveMap true x y) :
    Commutes (includePointX X x) (includePointX X y) (X.map f) (mapX X f) :=
  ⟨liftToInduced_point ..⟩

def splitX (p : CutAt x l r) : objX X x ⟶ obj A l ⊗ objX X r :=
  liftToInduced (A := A.obj l ⊗ X.obj r) (Prod.map (basepointFamily A l) (mapAtVertex X r))
    (includePointX X x ≫ X.split p)
    (fun a => ((), a)) (mapAtVertex_split X p)

lemma commutesSplitX (p : CutAt x l r) :
    Commutes (includePointX X x) (includePoint A l ⊗ₘ includePointX X r) (X.split p) (splitX X p) :=
  ⟨by unfold includePoint includePointX; rw [inducedInclusion_tensor]; exact liftToInduced_point ..⟩

def moduleDiagram : ModuleDiagram (constantAlgebraDiagram A) where
  obj := objX X
  map := mapX X
  split := splitX X
  law := {
    map_id x := (fullInclusionX X x).ext (commutesMapX ..) (.id _) (X.law.map_id _)
    map_comp f g := (fullInclusionX X _).ext (commutesMapX ..) ((commutesMapX X f).map (commutesMapX X g))
      (X.law.map_comp f g)
    nat e := ((fullInclusion A _).tensor (fullInclusionX X _)).ext
      ((commutesMapX X _).map (commutesSplitX ..))
      ((commutesSplitX X _).map ((commutesMap A _).compose (commutesMapX ..)))
      (X.law.nat e)
    coassoc p q r s :=
      ((fullInclusion A _).tensor ((fullInclusion A _).tensor (fullInclusionX X _))).ext
        ((commutesSplitX X p).map (((commutesSplit A q).pasteRight _).map (.associator ..)))
        ((commutesSplitX X r).map ((commutesSplitX X s).pasteLeft _))
        (X.law.coassoc p q r s)

    start x := ((FullInclusion.id _).tensor (fullInclusionX X x)).ext
      ((commutesSplitX X _).map ((commutesUnit A _).pasteRight _))
      (.leftUnitor _) (X.law.start x)
  }

theorem moduleDiagram_segal (s : X.Segal) : (moduleDiagram X).Segal :=
  fun _ _ _ p => (fullInclusionX X _).liftWeakEquivalence ((fullInclusion A _).tensor
      (fullInclusionX X _))
    (commutesSplitX X p) (s p) (fun a => ⟨a.2, rfl⟩)

def moduleDiagramUp : ModuleDiagram.Map (algebraInclusion A) (moduleDiagram X) X where
  app := includePointX X
  maps := ⟨fun f => (commutesMapX X f).eqn, fun p => (commutesSplitX X p).eqn.symm⟩

end ConstantRestriction

abbrev constantAt {V : Type} (v : V) : Unit → V := fun _ => v

namespace RestrictPoint

variable {V : Type} (A : AlgebraDiagram V DGCat) (v : V)

abbrev restrictedAlgebra := ConstantRestriction.constantAlgebraDiagram (A.via (constantAt v))

def algebraInclusion : AlgebraDiagram.Map (constantAt v) (restrictedAlgebra A v) A where
  app := (ConstantRestriction.algebraInclusion _).app
  maps :=
    let m := (ConstantRestriction.algebraInclusion (A.via (constantAt v))).maps
    ⟨m.nat, m.split, m.unit⟩

lemma segal_act (s : A.Segal) : (restrictedAlgebra A v).Segal :=
  ConstantRestriction.algebra_segal _ (fun _ _ _ p => s (p.relabel (constantAt v)))

lemma algebra_fullInclusion (x : VertexString Unit) :
    FullInclusion ((algebraInclusion A v).app x) :=
  ConstantRestriction.fullInclusion ..

variable {A} (X : ModuleDiagram A)

abbrev restrictedModuleDiagram (X : ModuleDiagram A) (v : V) :=
  ConstantRestriction.moduleDiagram (X.via (constantAt v))

def moduleInclusion (X : ModuleDiagram A) (v : V) :
    ModuleDiagram.Map (algebraInclusion A v) (restrictedModuleDiagram X v) X where
  app := (ConstantRestriction.moduleDiagramUp _).app
  maps :=
    let m := (ConstantRestriction.moduleDiagramUp (X.via (constantAt v))).maps
    ⟨m.nat, m.split⟩

lemma segal_row (s : X.Segal) : (restrictedModuleDiagram X v).Segal :=
  ConstantRestriction.moduleDiagram_segal _ (fun _ _ _ p => s (p.relabel (constantAt v)))

lemma carry_fullInclusion (x : VertexString Unit) : FullInclusion ((moduleInclusion X v).app x) :=
  ConstantRestriction.fullInclusionX ..

end RestrictPoint
end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory OAI.CategoryTheory.DG.DGCat

variable {V : Type} {v : V}
  {B₀ : AlgebraDiagram Unit DGCat} {B A : AlgebraDiagram V DGCat}
  {F₀ : ModuleDiagram B₀} {F : ModuleDiagram B} {X Y : ModuleDiagram A}
  {b : AlgebraDiagram.Map (constantAt v) B₀ B}

/-- Every object maps the same as some degeneracy. -/
def PreservesMarks (b : AlgebraDiagram.Map (constantAt v) B₀ B) : Prop :=
  ∀ x i, ∃ j, (b.app x).obj i =
    (b.app x).obj ((B₀.map (unaryInclusion false x)).obj j)

def PreservesMarksModuleDiagram (f : ModuleDiagram.Map b F₀ F) : Prop :=
  ∀ x i, ∃ j, (f.app x).obj i =
    (f.app x).obj ((F₀.map (unaryInclusion true x)).obj j)

lemma PreservesMarks.compAlgebraMap (h : PreservesMarks b) (a : AlgebraDiagram.Hom B A) :
    PreservesMarks (b.comp a) := by
  intro x i
  obtain ⟨j, e⟩ := h x i
  exact ⟨j, congrArg (a.app _).obj e⟩

lemma PreservesMarksModuleDiagram.thenModuleDiagram {f : ModuleDiagram.Map b F₀ F}
    (h : PreservesMarksModuleDiagram f)
    {a : AlgebraDiagram.Hom B A} (x : ModuleDiagram.Map a F X) :
    PreservesMarksModuleDiagram (f.comp x) := by
  intro p i
  obtain ⟨j, e⟩ := h p i
  exact ⟨j, congrArg (x.app _).obj e⟩

lemma FullInclusion.opp {C D : DGCat} {u : C ⟶ D}
    (h : FullInclusion u) : FullInclusion (DGCat.opp.map u) := by
  cases h
  rename_i s hs
  exact FullInclusion.ofInjectiveObjects (A := DGCat.opp.obj D) s hs

/-! ## Lifting -/

section
variable {J : AlgebraDiagram Unit DGCat} {G : ModuleDiagram J}
  (j : AlgebraDiagram.Map (constantAt v) J B)
    (dock : ∀ x, FullInclusion (j.app x))

include dock

lemma PreservesMarks.lift (h : PreservesMarks b) : ∃ a : AlgebraDiagram.Hom B₀ J, a.comp j = b := by
  have fac (x) : ∃ g : B₀.obj x ⟶ J.obj x, g ≫ j.app x = b.app x := by
    refine (dock x).covers _ (fun i => ?_)
    obtain ⟨k, e⟩ := h x i
    rw [e]
    refine ⟨(J.map (unaryInclusion false x)).obj (ConstantRestriction.unitObj J), ?_⟩
    refine (obj_congr (j.maps.nat (unaryInclusion false x)) _).trans
      (Eq.trans ?_ (obj_congr (b.maps.nat (unaryInclusion false x)).symm k))
    have q := obj_bijective (B.unit v)
    exact congrArg (B.map ((unaryInclusion false x).relabel (constantAt v))).obj (q.1 rfl)
  choose g w using fac

  suffices m : AlgebraDiagram.Maps id B₀ J g by
    exact ⟨⟨g, m⟩, AlgebraDiagram.Map.ext (funext w)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y f
    change _ = _ ≫ J.map f
    have := (dock y).mono
    rw [← cancel_mono (j.app y), Category.assoc, Category.assoc, w,
      j.maps.nat, ← Category.assoc, w, b.maps.nat]
  · intro x l r p
    change _ ≫ J.split p = _
    have := ((dock l).tensor (dock r)).mono
    rw [← cancel_mono (j.app l ⊗ₘ j.app r), Category.assoc, Category.assoc,
      ← j.maps.split, tensorHom_comp_tensorHom, w, w, ← Category.assoc, w]
    exact b.maps.split p
  · intro p
    change _ ≫ J.unit p = _
    rw [← j.maps.unit, ← Category.assoc, w]
    exact b.maps.unit p

lemma PreservesMarksModuleDiagram.lift {f : ModuleDiagram.Map b F₀ F}
    (h : PreservesMarksModuleDiagram f)
    (a : AlgebraDiagram.Hom B₀ J) (e : a.comp j = b)
    (k : ModuleDiagram.Map j G F) (d : ∀ x, FullInclusion (k.app x))
    (surj : Function.Surjective (k.atVertex ()).obj) :
    ∃ t : ModuleDiagram.Map a F₀ G, (t.comp k).Agree f := by
  have fac (x) : ∃ g : F₀.obj x ⟶ G.obj x, g ≫ k.app x = f.app x := by
    refine (d x).covers _ (fun i => ?_)
    obtain ⟨p, ep⟩ := h x i
    obtain ⟨q, eq⟩ := surj ((f.atVertex ()).obj p)
    rw [ep]
    exact ⟨(G.map (unaryInclusion true x)).obj q,
      (obj_congr (k.maps.nat (unaryInclusion true x)) _).trans
        ((congrArg (F.map ((unaryInclusion true x).relabel (constantAt v))).obj eq).trans
          (obj_congr (f.maps.nat (unaryInclusion true x)).symm p))⟩
  choose g w using fac
  suffices m : ModuleDiagram.Maps a F₀ G g by exact ⟨⟨g,m⟩, w⟩
  refine ⟨?_, ?_⟩
  · intro x y s
    change _ = _ ≫ G.map s
    have := (d y).mono
    rw [← cancel_mono (k.app y), Category.assoc, Category.assoc, w,
      k.maps.nat, ← Category.assoc, w, f.maps.nat]
  · intro x l r p
    change _ ≫ G.split p = _
    have := ((dock l).tensor (d r)).mono
    rw [← cancel_mono (j.app l ⊗ₘ k.app r), Category.assoc, Category.assoc,
      ← k.maps.split, tensorHom_comp_tensorHom, w,
      show a.app l ≫ j.app l = b.app l from congrArg (fun u => u.app l) e,
      ← Category.assoc, w]
    exact f.maps.split p

end

lemma fills_unaryInclusion {J : AlgebraDiagram Unit DGCat} {G : ModuleDiagram J}
    {a : AlgebraDiagram.Hom B₀ J} (t : ModuleDiagram.Map a F₀ G)
    (surj : ∀ x, Function.Surjective (G.map (unaryInclusion true x)).obj)
    (fills : SplitGenerates (t.atVertex ())) (x) : SplitGenerates (t.app x) := by
  have s : SplitGenerates (G.map (unaryInclusion true x)) := by
    intro M e
    refine ((weakEq_morita _).mp (WeakEq.id (G.obj x))).2 M (fun y => ?_)
    obtain ⟨p, rfl⟩ := surj x y
    exact e p
  apply SplitGenerates.of_comp (f := F₀.map (unaryInclusion true x))
  rw [t.maps.nat]
  exact fills.comp s

namespace RestrictPoint

abbrev envelopingInclusion (A : AlgebraDiagram V DGCat) (v : V) :=
  (algebraInclusion A v).tensor (algebraInclusion A v).op

abbrev pair (X Y : ModuleDiagram A) (v : V) :=
  (moduleInclusion Y v).tensor (moduleInclusion X v).op

lemma envelopingInclusion_fullInclusion (A : AlgebraDiagram V DGCat) (v : V) (x) :
    FullInclusion ((envelopingInclusion A v).app x) :=
  (algebra_fullInclusion A v x).tensor (algebra_fullInclusion A v x).opp

lemma pair_fullInclusion (X Y : ModuleDiagram A) (v : V) (x) :
    FullInclusion ((pair X Y v).app x) :=
  (carry_fullInclusion v Y x).tensor (carry_fullInclusion v X x).opp

lemma pair_bare (X Y : ModuleDiagram A) (v : V) :
    (pair X Y v).atVertex () = 𝟙 _ :=
  (congrArg (𝟙 _ ⊗ₘ ·) (DGCat.opp.map_id (X.atVertex v))).trans (id_tensorHom_id ..)

lemma algebra_quasi (A : AlgebraDiagram V DGCat) (v : V) : (algebraInclusion A v).diagonal.Quasi :=
  AlgebraDiagram.Map.diagonal_quasi (fun x => (algebra_fullInclusion A v x).fullyFaithful)

variable {K : AlgebraRep B} {Z : DGCat} {e : V → ℤ}
  {S : Transposition K F Z e X Y}
  {K₀ : AlgebraRep B₀} {Z₀ : DGCat}

structure RestrictionLift
    (S : Transposition K F Z e X Y)
    (C : ModuleCocone K₀ F₀ Z₀)
    (c : AlgebraRep.Map b K₀ K)
    (f : ModuleDiagram.Map b F₀ F)
    (z : Z₀ ⟶ Z) where
  coaction : ModuleCocone.Change c f z C S.cocone
  valid : S.Hypotheses
  regular : C.IsDerivedEquivalence
  segalAlgebra : K₀.Segal
  segalModule : F₀.Segal
  quasi : c.Quasi
  preservesMarks : PreservesMarks b
  preservesModuleMarks : PreservesMarksModuleDiagram f
  fullyFaithful (x) : DGCat.QuasiFullyFaithful (f.app x)
  vertex : WeakEq (f.atVertex ())

abbrev RestrictedData (_S : Transposition K F Z e X Y) (v : V)
    (K₀ : AlgebraRep B₀) (F₀ : ModuleDiagram B₀) (Z₀ : DGCat) :=
  Transposition K₀ F₀ Z₀ (e ∘ constantAt v) (restrictedModuleDiagram X v)
    (restrictedModuleDiagram Y v)

variable {C : ModuleCocone K₀ F₀ Z₀}
    {c : AlgebraRep.Map b K₀ K}
    {f : ModuleDiagram.Map b F₀ F}
    {z : Z₀ ⟶ Z}

namespace RestrictionLift

variable (D : RestrictionLift S C c f z)
include D

lemma liftsEnvelopingMap :
    ∃ a : AlgebraDiagram.Hom B₀ ((restrictedAlgebra A v).tensor (restrictedAlgebra A v).op),
      a.comp (envelopingInclusion A v) = b.comp S.diagonalComparison.pair :=
  (D.preservesMarks.compAlgebraMap S.diagonalComparison.pair).lift _
    (envelopingInclusion_fullInclusion A v)

lemma quasiTint : (c.twist (e := e ∘ constantAt v) (s := e) (fun _ => rfl)).Quasi :=
  D.quasi.twist _

def evaluationData : DiagonalComparison (K₀.twist (e ∘ constantAt v)) (restrictedAlgebra A v) :=
  S.diagonalComparison.pull D.quasiTint (algebra_quasi A v) D.liftsEnvelopingMap.choose_spec

lemma liftsSegalRole :
    ∃ t : ModuleDiagram.Map D.evaluationData.pair F₀ ((restrictedModuleDiagram Y v).tensor
        (restrictedModuleDiagram X v).op),
      (t.comp (pair X Y v)).Agree (f.comp S.split) :=
  (D.preservesModuleMarks.thenModuleDiagram S.split).lift _
    (envelopingInclusion_fullInclusion A v)
    D.evaluationData.pair D.liftsEnvelopingMap.choose_spec _ (pair_fullInclusion X Y v)
    (by rw [pair_bare]; exact Function.surjective_id)

def restrictPoint : RestrictedData S v K₀ F₀ Z₀ where
  cocone := C
  diagonalComparison := D.evaluationData
  split := D.liftsSegalRole.choose

def change :
    Transposition.Change z (moduleInclusion X v) (moduleInclusion Y v) D.restrictPoint S where
  algebraMap := b
  repMap := c
  moduleMap := f
  cocone := D.coaction
  preservesShift _ := rfl
  matched := S.diagonalComparison.compatible_pull D.quasiTint (algebra_quasi A v) D.liftsEnvelopingMap.choose_spec
  split := D.liftsSegalRole.choose_spec

lemma split_square (x : VertexString Unit) :
    D.restrictPoint.split.app x ≫ (pair X Y v).app x =
      f.app x ≫ S.split.app (x.relabel (constantAt v)) :=
  D.change.split x

lemma split_bare : D.restrictPoint.split.atVertex () = f.atVertex () ≫ S.split.atVertex v := by
  have h : _ ≫ (pair X Y v).atVertex () = _ := D.split_square (one ())
  rw [pair_bare, comp_id] at h
  exact h

lemma weak_split (x) : WeakEq (D.restrictPoint.split.app x) := by
  constructor
  · refine QuasiFullyFaithful.left ?_ (pair_fullInclusion X Y v x).fullyFaithful
    rw [split_square]
    exact (D.fullyFaithful _).comp (D.valid.split _).1
  · refine fills_unaryInclusion D.restrictPoint.split
      (fun _ p => ⟨p, rfl⟩) ?_ x
    rw [split_bare]
    exact D.vertex.2.comp (D.valid.split (one v)).2

lemma restrictPoint_valid : D.restrictPoint.Hypotheses where
  equivalence := D.regular
  repSegal := D.segalAlgebra
  moduleSegal := D.segalModule
  algebraSegal := segal_act A v D.valid.algebraSegal
  left := segal_row v X D.valid.left
  right := segal_row v Y D.valid.right
  split := D.weak_split

end RestrictionLift
end RestrictPoint
end EasternComparison

end

end OAI.Geometry.ExoticSphere
