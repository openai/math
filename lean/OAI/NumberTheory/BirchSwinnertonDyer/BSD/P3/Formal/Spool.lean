module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Subobjects
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Filtered-object tags

Suppose X in A has a family of subobjects ("stages") indexed by a
cofiltered and filtered category I.

Suppose A has exact limits of shape I. On X in Ind A we get:

* k, the intersection of all stages
* b, the union of all stages
* f, the formal quotient b/k (e.g. if A itself is pro, this represents
  the desired ind-pro presentation of stages modulo deep stages).

Likewise at any individual stage Y we get the same k, b=Y, and
f=Y/k.

This file refers only to these filtrations and such tags.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Formal

namespace Feeds
variable {C : Type*} [Category* C] {X Y Z T : C}

lemma refl (f : X ⟶ Y) : Feeds f f := ⟨𝟙 _,Category.id_comp _⟩

lemma trans {f : X ⟶ Y} {g : Z ⟶ Y} {h : T ⟶ Y}
    (a : Feeds f g) (b : Feeds g h) : Feeds f h := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨_,Category.assoc ..⟩

lemma pre (i : T ⟶ Z) {f : X ⟶ Y} {g : Z ⟶ Y} (a : Feeds f g) :
    Feeds f (i ≫ g) := a.trans ⟨_,rfl⟩

lemma post {f : X ⟶ Y} {g : Z ⟶ Y} (a : Feeds f g) (i : Y ⟶ T) :
    Feeds (f ≫ i) (g ≫ i) := by
  obtain ⟨_,rfl⟩ := a; exact ⟨_,(Category.assoc ..).symm⟩

lemma strip (i : Y ⟶ T) [Mono i] {f : X ⟶ Y} {g : Z ⟶ Y}
    (a : Feeds (f ≫ i) (g ≫ i)) : Feeds f g := by
  obtain ⟨k,h⟩ := a
  exact ⟨k, (cancel_mono i).mp ((Category.assoc ..).trans h)⟩

lemma map {D : Type*} [Category* D] (F : C ⥤ D) {f : X ⟶ Y} {g : Z ⟶ Y}
    (a : Feeds f g) : Feeds (F.map f) (F.map g) := by
  obtain ⟨_,rfl⟩ := a; exact ⟨_,(F.map_comp ..).symm⟩

lemma of_legs [Abelian C] {f : X ⟶ Y} [Mono f] {J : Type*} [Category* J]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) {g : c.pt ⟶ Y}
    (h : ∀ i, Feeds f (c.ι.app i ≫ g)) :
    Feeds f g := by
  have s := IsSES.cokernel f
  have z : g ≫ cokernel.π f = 0 := by
    refine hc.hom_ext (fun i => ?_)
    obtain ⟨_,e⟩ := h i
    erw [← Category.assoc, ← e, Category.assoc, s.zero, comp_zero, comp_zero]
  exact ⟨_,s.lift_f _ z⟩

lemma of_isIso (f : X ⟶ Y) [IsIso f] (g : Z ⟶ Y) : Feeds f g :=
  ⟨g ≫ inv f, by simp⟩

end Feeds

namespace FTag

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

lemma Maps.ses {t : FTag X} {u : FTag Y} {v : FTag Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : t.Maps u f) (b : u.Maps v g) (hk : IsSES a.k b.k) (hb : IsSES a.b b.b) (c) :
    IsSES (a.child c) (b.child c) :=
  a.relates.child_isSES b.relates hk hb c

end FTag

universe v u

/-- Stages in A. -/
structure Spool (I : Type) [SmallCategory I] (A : Type u) [Category.{v} A] where
  D : I ⥤ A
  total : A
  join (i) : D.obj i ⟶ total
  mono (i) : Mono (join i)
  w {i j} (f : i ⟶ j) : D.map f ≫ join j = join i

namespace Spool
attribute [instance] mono
attribute [reassoc] w

variable {I : Type} [SmallCategory I] {A : Type u} [Category.{v} A]
variable (X : Spool I A)

section
variable {B : Type*} [Category* B] (F : A ⥤ B) [F.PreservesMonomorphisms]

abbrev push : Spool I B where
  D := X.D ⋙ F
  total := F.obj X.total
  join i := F.map (X.join i)
  mono i := inferInstanceAs (Mono (F.map (X.join i)))
  w f := ((F.map_comp ..).symm.trans (congrArg (F.map ·) (X.w f)))

end

variable [Abelian A]

/-- Diagram in Ind A. -/
abbrev stages := X.D ⋙ Ind.yoneda
abbrev inlet (i) : X.stages.obj i ⟶ Ind.yoneda.obj X.total :=
  Ind.yoneda.map (X.join i)

instance (i) : Mono (X.inlet i) := by
  exact inferInstanceAs (Mono (Ind.yoneda.map (X.join i)))

@[reassoc] lemma ingoing {i j} (f : i ⟶ j) :
    X.stages.map f ≫ X.inlet j = X.inlet i :=
  (X.push Ind.yoneda).w f

variable [IsFiltered I]

def bound : colimit X.stages ⟶ Ind.yoneda.obj X.total :=
  colimit.desc X.stages (Cocone.mk _ {
    app := X.inlet
    naturality := fun _ _ f =>
      (X.ingoing f).trans (Category.comp_id _).symm })

@[reassoc] lemma ι_bound (i) :
    colimit.ι X.stages i ≫ X.bound = X.inlet i :=
  colimit.ι_desc ..

attribute [local instance] IsFiltered.isConnected

instance : Mono X.bound :=
  (colimit.isColimit _).mono_of_mono_comp X.bound fun i => (X.ι_bound i).symm ▸ inferInstance

variable [HasLimitsOfShape I A]

/-- Meet object and its lines. -/
abbrev core := Ind.yoneda.obj (limit X.D)

def port (i) : X.core ⟶ X.stages.obj i := Ind.yoneda.map (limit.π X.D i)

def portCone : Cone X.stages :=
  Ind.yoneda.mapCone (limit.cone X.D)

def portCone_isLimit : IsLimit X.portCone :=
  isLimitOfPreserves Ind.yoneda (limit.isLimit _)

omit [Abelian A] [IsFiltered I] in
lemma port_ext {W} {f g : W ⟶ X.core} (h : ∀ i, f ≫ X.port i = g ≫ X.port i) : f = g :=
  X.portCone_isLimit.hom_ext h

omit [Abelian A] [IsFiltered I] in
@[reassoc] lemma port_w {i j} (f : i ⟶ j) :
    X.port i ≫ X.stages.map f = X.port j :=
  X.portCone.w f

def place : X.core ⟶ colimit X.stages :=
  X.port (Classical.arbitrary I) ≫ colimit.ι X.stages _

omit [Abelian A] in
lemma port_place (i) : X.port i ≫ colimit.ι X.stages i = X.place := by
  have h {j k} (f : j ⟶ k) :
      X.port j ≫ colimit.ι X.stages j = X.port k ≫ colimit.ι X.stages k := by
    rw [← X.port_w f, Category.assoc, colimit.w]
  exact (h (IsFiltered.leftToMax i (Classical.arbitrary I))).trans
    (h (IsFiltered.rightToMax i _)).symm

lemma port_bound (i) : X.port i ≫ X.inlet i = X.place ≫ X.bound := by
  rw [← X.port_place i, Category.assoc, X.ι_bound]

instance (i) : Mono (X.port i) where
  right_cancellation f g e := X.port_ext (fun j => by
    rw [← cancel_mono (X.inlet j), Category.assoc, Category.assoc, X.port_bound,
      ← X.port_bound i, ← Category.assoc, e, Category.assoc])

instance : Mono X.place := by
  have : Mono (X.place ≫ X.bound) := by rw [← X.port_bound (Classical.arbitrary I)]; infer_instance
  exact mono_of_mono _ X.bound

/-- Tag on the total and on stages. -/
abbrev tag : FTag (Ind.yoneda.obj X.total) := FTag.pair X.place X.bound
abbrev stalk (i) : FTag (X.stages.obj i) := FTag.pair (X.port i) (𝟙 _)

lemma feeds_b {P} (x : Ind.yoneda.obj P ⟶ Ind.yoneda.obj X.total) :
    Feeds X.tag.ba x ↔ ∃ i, Feeds (X.inlet i) x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨i,u,rfl⟩ := Ind.stage (colimit.isColimit X.stages) g
    exact ⟨i,u,((Category.assoc ..).trans
      (congrArg (u ≫ ·) (X.ι_bound i))).symm⟩
  · rintro ⟨i,h⟩; exact Feeds.trans ⟨_,X.ι_bound i⟩ h

set_option backward.isDefEq.respectTransparency false in
lemma feeds_k {U} (x : U ⟶ Ind.yoneda.obj X.total) :
    Feeds X.tag.ka x ↔ ∀ i, Feeds (X.inlet i) x := by
  refine ⟨fun h i => Feeds.trans ⟨_,X.port_bound i⟩ h,fun h => ?_⟩
  choose g hg using h
  let c : Cone X.stages := Cone.mk U {
    app := g
    naturality := fun i j f => (Category.id_comp _).trans ((cancel_mono (X.inlet j)).mp (by
      rw [Category.assoc, X.ingoing, hg, hg])) }
  let i := Classical.arbitrary I
  have h : X.portCone_isLimit.lift c ≫ X.port i = g i := X.portCone_isLimit.fac c i
  refine ⟨X.portCone_isLimit.lift c, ?_⟩
  rw [show X.tag.ka = _ from (X.port_bound i).symm, ← Category.assoc,h,hg]

lemma stalk_ka (i) : (X.stalk i).ka = X.port i := Category.comp_id _
lemma feeds_stalk {i U} (x : U ⟶ X.stages.obj i) :
    Feeds (X.stalk i).ka x ↔ Feeds X.tag.ka (x ≫ X.inlet i) := by
  rw [X.stalk_ka, show X.tag.ka = _ from (X.port_bound i).symm]
  exact ⟨fun h => h.post _,Feeds.strip _⟩

variable {X} {Y Z : Spool I A}

/-- A map respecting stage lattices in both directions. -/
structure Regulated (X Y : Spool I A) (x : Ind.yoneda.obj X.total ⟶ Ind.yoneda.obj Y.total) :
    Prop where
  bounded : ∀ i, ∃ j, Feeds (Y.inlet j) (X.inlet i ≫ x)
  continuous : ∀ j, ∃ i, Feeds (Y.inlet j) (X.inlet i ≫ x)

variable {x : Ind.yoneda.obj X.total ⟶ Ind.yoneda.obj Y.total}

lemma Regulated.maps (h : Regulated X Y x) : X.tag.Maps Y.tag x := by
  refine FTag.Maps.iff_factors.mpr ⟨(Y.feeds_k _).mpr (fun j => ?_),
    Feeds.of_legs (colimit.isColimit X.stages) (fun i => ?_)⟩
  · obtain ⟨i,r⟩ := h.continuous j
    rw [show X.tag.ka = _ from (X.port_bound i).symm, Category.assoc]
    exact r.pre _
  · obtain ⟨j,r⟩ := h.bounded i
    change Feeds Y.bound (colimit.ι X.stages i ≫ X.bound ≫ x)
    rw [X.ι_bound_assoc]
    exact Feeds.trans ⟨_,Y.ι_bound j⟩ r

variable {i j : I} {f : X.stages.obj i ⟶ Y.stages.obj j}

lemma k_stage (h : X.tag.Maps Y.tag x) (w : X.inlet i ≫ x = f ≫ Y.inlet j) :
    h.k ≫ Y.port j = X.port i ≫ f := by
  rw [← cancel_mono (Y.inlet j), Category.assoc, Category.assoc, ← w, ← Category.assoc (X.port _),
    X.port_bound, Y.port_bound]
  exact h.ka

lemma b_stage (h : X.tag.Maps Y.tag x) (w : X.inlet i ≫ x = f ≫ Y.inlet j) :
    colimit.ι X.stages i ≫ h.b = f ≫ colimit.ι Y.stages j := by
  have e : h.b ≫ Y.bound = X.bound ≫ x := h.ba
  rw [← cancel_mono Y.bound, Category.assoc, Category.assoc, e,
    X.ι_bound_assoc, Y.ι_bound, w]

lemma stalk_maps (h : X.tag.Maps Y.tag x) (w : X.inlet i ≫ x = f ≫ Y.inlet j) :
    (X.stalk i).Maps (Y.stalk j) f :=
  FTag.Maps.mk h.k f (by rw [X.stalk_ka,Y.stalk_ka]; exact k_stage h w)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

lemma stalk_k (h : X.tag.Maps Y.tag x) (w : X.inlet i ≫ x = f ≫ Y.inlet j)
    (m : (X.stalk i).Maps (Y.stalk j) f) :
    m.k = h.k := by
  rw [← cancel_mono (Y.port j), k_stage h w]
  simpa only [X.stalk_ka, Y.stalk_ka] using m.ka

lemma stalk_b (m : (X.stalk i).Maps (Y.stalk j) f) : m.b = f :=
  (Category.comp_id _).symm.trans (m.ba.trans (Category.id_comp _))

lemma inlet_maps (X : Spool I A) (i) : (X.stalk i).Maps X.tag (X.inlet i) :=
  FTag.Maps.mk (𝟙 _) (colimit.ι X.stages i)
    ((Category.id_comp _).trans (by rw [X.stalk_ka]; exact (X.port_bound i).symm))
    ((X.ι_bound i).trans (Category.id_comp _).symm)

/-- Square stagewise. -/
structure Tracks (X Y : Spool I A) (x : Ind.yoneda.obj X.total ⟶ Ind.yoneda.obj Y.total) where
  line : X.D ⟶ Y.D
  square (i : I) : X.inlet i ≫ x = Ind.yoneda.map (line.app i) ≫ Y.inlet i

namespace Tracks

variable (t : Tracks X Y x)
variable (h : X.tag.Maps Y.tag x)

include t in
omit [Abelian A] [IsFiltered I] [HasLimitsOfShape I A] in
lemma regulates : Regulated X Y x :=
  ⟨fun i => ⟨i, _, (t.square i).symm⟩,fun i => ⟨i, _, (t.square i).symm⟩⟩

lemma k : h.k = Ind.yoneda.map (limMap t.line) :=
  Y.port_ext (fun i =>
    (k_stage h (t.square i)).trans
      ((Ind.yoneda.map_comp ..).symm.trans
        ((congrArg (Ind.yoneda.map ·) (limMap_π t.line i).symm).trans
          (Ind.yoneda.map_comp ..))))

variable {y : Ind.yoneda.obj Y.total ⟶ Ind.yoneda.obj Z.total}
variable (u : Tracks Y Z y) (w : Y.tag.Maps Z.tag y)
variable (s : ∀ i, IsSES (t.line.app i) (u.line.app i))
include s

lemma b_ses : IsSES h.b w.b :=
  IsSES.of_isColimit (colimit.isColimit X.stages) (colimit.isColimit Y.stages)
    (colimit.isColimit Z.stages) (Functor.whiskerRight t.line _) (Functor.whiskerRight u.line _)
    (fun i => (s i).map Ind.yoneda) (fun i => b_stage h (t.square i)) (fun i => b_stage w (u.square i))

variable [HasExactLimitsOfShape I A]

lemma k_ses : IsSES h.k w.k := by
  rw [t.k,u.k]
  exact ((IsSES.of_app s).map lim).map _

lemma ses (c) : IsSES (h.child c) (w.child c) :=
  h.ses w (t.k_ses h u w s) (t.b_ses h u w s) c

lemma stage_ses (l : I)
    (m : (X.stalk l).Maps (Y.stalk l) (Ind.yoneda.map (t.line.app l)))
    (n : (Y.stalk l).Maps (Z.stalk l) (Ind.yoneda.map (u.line.app l))) (c) :
    IsSES (m.child c) (n.child c) := by
  refine m.ses n ?_ ?_ c
  · rw [stalk_k t.regulates.maps (t.square l), stalk_k u.regulates.maps (u.square l)]
    exact t.k_ses _ u _ s
  · rw [stalk_b,stalk_b]
    exact (s l).map _

end Tracks
end Spool
end BSD.P3.Formal

end OAI.NumberTheory.BirchSwinnertonDyer
