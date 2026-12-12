import OAI.CategoryTheory.GroupoidCoefficients.FreePresentations
import OAI.RepresentationTheory.Graded.MatrixLabels

/-!
A square of groupoids with compatible free presentations restricts to a diagram on selected objects.
Disjoint unions and empty groupoids give basic examples.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory DG OAI.RepresentationTheory.Graded

universe u v u' v'

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]

structure PresentationDiagram (J : Type u) [Category.{v} J]
    [HasProjections J] extends SlotSystem J where
  [groupoid : ∀ x, Groupoid.{0} (slotsAt x)]
  generators (x : J) : Generators (slotsAt x)
  free (x : J) : (generators x).Free
  along {x y : J} {f : x ⟶ y} : Active f → slotsAt x ⥤ slotsAt y
  project {x y : J} {p : x ⟶ y} : Projects p → slotsAt y ⥤ slotsAt x
  loc_along {x y : J} {f : x ⟶ y} (hf : Active f) (s : slotsAt x) :
    loc f s = some ((along hf).obj s)
  loc_project {x y : J} {p : x ⟶ y} (hp : Projects p) (t : slotsAt y) :
    loc p ((project hp).obj t) = some t
  along_id (x : J) : along (Active.id x) = 𝟭 _
  project_id (x : J) : project (Projects.id_mem x) = 𝟭 _
  along_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g) :
    along (hf.comp hg) = along hf ⋙ along hg
  project_comp {x y z : J} {p : x ⟶ y} {q : y ⟶ z} (hp : Projects p) (hq : Projects q) :
    project (Projects.comp_mem _ _ hp hq) = project hq ⋙ project hp
  rectangle {x y a b : J} {f : x ⟶ y} {g : a ⟶ b} {p : x ⟶ a} {q : y ⟶ b}
    (hf : Active f) (hg : Active g) (hp : Projects p) (hq : Projects q) :
    f ≫ q = p ≫ g → project hp ⋙ along hf = along hg ⋙ project hq
  project_full {x y : J} {p : x ⟶ y} (hp : Projects p) : (project hp).Full
  project_faithful {x y : J} {p : x ⟶ y} (hp : Projects p) : (project hp).Faithful
  cosieve {x y : J} {p : x ⟶ y} (hp : Projects p) {t : slotsAt y} {s : slotsAt x}
    (f : (project hp).obj t ⟶ s) : ∃ u, (project hp).obj u = s

namespace PresentationDiagram

variable {x y z : J}

attribute [instance] groupoid project_full project_faithful

def presentedGroupoid (E : PresentationDiagram J) (x : J) : PresentedGroupoid where
  V := E.slotsAt x
  generators := E.generators x
  free := E.free x

theorem along_obj (E : PresentationDiagram J) {f : x ⟶ y} (hf : Active f) (s : E.slotsAt x) :
    (E.along hf).obj s = E.targetSlot hf s :=
  Option.some.inj ((E.loc_along hf s).symm.trans (E.loc_active hf s))

theorem project_obj (E : PresentationDiagram J) {p : x ⟶ y} (hp : Projects p) (t : E.slotsAt y) :
    (E.project hp).obj t = E.sourceSlot hp t :=
  (E.loc_projects hp _ _).mp (E.loc_project hp t)

@[ext]
structure Hom (E D : PresentationDiagram J) where
  app (x : J) : E.slotsAt x ⥤ D.slotsAt x
  along {x y : J} {f : x ⟶ y} (hf : Active f) :
    app x ⋙ D.along hf = E.along hf ⋙ app y
  project {x y : J} {p : x ⟶ y} (hp : Projects p) :
    app y ⋙ D.project hp = E.project hp ⋙ app x
  natural {x y : J} (f : x ⟶ y) (s : E.slotsAt x) :
    D.loc f ((app x).obj s) = (E.loc f s).map (app y).obj

variable {E D A : PresentationDiagram J}

def Hom.fiber (e : E.Hom D) : E.toSlotSystem.Hom D.toSlotSystem where
  app x := (e.app x).obj
  natural := e.natural

variable {F : K ⥤ J}

theorem along_congr (E : PresentationDiagram J) {f g : x ⟶ y}
    (hf : Active f) (hg : Active g) (e : f = g) : E.along hf = E.along hg := by subst g; rfl

theorem project_congr (E : PresentationDiagram J) {p q : x ⟶ y}
    (hp : Projects p) (hq : Projects q) (e : p = q) : E.project hp = E.project hq := by subst q; rfl

def pull (E : PresentationDiagram J) (h : PreservesCuts F) : PresentationDiagram K where
  slotsAt x := E.slotsAt (F.obj x)
  loc f := E.loc (F.map f)
  loc_id s := by rw [F.map_id,E.loc_id]
  loc_comp f g s := by rw [F.map_comp,E.loc_comp]
  active hf := E.active (h.active hf)
  projects hp := E.projects (h.projects hp)
  cuts c := E.cuts (h.cuts c)
  empty_of_empty i := E.empty_of_empty (h.blank _ i)
  generators x := E.generators _
  free x := E.free _
  along hf := E.along (h.active hf)
  project hp := E.project (h.projects hp)
  loc_along hf := E.loc_along (h.active hf)
  loc_project hp := E.loc_project (h.projects hp)
  along_id x := (E.along_congr _ _ (F.map_id _)).trans (E.along_id _)
  project_id x := (E.project_congr _ _ (F.map_id _)).trans (E.project_id _)
  along_comp hf hg := (E.along_congr _ _ (F.map_comp ..)).trans (E.along_comp ..)
  project_comp hp hq := (E.project_congr _ _ (F.map_comp ..)).trans (E.project_comp ..)
  rectangle _ _ _ _ e := E.rectangle _ _ _ _ (by rw [← F.map_comp, e, F.map_comp])
  project_full hp := E.project_full (h.projects hp)
  project_faithful hp := E.project_faithful (h.projects hp)
  cosieve hp _ _ f := E.cosieve (h.projects hp) f

end PresentationDiagram

variable {S T : Type} {X : Type} [Groupoid.{0} X]

def fromDiscretePresentation (f : S → X) : (discretePresentation S).V ⥤ X :=
  ((discretePresentation S).functorData f (fun e => Empty.elim e)).functor

theorem discretePresentation_ext {F G : (discretePresentation S).V ⥤ X}
    (e : ∀ s, F.obj s = G.obj s) :
    F = G :=
  (discretePresentation S).functor_ext e fun i => Empty.elim i

instance (S : Type) : Quiver.IsThin (discretePresentation S).V := by
  intro x y
  refine ⟨fun f g => ?_⟩
  rw [(discretePresentation_discrete f).choose_spec, (discretePresentation_discrete g).choose_spec]

instance (F : (discretePresentation S).V ⥤ X) : F.Faithful :=
  ⟨fun _ => Subsingleton.elim ..⟩

theorem intoDiscretePresentation_ext {F G : X ⥤ (discretePresentation S).V}
    (e : ∀ x, F.obj x = G.obj x) :
    F = G := CategoryTheory.Functor.ext e (by intro _ _ g; exact Subsingleton.elim ..)

def intoDiscretePresentation (f : X → S) (h : ∀ {x y}, (x ⟶ y) → f x = f y) :
    X ⥤ (discretePresentation S).V where
  obj := f
  map g := eqToHom (h g)
  map_id _ := rfl
  map_comp _ _ := @Subsingleton.elim (_ ⟶ _ : Type) ((inferInstance : Quiver.IsThin (discretePresentation S).V) _ _) _ _

theorem discretePresentation_full (F : (discretePresentation S).V ⥤ (discretePresentation T).V)
    (h : Injective F.obj) :
    F.Full where
  map_surjective f := ⟨eqToHom (h (discretePresentation_discrete f).choose), Subsingleton.elim ..⟩

def discretePresentationMap (f : S → T) : (discretePresentation S).V ⥤ (discretePresentation T).V :=
  fromDiscretePresentation f

namespace PresentationDiagram

variable {L : SlotSystem J} {E : PresentationDiagram J}

/-- Wiring viewed as static groupoids. -/
def discrete (L : SlotSystem J) : PresentationDiagram J where
  toSlotSystem := L
  groupoid x := (discretePresentation (L.slotsAt x)).groupoid
  generators x := (discretePresentation (L.slotsAt x)).generators
  free x := (discretePresentation (L.slotsAt x)).free
  along hf := discretePresentationMap (L.targetSlot hf)
  project hp := discretePresentationMap (L.sourceSlot hp)
  loc_along hf := L.loc_active hf
  loc_project hp := L.loc_sourceSlot hp
  along_id _ := discretePresentation_ext (X := (discretePresentation _).V) L.targetSlot_id
  project_id _ := discretePresentation_ext (X := (discretePresentation _).V) L.sourceSlot_id
  along_comp hf hg := discretePresentation_ext (X := (discretePresentation _).V) (L.targetSlot_comp hf hg)
  project_comp hp hq := discretePresentation_ext (X := (discretePresentation _).V) (L.sourceSlot_comp hp hq)
  rectangle hf hg hp hq e := discretePresentation_ext (X := (discretePresentation _).V) (L.square hf hg hp hq e)
  project_full hp := discretePresentation_full _ (L.sourceSlot_injective hp)
  project_faithful hp := inferInstanceAs (discretePresentationMap (L.sourceSlot hp)).Faithful
  cosieve _ t _ f := ⟨t, (discretePresentation_discrete f).choose⟩

def toDiscrete (e : E.toSlotSystem.Hom L)
    (h : ∀ (x : J) {s t}, (s ⟶ t) → e.app x s = e.app x t) :
    E.Hom (discrete L) where
  app x := intoDiscretePresentation (e.app x) (h x)
  along hf := intoDiscretePresentation_ext fun s => (e.active hf s).trans (congrArg _ (E.along_obj hf s).symm)
  project hp := intoDiscretePresentation_ext fun t => (e.projects hp t).trans (congrArg _ (E.project_obj hp t).symm)
  natural := e.natural

theorem hom_ext_on_objects (F G : E.Hom (discrete L)) (h : ∀ x s, (F.app x).obj s =
      (G.app x).obj s) :
    F = G := Hom.ext (funext fun x => intoDiscretePresentation_ext (h x))

theorem slots_unique (e d : L.Hom (SlotSystem.slots J)) (x : J) (s : L.slotsAt x) :
    e.app x s = d.app x s := by
  obtain ⟨y, p, hp, h⟩ := HasProjections.proj_exists x {d.app x s}
  change e.app x s ∈ ({d.app x s} : Set (Slot x))
  rw [← h]
  obtain ⟨v,hv⟩ : d.app x s ∈ live p := by rw [h]; exact Set.mem_singleton _
  change (SlotSystem.slots J).loc p (d.app x s) = some v at hv
  rw [d.natural] at hv
  obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.mp hv
  refine ⟨e.app y t, Eq.trans (e.natural _ _) ?_⟩
  rw [ht]
  rfl

/-- Object wiring to slots automatically respects paths. -/
def slots (e : E.toSlotSystem.Hom (SlotSystem.slots J)) :
    E.Hom (discrete (SlotSystem.slots J)) :=
  toDiscrete e (by
    intro x s t f
    obtain ⟨y, p, hp, h⟩ := HasProjections.proj_exists x {e.app x s}
    obtain ⟨v,hv⟩ : e.app x s ∈ live p := by rw [h]; exact Set.mem_singleton _
    change (SlotSystem.slots J).loc p (e.app x s) = some v at hv
    rw [e.natural] at hv
    obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp hv
    have e' : s = (E.project hp).obj u := by
      rw [E.project_obj]
      exact (E.loc_projects hp s u).mp hu
    subst s
    obtain ⟨w, rfl⟩ := E.cosieve hp f
    have : e.app x ((E.project hp).obj w) ∈ live p :=
      ⟨e.app y w, Eq.trans (e.natural _ _) (by rw [E.loc_project]; rfl)⟩
    rw [h] at this
    exact Eq.symm this)

instance : Subsingleton (E.Hom (discrete (SlotSystem.slots J))) :=
  ⟨fun e d => hom_ext_on_objects e d (slots_unique e.fiber d.fiber)⟩

end PresentationDiagram

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory Category

variable {X Y Z : Type} [Groupoid.{0} X] [Groupoid.{0} Y] [Groupoid.{0} Z]

/-- Strictly invertible functor. -/
def Reversible (F : X ⥤ Y) : Prop :=
  ∃ G : Y ⥤ X, F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _

theorem Reversible.of_fullyFaithful (F : X ⥤ Y) [F.Full] [F.Faithful]
    (h : Bijective F.obj) : Reversible F := by
  let g := (Equiv.ofBijective _ h).symm
  have l (x) : g (F.obj x) = x := Equiv.symm_apply_apply _ _
  have r (y) : F.obj (g y) = y := (Equiv.ofBijective _ h).apply_symm_apply y
  let a {y z : Y} (f : y ⟶ z) := F.preimage (eqToHom (r y) ≫ f ≫ eqToHom (r z).symm)
  have e {y z : Y} (f : y ⟶ z) : F.map (a f) = _ := F.map_preimage _
  let G : Y ⥤ X := {
    obj := g
    map := a
    map_id := fun y => F.map_injective (by rw [e, F.map_id]; simp)
    map_comp := fun f g => F.map_injective (by rw [F.map_comp, e, e, e]; simp)
  }
  refine ⟨G, CategoryTheory.Functor.ext l ?_, CategoryTheory.Functor.ext r ?_⟩
  · intro x y f
    apply F.map_injective
    change F.map (a (F.map f)) = F.map (eqToHom (l x) ≫ f ≫ eqToHom (l y).symm)
    rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map, e]
  · intro y z f; exact e f

def DisjointUnion (X Y : Type) := Sum X Y

namespace DisjointUnion

private def Hom : DisjointUnion X Y → DisjointUnion X Y → Type
  | .inl a,.inl b => a ⟶ b
  | .inr a,.inr b => a ⟶ b
  | _,_ => Empty

instance : Groupoid.{0} (DisjointUnion X Y) where
  Hom := Hom
  id
    | .inl a => 𝟙 a
    | .inr a => 𝟙 a
  comp := fun {a b c} => match a,b,c with
    | .inl _, .inl _, .inl _ => CategoryStruct.comp
    | .inr _, .inr _, .inr _ => CategoryStruct.comp
    | .inl _, .inl _, .inr _ => fun _ => Empty.elim
    | .inr _, .inr _, .inl _ => fun _ => Empty.elim
    | .inl _, .inr _, _ => Empty.elim
    | .inr _, .inl _, _ => Empty.elim
  inv := fun {a b} => match a,b with
    | .inl _, .inl _ => Groupoid.inv
    | .inr _, .inr _ => Groupoid.inv
    | .inl _, .inr _ => Empty.elim
    | .inr _, .inl _ => Empty.elim
  id_comp := by rintro (_|_) (_|_) <;> first | exact fun f => Empty.elim f | exact Category.id_comp
  comp_id := by rintro (_|_) (_|_) <;> first | exact fun f => Empty.elim f | exact Category.comp_id
  assoc := by rintro (_|_) (_|_) (_|_) (_|_) f g h <;>
    first | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h | exact Category.assoc _ _ _
  inv_comp := by rintro (_|_) (_|_) <;> first | exact fun f => Empty.elim f | exact Groupoid.inv_comp
  comp_inv := by rintro (_|_) (_|_) <;> first | exact fun f => Empty.elim f | exact Groupoid.comp_inv

def west : X ⥤ DisjointUnion X Y where
  obj := Sum.inl
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def east : Y ⥤ DisjointUnion X Y where
  obj := Sum.inr
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def combine {g : DisjointUnion X Y → Z} (p : FunctorData (g ∘ Sum.inl))
    (q : FunctorData (g ∘ Sum.inr)) :
    FunctorData g where
  map := fun {x y} => match x, y with
    | .inl _, .inl _ => p.map
    | .inr _, .inr _ => q.map
    | .inl _, .inr _ => Empty.elim
    | .inr _, .inl _ => Empty.elim
  map_id := by rintro (a|b); exact p.map_id a; exact q.map_id b
  map_comp := by
    rintro (a|a) (b|b) (c|c) f h <;> first | exact Empty.elim f | exact Empty.elim h | skip
    · exact p.map_comp (show a ⟶ b from f) (show b ⟶ c from h)
    · exact q.map_comp (show a ⟶ b from f) (show b ⟶ c from h)

def descend (F : X ⥤ Z) (G : Y ⥤ Z) : DisjointUnion X Y ⥤ Z :=
  (combine (g := Sum.elim F.obj G.obj) (.ofFunctor F) (.ofFunctor G)).functor

/-- Disjoint union under the two maps identifies the target. -/
theorem reversible_descend (F : X ⥤ Z) (G : Y ⥤ Z)
    [F.Full] [F.Faithful] [G.Full] [G.Faithful]
    (h : Bijective (Sum.elim F.obj G.obj))
    (disjoint : ∀ x y, (F.obj x ⟶ G.obj y) → False) :
    Reversible (descend F G) := by
  have : (descend F G).Full := by
    constructor
    rintro (a|a) (b|b) f
    · exact F.map_surjective f
    · exact (disjoint a b f).elim
    · exact (disjoint b a (Groupoid.inv f)).elim
    · exact G.map_surjective f
  have : (descend F G).Faithful := by
    constructor
    rintro (a|a) (b|b) f g e
    · exact F.map_injective (X := a) (Y := b) e
    · exact Empty.elim f
    · exact Empty.elim f
    · exact G.map_injective (X := a) (Y := b) e
  exact .of_fullyFaithful _ h

def generators (X Y : PresentedGroupoid) : Generators (DisjointUnion X.V Y.V) where
  E := X.E ⊕ Y.E
  src := Sum.map X.src Y.src
  tgt := Sum.map X.tgt Y.tgt
  edge
    | .inl e => X.edge e
    | .inr e => Y.edge e

theorem free (X Y : PresentedGroupoid) : (generators X Y).Free := by
  intro Z _ g edge
  obtain ⟨p, hp, up⟩ := X.free Z (g ∘ Sum.inl) fun e => edge (.inl e)
  obtain ⟨q, hq, uq⟩ := Y.free Z (g ∘ Sum.inr) fun e => edge (.inr e)
  refine ⟨combine p q, ?_, fun t ht => ?_⟩
  · rintro (e|e); exact hp e; exact hq e
  · have W : FunctorData.ofFunctor (west ⋙ t.functor) = p := up _ fun e => ht (.inl e)
    have E : FunctorData.ofFunctor (east ⋙ t.functor) = q := uq _ fun e => ht (.inr e)
    apply FunctorData.ext
    funext x y f
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg (fun r => r.map (show x ⟶ y from f)) W
    · exact Empty.elim f
    · exact Empty.elim f
    · exact congrArg (fun r => r.map (show x ⟶ y from f)) E

end DisjointUnion

def PresentedGroupoid.disjointUnion (X Y : PresentedGroupoid) : PresentedGroupoid where
  V := DisjointUnion X.V Y.V
  generators := DisjointUnion.generators X Y
  free := DisjointUnion.free X Y

abbrev PresentedGroupoid.west (X Y : PresentedGroupoid) : X.V ⥤ (X.disjointUnion Y).V :=
  DisjointUnion.west

abbrev PresentedGroupoid.east (X Y : PresentedGroupoid) : Y.V ⥤ (X.disjointUnion Y).V :=
  DisjointUnion.east

open DG OAI.RepresentationTheory.Graded

theorem PresentationDiagram.disjointUnion_cut {J : Type*} [Category J] [HasProjections J]
    (E : PresentationDiagram J)
    {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    Reversible (DisjointUnion.descend (E.project c.fst) (E.project c.snd)) := by
  apply DisjointUnion.reversible_descend
  · rw [show Sum.elim _ _ = ⇑(E.sum c) from funext (fun
      | .inl a => E.project_obj c.fst a
      | .inr b => E.project_obj c.snd b)]
    exact (E.sum c).bijective
  · intro a b f
    obtain ⟨u, e⟩ := E.cosieve c.fst f
    rw [E.project_obj, E.project_obj] at e
    cases ((E.sum c).injective (a₁ := Sum.inl u) (a₂ := Sum.inr b) e)

def PresentedGroupoid.empty (X : PresentedGroupoid) : (discretePresentation X.V).V ⥤ X.V :=
  fromDiscretePresentation id

theorem PresentedGroupoid.reversible_empty (X : PresentedGroupoid) [IsEmpty X.V] :
    Reversible X.empty := by
  have : X.empty.Full := by constructor; intro x; exact isEmptyElim (show X.V from x)
  exact .of_fullyFaithful X.empty bijective_id

end

end OAI.CategoryTheory.GroupoidCoefficients
