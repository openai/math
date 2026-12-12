import OAI.CategoryTheory.DG.IndexedSubstitution

/-!
Ordering the occurrences of variables defines planar substitutions. Reversal of contexts induces a
change of indexed categories.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Function SubstitutionSystem
universe v v' u u' w w' t t'

structure ProjectionSubcategory (B : Type t) [Category.{w} B] [HasProjections B] where
  retain : B → Prop := fun _ => True
  allowed : MorphismProperty B
  [mult : allowed.IsMultiplicative]
  project {x y : B} {p : x ⟶ y} : Projects p → allowed p
  cancel {x y z : B} {p : x ⟶ y} {f : y ⟶ z} :
    Projects p → allowed (p ≫ f) → allowed f
  retain_proj {x y : B} {p : x ⟶ y} : Projects p → retain x → retain y :=
    by intros; trivial

attribute [instance] ProjectionSubcategory.mult

namespace ProjectionSubcategory
variable {B : Type t} [Category.{w} B] [HasProjections B] (P : ProjectionSubcategory B)

@[ext]
structure Subcat where
  obj : B
  ok : P.retain obj

variable {P}

@[ext]
structure Mor (x y : P.Subcat) where
  hom : x.obj ⟶ y.obj
  permit : P.allowed hom

instance : Category P.Subcat where
  Hom := Mor
  id _ := ⟨𝟙 _, P.allowed.id_mem _⟩
  comp f g := ⟨f.hom ≫ g.hom, P.allowed.comp_mem _ _ f.permit g.permit⟩
  id_comp _ := Mor.ext (id_comp _)
  comp_id _ := Mor.ext (comp_id _)
  assoc _ _ _ := Mor.ext (assoc ..)

@[simp] theorem comp_hom {x y z : P.Subcat} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

instance : HasProjections P.Subcat where
  Slot x := Slot x.obj
  slotMap f := slotMap f.hom
  slotMap_id := fun {x} s => slotMap_id (x := x.obj) s
  slotMap_comp := fun f g => slotMap_comp f.hom g.hom
  Projects _ _ p := Projects p.hom
  proj_mult := {
    id_mem := fun x => Projects.id_mem x.obj
    comp_mem := fun f g => Projects.comp_mem f.hom g.hom
  }
  proj_inert hp := HasProjections.proj_inert hp
  proj_exists x s := by
    obtain ⟨y, p, h, e⟩ := HasProjections.proj_exists x.obj s
    exact ⟨⟨y, P.retain_proj h x.ok⟩, ⟨p, P.project h⟩, h, e⟩
  proj_unique {x y z p q} hp hq e := by
    obtain ⟨h, k⟩ := HasProjections.proj_unique hp hq e
    cases Subcat.ext h
    exact ⟨rfl, Mor.ext k⟩
  proj_epi {x y p} hp := by
    have := HasProjections.proj_epi hp
    exact ⟨fun _ _ h => Mor.ext ((cancel_epi p.hom).mp (congrArg Mor.hom h))⟩
  factor {x _} f := by
    obtain ⟨y, p, g, hp, hg, e⟩ := HasProjections.factor f.hom
    exact ⟨⟨y, P.retain_proj hp x.ok⟩, ⟨p, P.project hp⟩,
      ⟨g, P.cancel hp (e.symm ▸ f.permit)⟩, hp, hg, Mor.ext e⟩

@[simps] def forget (P : ProjectionSubcategory B) : P.Subcat ⥤ B where
  obj := Subcat.obj
  map := Mor.hom

theorem strictOnSlots (P : ProjectionSubcategory B) : StrictOnSlots P.forget where
  slots _ := rfl
  slotMaps f s := (congrFun Option.map_id (slotMap f.hom s)).symm
  proj h := h

theorem eq_of_comp_forget {I : Type u} [Category.{v} I] {F G : I ⥤ P.Subcat}
    (h : F ⋙ P.forget = G ⋙ P.forget) : F = G := by
  have e (i : I) : F.obj i = G.obj i :=
    Subcat.ext (congrArg (fun k => k.obj i) h)
  refine CategoryTheory.Functor.ext e fun _ _ f => Mor.ext ?_
  have j {x y : P.Subcat} (h : x = y) :
      (eqToHom h).hom = eqToHom (congrArg Subcat.obj h) := by subst y; rfl
  simp only [comp_hom, j]
  exact cast_map h f

variable {D : Type t'} [Category.{w'} D] [HasProjections D] {Q : ProjectionSubcategory D}

structure Maps (P : ProjectionSubcategory B) (Q : ProjectionSubcategory D) (F : B ⥤ D) : Prop where
  obj {x : B} : P.retain x → Q.retain (F.obj x)
  arrow {x y : B} {f : x ⟶ y} : P.allowed f → Q.allowed (F.map f)

variable {F : B ⥤ D}

def Maps.on (h : Maps P Q F) : P.Subcat ⥤ Q.Subcat where
  obj x := ⟨F.obj x.obj, h.obj x.ok⟩
  map f := ⟨F.map f.hom, h.arrow f.permit⟩
  map_id _ := Mor.ext (F.map_id _)
  map_comp _ _ := Mor.ext (F.map_comp ..)

theorem Maps.strictOnSlots (h : Maps P Q F) (t : StrictOnSlots F) : StrictOnSlots h.on where
  slots x := t.slots x.obj
  slotMaps f := t.slotMaps f.hom
  proj h := t.proj h

end ProjectionSubcategory

namespace IndexedCat
variable {I : Type u} [Category.{v} I] {B : I → Type t} [∀ i, Category.{w} (B i)]
  [∀ i, HasProjections (B i)] {s : IndexedCat B}

structure PreservesSubcategories (s : IndexedCat B) (P : ∀ i, ProjectionSubcategory (B i)) :
    Prop where
  maps {i j : I} (f : i ⟶ j) : (P i).Maps (P j) (s.act f)

namespace PreservesSubcategories
variable {P : ∀ i, ProjectionSubcategory (B i)}

def restriction (h : PreservesSubcategories s P) : IndexedCat (fun i => (P i).Subcat) where
  act f := (h.maps f).on
  id_act i := ProjectionSubcategory.eq_of_comp_forget (congrArg ((P i).forget ⋙ ·) (s.id_act _))
  comp_act {i _ _} f g := ProjectionSubcategory.eq_of_comp_forget (congrArg ((P i).forget ⋙ ·) (s.comp_act f g))

instance strictTransport [s.StrictTransport] (h : PreservesSubcategories s P) :
    h.restriction.StrictTransport where
  strictOnSlots_act f := (h.maps f).strictOnSlots (StrictTransport.strictOnSlots_act f)

def inclusion (h : PreservesSubcategories s P) : h.restriction.Change s (𝟭 I) where
  fiberMap i := (P i).forget
  match_act _ := rfl

theorem strictOnSlots (h : PreservesSubcategories s P) [s.StrictTransport] :
    StrictOnSlots h.inclusion.totalMap :=
  h.inclusion.strictOnSlots fun i => (P i).strictOnSlots

variable {J : Type u'} [Category.{v'} J] {D : J → Type t'} [∀ j, Category.{w'} (D j)]
  [∀ j, HasProjections (D j)] {t : IndexedCat D} {Q : ∀ j, ProjectionSubcategory (D j)}

def change (h : PreservesSubcategories s P) (k : PreservesSubcategories t Q)
    {F : I ⥤ J} (c : s.Change t F) (m : ∀ i, (P i).Maps (Q _) (c.fiberMap i))
    : h.restriction.Change k.restriction F where
  fiberMap i := (m i).on
  match_act {i _} f := ProjectionSubcategory.eq_of_comp_forget (congrArg ((P i).forget ⋙ ·) (c.match_act f))

end PreservesSubcategories
end IndexedCat

/-- `SubstitutionSystem` with intrinsic variable order. -/
class InputOrder (C : Type t) [SubstitutionSystem.{w} C] where
  order {x : TermContext C} {c : C} (a : Term x c) : List x.Pos
  mem_order {x : TermContext C} {c : C} (a : Term x c) (i : x.Pos) :
    i ∈ order a ↔ i ∈ used a
  nodup {x : TermContext C} {c : C} (a : Term x c) : (order a).Nodup
  order_sub {x y : TermContext C} {c : C} (a : Term x c)
    (f : ∀ i, Term y (x.color i)) (h) :
    order (sub a f h) = (order a).flatMap (fun i => order (f i))

namespace InputOrder
variable {C : Type t} [SubstitutionSystem.{w} C] [InputOrder C] {x y z : TermContext C}

@[simp] lemma order_var (i : x.Pos) : order (var x i) = [i] := by
  have hm := mem_order (var x i)
  rw [used_var] at hm
  have h := nodup (var x i)
  generalize order (var x i) = l at *
  cases l with
  | nil => simpa using ((hm i).mpr rfl)
  | cons j l =>
    have e : j = i := (hm _).mp List.mem_cons_self
    subst j
    cases l with
    | nil => rfl
    | cons j l =>
      have e : j = i := (hm _).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      subst j
      exact ((List.nodup_cons.mp h).1 List.mem_cons_self).elim

/-- No variable crossings. -/
structure Ordered (f : x ⟶ y) : Prop where
  localOrder (i) : (order (f.term i)).Pairwise (· < ·)
  across {i j} (h : i < j) : ∀ a ∈ used (f.term i), ∀ b ∈ used (f.term j), a < b

lemma Ordered.comp {f : x ⟶ y} {g : y ⟶ z} (hf : Ordered f) (hg : Ordered g) :
    Ordered (f ≫ g) where
  localOrder i := by
    rw [TermContext.term_comp, order_sub]
    refine List.pairwise_flatMap.mpr ⟨fun j _ => hf.localOrder j, ?_⟩
    apply (hg.localOrder i).imp
    intro j k h a ha b hb
    exact hf.across h a ((mem_order ..).mp ha) b ((mem_order ..).mp hb)
  across h := by
    rw [TermContext.term_comp, TermContext.term_comp, used_sub, used_sub]
    rintro a ⟨_, hi, ha⟩ b ⟨_, hj, hb⟩
    exact hf.across (hg.across h _ hi _ hj) _ ha _ hb

lemma proj {p : x ⟶ y} (h : Projects p) : Ordered p := by
  rcases h with ⟨r, hr⟩
  exact {
    localOrder i := by simp
    across := by
      intro i j e
      simp only [TermContext.pick_term, used_var, Set.mem_singleton_iff]
      rintro _ rfl _ rfl
      exact hr e
  }

lemma cancel {p : x ⟶ y} {f : y ⟶ z} (hp : Projects p)
    (h : Ordered (p ≫ f)) : Ordered f := by
  rcases hp with ⟨r, hr⟩
  constructor
  · intro i
    have ho := h.localOrder i
    simp only [TermContext.term_comp, order_sub, TermContext.pick_term, order_var] at ho
    rw [show ∀ l, List.flatMap (fun i => [r i]) l = l.map r from
      fun l => by induction l <;> simp [*]] at ho
    rw [List.pairwise_map] at ho
    exact ho.imp (fun h => hr.lt_iff_lt.mp h)
  · intro i j e a ha b hb
    have hab := h.across e
    rw [TermContext.term_comp, TermContext.term_comp, used_sub, used_sub] at hab
    exact hr.lt_iff_lt.mp <| hab (r a) ⟨a,ha,by simp⟩ (r b) ⟨b,hb,by simp⟩

variable (C)

def orderedSubcategory : ProjectionSubcategory (TermContext C) where
  allowed _ _ f := Ordered f
  mult := {
    id_mem := fun x => proj (Projects.id_mem x)
    comp_mem := fun _ _ => Ordered.comp
  }
  project := proj
  cancel := cancel

end InputOrder

abbrev OrderedContext (C : Type t) [SubstitutionSystem.{w} C] [InputOrder C] :=
  (InputOrder.orderedSubcategory C).Subcat

section
open InputOrder
variable {C : Type t} [SubstitutionSystem.{w} C] [InputOrder C]
  {D : Type t'} [SubstitutionSystem.{w'} D] [InputOrder D]

def SubstitutionMap.PreservesOrder {p : C → D} (r : SubstitutionMap p) :=
  ∀ {x : TermContext C} {c : C} (a : Term x c), order (r.term a) = order a

theorem SubstitutionMap.PreservesOrder.maps {p : C → D} {r : SubstitutionMap p}
    (h : r.PreservesOrder) :
    (orderedSubcategory C).Maps (orderedSubcategory D) r.raw where
  obj _ := trivial
  arrow {x y f} hf := {
    localOrder i := by
      change (order (r.term (f.term i))).Pairwise _
      rw [h]
      exact Ordered.localOrder hf i
    across {i j} e := by
      change ∀ a ∈ used (r.term (f.term i)), ∀ b ∈ used (r.term (f.term j)), a < b
      rw [r.support, r.support]
      exact Ordered.across hf e
  }

end

variable {I : Type u} [Category.{v} I] (C : I → Type t)
  [∀ i, SubstitutionSystem.{w} (C i)] [IndexedSubstitution C] [∀ i, InputOrder (C i)]

/-- `SubstitutionSystem`-family action respects variable order. -/
class OrderPreservingFamily : Prop where
  preservesOrder {i j : I} (f : i ⟶ j) : (IndexedSubstitution.rename (C := C) f).PreservesOrder

variable [OrderPreservingFamily C]

theorem preservesOrderedContexts :
    (IndexedSubstitution.indexedCat C).PreservesSubcategories
      (fun i => InputOrder.orderedSubcategory (C i)) where
  maps f := SubstitutionMap.PreservesOrder.maps (OrderPreservingFamily.preservesOrder (C := C) f)

abbrev OrderedTotalContext := Grothendieck (preservesOrderedContexts C).restriction

def OrderedTotalContext.symmetric : OrderedTotalContext C ⥤ TotalContext C :=
  (preservesOrderedContexts C).inclusion.totalMap

lemma OrderedTotalContext.strictOnSlots : StrictOnSlots (OrderedTotalContext.symmetric C) :=
  (preservesOrderedContexts C).strictOnSlots

variable {J : Type u'} [Category.{v'} J] {D : J → Type t'}
  [∀ j, SubstitutionSystem.{w'} (D j)] [IndexedSubstitution D] [∀ j, InputOrder (D j)]
    [OrderPreservingFamily D] {F : I ⥤ J}
variable {C} (p : IndexedSubstitution.Map C D F)

namespace IndexedSubstitution.Map

def orderedChange (h : ∀ i, (p.map i).PreservesOrder) :=
  (preservesOrderedContexts C).change (preservesOrderedContexts D) p.change
    fun i => SubstitutionMap.PreservesOrder.maps (h i)

def orderedTotalMap (h : ∀ i, (p.map i).PreservesOrder) :
    OrderedTotalContext C ⥤ OrderedTotalContext D :=
  (p.orderedChange h).totalMap

theorem orderedStrictOnSlots (h : ∀ i, (p.map i).PreservesOrder) :
    StrictOnSlots (p.orderedTotalMap h) :=
  (p.orderedChange h).strictOnSlots fun i => (SubstitutionMap.PreservesOrder.maps
      (h i)).strictOnSlots (p.map i).strictOnSlots

end IndexedSubstitution.Map

end

end OAI.CategoryTheory.DG

/-! ## Reverse a planar rename -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function SubstitutionSystem
universe v v' u u' w w' t t'

section Select
variable {C : Type t} [SubstitutionSystem.{w} C] {D : Type t'} [SubstitutionSystem.{w'} D]
  {x y z : TermContext C}

namespace TermContext

lemma select_congr {m n : y.Pos → x.Pos} (h : ∀ i, m i = n i)
    {mh nh mc nc} :
    x.select y m mh mc = x.select y n nh nc := by
  cases funext h
  rfl

lemma select_id (x : TermContext C) :
    x.select x id injective_id (fun _ => rfl) = 𝟙 x := rfl

private lemma asVar_select {c : C} (i : y.Pos) (h : y.color i = c)
    (m : y.Pos → x.Pos) (mh mc) :
    sub (y.asVar i c h) (x.select y m mh mc).term (x.select y m mh mc).apart =
      x.asVar (m i) c ((mc i).trans h) := by
  subst c; exact var_sub ..

lemma select_comp_select (m : y.Pos → x.Pos) (n : z.Pos → y.Pos)
    (mh nh mc nc) :
    x.select y m mh mc ≫ y.select z n nh nc =
      x.select z (m ∘ n) (mh.comp nh) (fun i => (mc _).trans (nc i)) :=
  hom_ext fun i => asVar_select (n i) (nc i) m mh mc

end TermContext

variable {p : C → D} (r : SubstitutionMap p)

lemma SubstitutionMap.term_asVar {c : C} (i : x.Pos) (h : x.color i = c) :
    r.term (x.asVar i c h) =
      (x.post p).asVar i (p c) (congrArg p h) := by
  subst c; exact r.variable_eq ..

lemma SubstitutionMap.map_select (m : y.Pos → x.Pos) (mh mc) :
    r.raw.map (x.select y m mh mc) =
      (x.post p).select (y.post p) m mh (fun i => congrArg p (mc i)) :=
  TermContext.hom_ext fun i => r.term_asVar (m i) (mc i)

lemma InputOrder.order_asVar [InputOrder C] {c : C} (i : x.Pos) (h : x.color i = c) :
    order (x.asVar i c h) = [i] := by
  subst c; exact order_var ..

end Select

section Ctx
variable {C : Type t} [SubstitutionSystem.{w} C]
  {D : Type t'} [SubstitutionSystem.{w'} D]
  {x y : TermContext C}

namespace TermContext

abbrev reverse (x : TermContext C) := x.pre Fin.rev

def revIso (x : TermContext C) : x ≅ x.reverse where
  hom := x.select x.reverse Fin.rev Fin.rev_injective (fun _ => rfl)
  inv := x.reverse.select x Fin.rev Fin.rev_injective
    (fun i => congrArg x.color (Fin.rev_rev i))
  hom_inv_id := by
    rw [select_comp_select, ← select_id x]
    exact select_congr Fin.rev_rev
  inv_hom_id := by
    rw [select_comp_select, ← select_id x.reverse]
    exact select_congr Fin.rev_rev

def mirror : TermContext C ⥤ TermContext C where
  obj := reverse
  map {x y} f := x.revIso.inv ≫ f ≫ y.revIso.hom
  map_id _ := by simp
  map_comp _ _ := by simp

lemma mirror_term (f : x ⟶ y) (i : y.reverse.Pos) :
    (mirror.map f).term i =
      sub (f.term i.rev) x.revIso.inv.term x.revIso.inv.apart := by
  show (_ ≫ f ≫ y.pick Fin.rev Fin.rev_injective).term i = _
  rw [term_comp, term_comp, pick_term, var_sub]

lemma mirror_used (f : x ⟶ y) (i : y.reverse.Pos) (a : x.reverse.Pos) :
    a ∈ used ((mirror.map f).term i) ↔ a.rev ∈ used (f.term i.rev) := by
  rw [mirror_term, used_sub]
  have e (b : x.Pos) : used (x.revIso.inv.term b) = {b.rev} :=
    used_asVar ..
  simp_rw [e]
  constructor
  · rintro ⟨b, h, hb⟩
    rw [show a = b.rev from hb, Fin.rev_rev]
    exact h
  · exact fun h => ⟨_, h, (a.rev_rev).symm⟩

lemma mirror_slotMap (f : x ⟶ y) (a : x.Pos) :
    slotMap (mirror.map f) a.rev = (slotMap f a).map Fin.rev := by
  ext i
  rw [slotMap_some_iff, mirror_used, Fin.rev_rev, ← slotMap_some_iff]
  cases slotMap f a with
  | none => simp
  | some j =>
    exact ⟨fun h => by cases h; simp,
      fun h => by cases h; simp⟩

lemma mirror_order [InputOrder C] (f : x ⟶ y) (i : y.reverse.Pos) :
    InputOrder.order ((mirror.map f).term i) =
      (InputOrder.order (f.term i.rev)).map Fin.rev := by
  rw [mirror_term, InputOrder.order_sub]
  induction InputOrder.order (f.term i.rev) with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, show InputOrder.order (x.revIso.inv.term a) = [a.rev] from
      InputOrder.order_asVar ..]
    rfl

lemma mirror_projects {f : x ⟶ y} (h : Projects f) :
    Projects (mirror.map f) := by
  rcases h with ⟨m, mh⟩
  let y := x.pre m
  have e : StrictMono (Fin.rev ∘ (m ∘ Fin.rev)) :=
    fun _ _ h => Fin.rev_lt_rev.mpr (mh (Fin.rev_lt_rev.mpr h))
  show Projects (x.reverse.select x Fin.rev Fin.rev_injective
      (fun i => congrArg x.color i.rev_rev) ≫
    x.select y m mh.injective (fun _ => rfl) ≫
    y.select y.reverse Fin.rev Fin.rev_injective (fun _ => rfl))
  rw [select_comp_select, select_comp_select]
  exact projects_select _ e _

end TermContext

variable {p : C → D} (r : SubstitutionMap p)

lemma SubstitutionMap.map_revHom (x : TermContext C) :
    r.raw.map x.revIso.hom = (x.post p).revIso.hom :=
  r.map_select (x := x) (y := x.reverse) _ Fin.rev_injective (fun _ => rfl)

lemma SubstitutionMap.map_revInv (x : TermContext C) :
    r.raw.map x.revIso.inv = (x.post p).revIso.inv :=
  r.map_select (x := x.reverse) (y := x) _ Fin.rev_injective (fun i => congrArg x.color i.rev_rev)

lemma SubstitutionMap.mirror_comm :
    TermContext.mirror ⋙ r.raw = r.raw ⋙ TermContext.mirror := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Functor.comp_map,
      Functor.comp_map]
  unfold TermContext.mirror
  dsimp only
  rw [map_comp, map_comp, map_revHom, map_revInv]

  rfl

open InputOrder

variable [InputOrder C] [InputOrder D]

def SubstitutionMap.Reverses : Prop :=
  ∀ {x : TermContext C} {c : C} (a : Term x c), order (r.term a) = (order a).reverse

lemma SubstitutionMap.Reverses.maps (h : r.Reverses) :
    (orderedSubcategory C).Maps (orderedSubcategory D) (r.raw ⋙ TermContext.mirror) where
  obj _ := trivial
  arrow {x y f} hf := by
    change Ordered f at hf
    change Ordered (TermContext.mirror.map (r.raw.map f))
    constructor
    · intro i
      rw [TermContext.mirror_order, List.pairwise_map]
      change (order (r.term (f.term i.rev))).Pairwise _
      rw [h, List.pairwise_reverse]
      exact (hf.localOrder i.rev).imp fun h => Fin.rev_lt_rev.mpr h
    · intro i j ij a ma b mb
      rw [TermContext.mirror_used] at ma mb
      change _ ∈ used (r.term _) at ma mb
      rw [r.support] at ma mb
      exact Fin.rev_lt_rev.mp (hf.across (Fin.rev_lt_rev.mpr ij) _ mb _ ma)

end Ctx

variable {I : Type u} [Category.{v} I] {J : Type u'} [Category.{v'} J]

lemma PreservesSlots.ofSlotMapAndProjects [HasProjections I] [HasProjections J] (F : I ⥤ J)
    (e : ∀ i, Slot i ≃ Slot (F.obj i))
    (w : ∀ {i j} (f : i ⟶ j) (s : Slot i),
      slotMap (F.map f) (e i s) = (slotMap f s).map (e j))
    (p : ∀ {i j} {f : i ⟶ j}, Projects f → Projects (F.map f)) :
    PreservesSlots F := by
  have l {i j} (f : i ⟶ j) (s) :
      e i s ∈ live (F.map f) ↔ s ∈ live f := by
    simp only [live, Set.mem_ofPred, w]
    cases slotMap f s <;> simp
  exact {
    slots := ⟨e, w⟩
    projects := p
    active := by
      intro i j f h s
      obtain ⟨s, rfl⟩ := (e i).surjective s
      exact (l f s).mpr (h s)
    blank := fun i h => ⟨fun s => h.false ((e i).symm s)⟩
    cuts := fun {i _ _ f g} h => ⟨p h.fst, p h.snd, by
      ext s
      obtain ⟨s, rfl⟩ := (e i).surjective s
      rw [l, Set.mem_compl_iff, l, h.compl]; rfl⟩
  }

lemma TermContext.mirror_preservesSlots {C : Type t} [SubstitutionSystem.{w} C] :
    PreservesSlots (mirror (C := C)) :=
  PreservesSlots.ofSlotMapAndProjects _ (fun _ => Fin.revPerm) mirror_slotMap mirror_projects

namespace IndexedSubstitution.Map

variable {C : I → Type t} [∀ i, SubstitutionSystem.{w} (C i)] [IndexedSubstitution C]
  {D : J → Type t'} [∀ j, SubstitutionSystem.{w'} (D j)] [IndexedSubstitution D]
  {F : I ⥤ J} (p : IndexedSubstitution.Map C D F)

def mirrorChange :
    (IndexedSubstitution.indexedCat C).Change (IndexedSubstitution.indexedCat D) F where
  fiberMap i := (p.map i).raw ⋙ TermContext.mirror
  match_act {i j} f := by
    change (_ ⋙ TermContext.mirror) ⋙ (IndexedSubstitution.rename (F.map f)).raw = _
    rw [Functor.assoc, SubstitutionMap.mirror_comm, ← Functor.assoc, p.nat]
    rfl

variable [∀ i, InputOrder (C i)] [OrderPreservingFamily C]
  [∀ j, InputOrder (D j)] [OrderPreservingFamily D]
  (h : ∀ i, (p.map i).Reverses)

def reverseChange :=
  (preservesOrderedContexts C).change (preservesOrderedContexts D) p.mirrorChange
    (fun i => SubstitutionMap.Reverses.maps _ (h i))

def reverseTotalMap : OrderedTotalContext C ⥤ OrderedTotalContext D :=
  (p.reverseChange h).totalMap

lemma slotMap_reverseTotalMap {x y : OrderedTotalContext C} (f : x ⟶ y) (a : x.fiber.obj.Pos) :
    slotMap ((p.reverseTotalMap h).map f) a.rev =
      (slotMap f a).map Fin.rev := by
  show slotMap (((p.reverseChange h).totalMap.map f).fiber) a.rev = _
  rw [IndexedCat.Change.totalMap_fiber, slotMap_comp, slotMap_eqToHom]
  change slotMap (TermContext.mirror.map ((p.map y.base).raw.map f.fiber.hom)) a.rev = _
  rw [TermContext.mirror_slotMap, SubstitutionMap.slotMap_raw]
  rfl

lemma reversePreservesSlots : PreservesSlots (p.reverseTotalMap h) := by
  refine PreservesSlots.ofSlotMapAndProjects _ (fun _ => Fin.revPerm) (slotMap_reverseTotalMap p h)
    ?_
  rintro _ _ _ ⟨f, h⟩
  unfold reverseTotalMap
  rw [IndexedCat.Change.map_fiber]
  exact Grothendieck.Proj.mk _ (TermContext.mirror_projects ((p.map _).projects_raw f.hom h))

end IndexedSubstitution.Map

namespace IndexedCat.Change
universe v'' u'' w'' t''
variable {K : Type u''} [Category.{v''} K]
  {A : I → Type t} [∀ i, Category.{w} (A i)]
  {B : J → Type t'} [∀ j, Category.{w'} (B j)]
  {C : K → Type t''} [∀ k, Category.{w''} (C k)]
  {s : IndexedCat A} {t : IndexedCat B} {r : IndexedCat C}
  {F : I ⥤ J} {G : J ⥤ K}

lemma fiberMap_ext {a b : s.Change t F} (e : ∀ i, a.fiberMap i = b.fiberMap i) :
    a = b := by
  cases a; cases b; cases funext e; rfl

variable (a : s.Change t F) (b : t.Change r G)

def join : s.Change r (F ⋙ G) where
  fiberMap i := a.fiberMap i ⋙ b.fiberMap (F.obj i)
  match_act f := by
    rw [Functor.assoc, Functor.comp_map, b.match_act, ← Functor.assoc, a.match_act]
    rfl

lemma totalMap_join : (a.join b).totalMap = a.totalMap ⋙ b.totalMap := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Grothendieck.ext rfl ?_
  simp [eqToHom_map]
  rfl

end IndexedCat.Change

namespace IndexedSubstitution.Map
variable {C : I → Type t} [∀ i, SubstitutionSystem.{w} (C i)] [IndexedSubstitution C]
  {D : J → Type t'} [∀ j, SubstitutionSystem.{w'} (D j)] [IndexedSubstitution D]
  [∀ i, InputOrder (C i)] [OrderPreservingFamily C] [∀ j, InputOrder (D j)]
    [OrderPreservingFamily D]
  {F : I ⥤ J} (p : IndexedSubstitution.Map C D F)

lemma orderedTotalMap_symmetric (h : ∀ i, (p.map i).PreservesOrder) :
    p.orderedTotalMap h ⋙ OrderedTotalContext.symmetric D =
    OrderedTotalContext.symmetric C ⋙ p.totalMap := by
  unfold orderedTotalMap OrderedTotalContext.symmetric totalMap
  rw [← IndexedCat.Change.totalMap_join, ← IndexedCat.Change.totalMap_join]
  exact congrArg IndexedCat.Change.totalMap (IndexedCat.Change.fiberMap_ext fun _ => rfl)

end IndexedSubstitution.Map

end

end OAI.CategoryTheory.DG
