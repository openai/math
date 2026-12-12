import OAI.CategoryTheory.DG.GrothendieckConstruction
import OAI.CategoryTheory.DG.SubstitutionSystem
import OAI.Topology.Prism

/-!
A family of substitution systems over a category gives a category of contexts with transport along
base arrows.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

universe v v' u u' w w' t t'
variable {I : Type u} [Category.{v} I] {J : Type u'} [Category.{v'} J]

theorem SubstitutionMap.strictOnSlots {C : Type t} {D : Type t'} [SubstitutionSystem.{w} C]
    [SubstitutionSystem.{w'} D]
    {p : C → D} (r : SubstitutionMap p) : StrictOnSlots r.raw where
  slots _ := rfl
  slotMaps f k := (r.slotMap_raw f k).trans (congrFun Option.map_id _).symm
  proj h := r.projects_raw _ h

class IndexedSubstitution (C : I → Type t) [∀ i, SubstitutionSystem.{w} (C i)] where
  carry {i j : I} (f : i ⟶ j) : C i → C j
  rename {i j : I} (f : i ⟶ j) : SubstitutionMap (carry f)
  id_act (i : I) : (rename (𝟙 i)).raw = 𝟭 _
  comp_act {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    (rename (f ≫ g)).raw = (rename f).raw ⋙ (rename g).raw

variable (C : I → Type t) [∀ i, SubstitutionSystem.{w} (C i)] [IndexedSubstitution C]

def IndexedSubstitution.indexedCat : IndexedCat (fun i => TermContext (C i)) where
  act f := (IndexedSubstitution.rename f).raw
  id_act := IndexedSubstitution.id_act
  comp_act := IndexedSubstitution.comp_act

instance : (IndexedSubstitution.indexedCat C).StrictTransport where
  strictOnSlots_act f := (IndexedSubstitution.rename f).strictOnSlots

abbrev TotalContext := Grothendieck (IndexedSubstitution.indexedCat C)

theorem TotalContext.active_iff {x y : TotalContext C} (f : x ⟶ y) :
    Active f ↔ Active f.fiber := Iff.rfl

variable (D : J → Type t') [∀ j, SubstitutionSystem.{w'} (D j)] [IndexedSubstitution D]

structure IndexedSubstitution.Map (F : I ⥤ J) where
  send (i : I) : C i → D (F.obj i)
  map (i : I) : SubstitutionMap (send i)
  nat {i j : I} (f : i ⟶ j) :
    (map i).raw ⋙ (IndexedSubstitution.rename (F.map f)).raw =
    (IndexedSubstitution.rename f).raw ⋙ (map j).raw

variable {C D} {F : I ⥤ J} (p : IndexedSubstitution.Map C D F)

namespace IndexedSubstitution.Map

def change : (IndexedSubstitution.indexedCat C).Change (IndexedSubstitution.indexedCat D) F where
  fiberMap i := (p.map i).raw
  match_act := p.nat

def totalMap : TotalContext C ⥤ TotalContext D := p.change.totalMap

theorem strictOnSlots : StrictOnSlots p.totalMap :=
  p.change.strictOnSlots fun i => (p.map i).strictOnSlots

end IndexedSubstitution.Map

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category SubstitutionSystem
universe u v t w u' v' t' w' u'' v'' t'' w''

namespace SubstitutionMap

variable {C : Type t} [SubstitutionSystem.{w} C] {D : Type t'} [SubstitutionSystem.{w'} D]
  {E : Type t''} [SubstitutionSystem.{w''} E]

def id (C : Type t) [SubstitutionSystem.{w} C] : SubstitutionMap (_root_.id : C → C) where
  term := _root_.id
  support _ := rfl
  variable_eq _ _ := rfl
  substitution _ _ _ _ := rfl

def comp {p : C → D} {q : D → E} (r : SubstitutionMap p) (s : SubstitutionMap q) :
    SubstitutionMap (q ∘ p) where
  term t := s.term (r.term t)
  support t := (s.support _).trans (r.support _)
  variable_eq x i := (congrArg _ (r.variable_eq x i)).trans (s.variable_eq (x.post p) i)
  substitution t f hf k :=
    (congrArg _ (r.substitution t f hf (by simpa only [r.support] using hf))).trans
      (s.substitution _ _ _ k)

lemma raw_id : (id C).raw = 𝟭 _ := rfl

lemma raw_comp {p : C → D} {q : D → E} (r : SubstitutionMap p) (s : SubstitutionMap q) :
    (r.comp s).raw = r.raw ⋙ s.raw := rfl

lemma raw_eq_of_term {p q : C → D} {r : SubstitutionMap p} {s : SubstitutionMap q}
    (colors : ∀ c, p c = q c)
    (terms : ∀ (x : TermContext C) (c : C) (t : Term x c), HEq (r.term t) (s.term t)) :
    r.raw = s.raw := by
  cases funext colors
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]
  exact TermContext.hom_ext fun i => eq_of_heq (terms _ _ (f.term i))

lemma square_raw {p : C → C} (r : SubstitutionMap p) (colors : ∀ c, p (p c) = c)
    (terms : ∀ (x : TermContext C) (c : C) (t : Term x c), HEq (r.term (r.term t)) t) :
    r.raw ⋙ r.raw = 𝟭 _ :=
  raw_eq_of_term (r := r.comp r) (s := id C) colors terms

end SubstitutionMap

variable {I : Type u} [Category.{v} I] {J : Type u'} [Category.{v'} J]
  {K : Type u''} [Category.{v''} K]
variable {C : I → Type t} {D : J → Type t'} {E : K → Type t''}
variable {F : I ⥤ J} {G : J ⥤ K}

namespace IndexedCat.Change

variable [∀ i, Category.{w} (C i)] [∀ j, Category.{w'} (D j)]
  [∀ k, Category.{w''} (E k)] {R : IndexedCat C} {S : IndexedCat D} {T : IndexedCat E}

def id (R : IndexedCat C) : R.Change R (𝟭 _) where
  fiberMap _ := 𝟭 _
  match_act _ := rfl

def comp (s : R.Change S F) (t : S.Change T G) :
    R.Change T (F ⋙ G) where
  fiberMap i := s.fiberMap i ⋙ t.fiberMap _
  match_act f := by
    rw [CategoryTheory.Functor.assoc,
      CategoryTheory.Functor.comp_map, t.match_act, ← CategoryTheory.Functor.assoc, s.match_act]
    rfl

lemma totalMap_id : (id R).totalMap = 𝟭 _ := rfl

lemma totalMap_comp (s : R.Change S F) (t : S.Change T G) :
    (s.comp t).totalMap = s.totalMap ⋙ t.totalMap := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id,
    CategoryTheory.Functor.comp_map]
  refine Grothendieck.ext rfl ?_
  rw [eqToHom_refl, id_comp]
  simp only [Grothendieck.castSrc_eq, CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_trans_assoc]
  rfl

lemma totalMap_eq_of_fiberMap {s t : R.Change S F} (h : ∀ i, s.fiberMap i = t.fiberMap i) :
    s.totalMap = t.totalMap :=
  congrArg totalMap (by cases s; cases t; cases funext h; rfl)

lemma square_totalMap (s : R.Change R (𝟭 _)) (h : ∀ i, s.fiberMap i ⋙ s.fiberMap i = 𝟭 _) :
    s.totalMap ⋙ s.totalMap = 𝟭 _ := by
  rw [← totalMap_comp, ← totalMap_id]
  exact totalMap_eq_of_fiberMap h

end IndexedCat.Change

namespace IndexedSubstitution.Map

variable [∀ i, SubstitutionSystem.{w} (C i)] [IndexedSubstitution C]
  [∀ j, SubstitutionSystem.{w'} (D j)] [IndexedSubstitution D] [∀ k, SubstitutionSystem.{w''} (E k)]
    [IndexedSubstitution E]

def comp (s : IndexedSubstitution.Map C D F) (t : IndexedSubstitution.Map D E G) :
    IndexedSubstitution.Map C E (F ⋙ G) where
  send i := t.send _ ∘ s.send i
  map i := (s.map i).comp (t.map _)
  nat f := (s.change.comp t.change).match_act f

lemma totalMap_comp (s : IndexedSubstitution.Map C D F) (t : IndexedSubstitution.Map D E G) :
    (s.comp t).totalMap = s.totalMap ⋙ t.totalMap :=
  s.change.totalMap_comp t.change

lemma totalMap_eq_of_term {s t : IndexedSubstitution.Map C D F}
    (colors : ∀ i c, s.send i c = t.send i c)
    (terms : ∀ i (x : TermContext (C i)) (c : C i) (v : Term x c),
      HEq ((s.map i).term v) ((t.map i).term v)) : s.totalMap = t.totalMap :=
  IndexedCat.Change.totalMap_eq_of_fiberMap fun i => SubstitutionMap.raw_eq_of_term (colors i)
    (terms i)

lemma square_totalMap (s : IndexedSubstitution.Map C C (𝟭 _))
    (colors : ∀ i c, s.send i (s.send i c) = c)
    (terms : ∀ i (x : TermContext (C i)) (c : C i) (v : Term x c),
      HEq ((s.map i).term ((s.map i).term v)) v) :
    s.totalMap ⋙ s.totalMap = 𝟭 _ :=
  s.change.square_totalMap fun i => (s.map i).square_raw (colors i) (terms i)

end IndexedSubstitution.Map

end

end OAI.CategoryTheory.DG

/-! Recognizing equivalences of envelopes at the term level. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category SubstitutionSystem
universe t t' w w' v v' u u'

namespace TermContext.Componentwise
variable {C : Type t} [SubstitutionSystem.{w} C] {n : ℕ} (x y : Fin n → C)

abbrev projection (i : Fin n) : (⟨n, x⟩ : TermContext C) ⟶ ctx⟦x i⟧ :=
  TermContext.select _ _ (fun _ => i) (fun _ _ _ => @Subsingleton.elim (Fin 1) _ _ _)
    (by intro j; rw [show j = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ _ _]; rfl)

lemma term_projection {z : TermContext C} (f : z ⟶ ⟨n, x⟩) (i : Fin n) :
    (f ≫ projection x i).term (0 : Fin 1) = f.term i :=
  var_sub i f.term f.apart

lemma ext {z : TermContext C} {f g : z ⟶ ⟨n, x⟩} (e : ∀ i, f ≫ projection x i = g ≫
      projection x i) :
    f = g :=
  TermContext.hom_ext (fun i => by rw [← term_projection x f i, ← term_projection x g i, e])

lemma used_projection {z : TermContext C} (i : Fin n) (f : ctx⟦x i⟧ ⟶ z)
    (j : z.Pos) : used ((projection x i ≫ f).term j) ⊆ {i} := by
  rw [term_comp, used_sub]
  rintro k ⟨l, _, h⟩
  rw [show l = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ _ _] at h
  exact used_var (⟨n, x⟩ : TermContext C) i ▸ h

def assemble (e : ∀ i, ctx⟦x i⟧ ⟶ ctx⟦y i⟧) :
    (⟨n, x⟩ : TermContext C) ⟶ ⟨n, y⟩ where
  term i := (projection x i ≫ e i).term (0 : Fin 1)
  apart := by
    intro i i' k h h'
    have a : k = i := used_projection x i (e i) (0 : Fin 1) h
    have b : k = i' := used_projection x i' (e i') (0 : Fin 1) h'
    exact a.symm.trans b

lemma assemble_projection (e : ∀ i, ctx⟦x i⟧ ⟶ ctx⟦y i⟧) (i) :
    assemble x y e ≫ projection y i = projection x i ≫ e i := by
  refine TermContext.hom_ext fun j => ?_
  rw [show j = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ _ _]
  exact term_projection y _ i

def iso (e : ∀ i, ctx⟦x i⟧ ≅ ctx⟦y i⟧) :
    (⟨n, x⟩ : TermContext C) ≅ ⟨n, y⟩ where
  hom := assemble x y fun i => (e i).hom
  inv := assemble y x fun i => (e i).inv
  hom_inv_id := ext x fun i => by
    rw [assoc, assemble_projection, ← assoc, assemble_projection, assoc, (e i).hom_inv_id, comp_id,
        id_comp]
  inv_hom_id := ext y fun i => by
    rw [assoc, assemble_projection, ← assoc, assemble_projection, assoc, (e i).inv_hom_id, comp_id,
        id_comp]

end TermContext.Componentwise

namespace SubstitutionMap
variable {C : Type t} [SubstitutionSystem.{w} C] {D : Type t'} [SubstitutionSystem.{w'} D]
  {p : C → D} (r : SubstitutionMap p)

theorem essSurj_of_colors
    (h : ∀ d : D, ∃ c : C, Nonempty (ctx⟦p c⟧ ≅ ctx⟦d⟧)) :
    r.raw.EssSurj := by
  constructor
  rintro ⟨n, y⟩
  choose x e using fun i => h (y i)
  exact ⟨⟨n, x⟩, ⟨TermContext.Componentwise.iso (fun i => p (x i)) y fun i => (e i).some⟩⟩

theorem faithful_of_terms
    (h : ∀ x : TermContext C, ∀ c, Function.Injective fun t : Term x c => r.term t) :
    r.raw.Faithful := by
  constructor
  intro x y f g e
  exact TermContext.hom_ext fun i => h x _ (congrArg (fun k => k.term i) e)

theorem full_of_terms
    (h : ∀ x : TermContext C, ∀ c, Function.Surjective fun t : Term x c => r.term t) :
    r.raw.Full := by
  constructor
  intro x y f
  choose t ht using fun i : y.Pos => h x (y.color i) (f.term i)
  refine ⟨⟨t, ?_⟩, TermContext.hom_ext ht⟩
  have e : ∀ i, used (t i) = used (f.term i) := fun i =>
    (r.support _).symm.trans (congrArg used (ht i))
  simp only [e]
  exact f.apart

theorem isEquivalence_of_terms
    (terms : ∀ x : TermContext C, ∀ c, Function.Bijective fun t : Term x c => r.term t)
    (colors : ∀ d : D, ∃ c : C, Nonempty (ctx⟦p c⟧ ≅ ctx⟦d⟧)) :
    r.raw.IsEquivalence :=
  ⟨r.faithful_of_terms fun _ _ => (terms _ _).1,
   r.full_of_terms fun _ _ => (terms _ _).2,
   r.essSurj_of_colors colors⟩

end SubstitutionMap

variable {I : Type u} [Category.{v} I]
namespace IndexedCat.Change
variable {C : I → Type t} [∀ i, Category.{w} (C i)]
  {D : I → Type t'} [∀ i, Category.{w'} (D i)]
  {s : IndexedCat C} {t : IndexedCat D}
  (u : s.Change t (𝟭 _))

theorem full_of_fiberMap (h : ∀ i, (u.fiberMap i).Full) :
    u.totalMap.Full := by
  constructor
  intro x y f
  let g := (u.fiberMap y.base).preimage
    (eqToHom (u.agree f.base x.fiber).symm ≫ f.fiber)
  exact ⟨⟨f.base, g⟩, Grothendieck.ext rfl (by simp [g])⟩

theorem faithful_of_fiberMap (h : ∀ i, (u.fiberMap i).Faithful) :
    u.totalMap.Faithful := by
  constructor
  rintro x y ⟨f, a⟩ ⟨g, b⟩ e
  have : f = g := congrArg Grothendieck.Hom.base e
  subst g
  simp only [totalMap, Grothendieck.castSrc_eq] at e
  have e := eq_of_heq (Grothendieck.Hom.mk.inj e).2
  have : a = b := (u.fiberMap _).map_injective ((cancel_epi _).mp e)
  subst b
  rfl

theorem essSurj_of_fiberMap (h : ∀ i, (u.fiberMap i).EssSurj) :
    u.totalMap.EssSurj := by
  constructor
  rintro ⟨i, x⟩
  exact ⟨⟨i, (u.fiberMap i).objPreimage x⟩,
    ⟨(Grothendieck.fiberInclusion t i).mapIso ((u.fiberMap i).objObjPreimageIso x)⟩⟩

theorem isEquivalence_of_fiberMap (h : ∀ i, (u.fiberMap i).IsEquivalence) :
    u.totalMap.IsEquivalence :=
  ⟨u.faithful_of_fiberMap fun _ => inferInstance,
   u.full_of_fiberMap fun _ => inferInstance,
   u.essSurj_of_fiberMap fun _ => inferInstance⟩

end IndexedCat.Change

theorem IndexedSubstitution.Map.isEquivalence_of_terms
    {C : I → Type t} [∀ i, SubstitutionSystem.{w} (C i)] [IndexedSubstitution C]
    {D : I → Type t'} [∀ i, SubstitutionSystem.{w'} (D i)] [IndexedSubstitution D]
    (u : IndexedSubstitution.Map C D (𝟭 _))
    (terms : ∀ i (x : TermContext (C i)) c,
      Function.Bijective fun t : Term x c => (u.map i).term t)
    (colors : ∀ i (d : D i), ∃ c : C i, Nonempty (ctx⟦u.send i c⟧ ≅ ctx⟦d⟧)) :
    u.totalMap.IsEquivalence :=
  u.change.isEquivalence_of_fiberMap fun i =>
    (u.map i).isEquivalence_of_terms (terms i) (colors i)

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category SubstitutionSystem
universe t t' w w' v v' u u'

structure TermContraction {C : Topology.Prismᵒᵖ → Type t} [∀ p, SubstitutionSystem.{w} (C p)]
    [IndexedSubstitution C]
    {D : Topology.Prismᵒᵖ → Type t'} [∀ p, SubstitutionSystem.{w'} (D p)] [IndexedSubstitution D]
    (d : IndexedSubstitution.Map C D (𝟭 _)) where
  colors (p) : Function.Surjective (d.send p)
  terms (p) (x : TermContext (C p)) (c : C p) : Function.Surjective fun t : Term x c => (d.map p).term t
  homotopy {p} {x : TermContext (C p)} {c : C p} (t : Term x c) (s : p.unop ⟶ Topology.Prism.interval) : Term x c
  pull {p q} (f : p ⟶ q) {x : TermContext (C p)} {c} (t : Term x c) (s) :
    (IndexedSubstitution.rename f).term (homotopy t s) = homotopy ((IndexedSubstitution.rename f).term t) (f.unop ≫ s)
  image {p} {x : TermContext (C p)} {c} (t : Term x c) (s) :
    (d.map p).term (homotopy t s) = (d.map p).term t
  zero {p} {x : TermContext (C p)} {c} (t : Term x c) :
    homotopy t (Topology.Prism.const _ 0) = t
  one {p} {x : TermContext (C p)} {c} (t t' : Term x c)
      (h : (d.map p).term t = (d.map p).term t') :
    homotopy t (Topology.Prism.const _ 1) = homotopy t' (Topology.Prism.const _ 1)

namespace ConstantIndex
variable (I : Type u) [Category.{v} I]
  (J : Type u') [Category.{v'} J]

def indexedCat : IndexedCat (fun _ : I => J) where
  act _ := 𝟭 J
  id_act _ := rfl
  comp_act _ _ := rfl

abbrev drop : Grothendieck (indexedCat I J) ⥤ J where
  obj x := x.fiber
  map f := f.fiber
  map_id _ := rfl
  map_comp _ _ := rfl

instance strictTransport [HasProjections J] : (indexedCat I J).StrictTransport where
  strictOnSlots_act _ := ⟨fun _ => rfl, fun _ _ => (congrFun Option.map_id _).symm, fun h => h⟩

lemma strictOnSlots [HasProjections J] : StrictOnSlots (drop I J) where
  slots _ := rfl
  slotMaps _ _ := (congrFun Option.map_id _).symm
  proj := by
    intro _ _ _ h
    rcases h with ⟨_, hp⟩
    exact hp

variable (C : Type t) [SubstitutionSystem.{w} C]

abbrev substitutionMap : SubstitutionMap (id : C → C) where
  term t := t
  support _ := rfl
  variable_eq _ _ := rfl
  substitution _ _ _ _ := rfl

/-- Use as a local instance where needed. -/
abbrev indexedSubstitution : IndexedSubstitution (fun _ : I => C) where
  carry _ := id
  rename _ := substitutionMap C
  id_act _ := rfl
  comp_act _ _ := rfl

end ConstantIndex

end

end OAI.CategoryTheory.DG
