import OAI.CategoryTheory.DG.MarkedRealization
import OAI.CategoryTheory.DG.MatchingPullback

/-!
Monoidal functors transport supported maps, distinguished points and the operations that fill marked
slots.
-/

/-! Mapping along a strong symmetric monoidal functor. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

universe w
open MonoidalCategory _root_.CategoryTheory.Functor LaxMonoidal OplaxMonoidal
variable {I J K : Type}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
  {R : SubsetDiagram I C} {S : SubsetDiagram J C} {T : SubsetDiagram K C}
  (L : C ⥤ D) [L.Braided]
  {X Y : C}

namespace SubsetDiagram

theorem post_unit (R : SubsetDiagram I C) :
    (R.postObj L).unit.hom = L.map R.unit.hom ≫ η L := rfl

theorem post_decompose (R : SubsetDiagram I C) {t a b} (p : DisjointUnion t a b) :
    (R.postObj L).decompose p = L.map (R.decompose p) ≫ δ L _ _ := by
  have h (s) : (R.postObj L).decompose (.emptyLeft s) =
      L.map (R.decompose (.emptyLeft s)) ≫ δ L _ _ := by
    rw [← cancel_mono ((R.postObj L).unit.hom ▷ _), decompose_emptyLeft]
    change (λ_ (L.obj (R.obj s))).inv = _ ≫ (R.postObj L).unit.hom ▷ L.obj (R.obj s)
    rw [post_unit, OplaxMonoidal.left_unitality L, ← R.decompose_emptyLeft s,
        L.map_comp_assoc, ← δ_natural_left_assoc, comp_whiskerRight, assoc]
  induction p using DisjointUnion.byParts with
  | head => exact h _
  | tail =>
    rw [(R.postObj L).decompose_flip (.emptyLeft t), R.decompose_flip (.emptyLeft t), h t,
      L.map_comp_assoc, SplitExtension.Unnormalized.preservesBraiding, assoc]
    rfl
  | parts p =>
    rw [(R.postObj L).decompose_parts p, R.decompose_parts p]
    rfl

end SubsetDiagram

namespace LaxLabels

def precomp (F : LaxLabels.{w} D) : LaxLabels.{w} C where
  obj X := F.obj (L.obj X)
  map f := F.map (L.map f)
  map_id _ := by rw [L.map_id, map_id]
  map_comp _ _ _ := by rw [L.map_comp, map_comp]
  unit := F.map (ε L) F.unit
  pair x y := F.map (μ L _ _) (F.pair x y)
  map_tensor _ _ _ _ := by rw [← map_comp, ← μ_natural, map_comp, map_tensor]
  assoc x y z := by
    rw [← map_whiskerRight, ← map_whiskerLeft]
    simp only [← F.map_comp]
    rw [Category.assoc, LaxMonoidal.associativity]
    simp only [map_comp, F.assoc]
  left x := by
    rw [← map_whiskerRight, ← map_comp, ← map_comp, ← LaxMonoidal.left_unitality, left]
  right x := by
    rw [← map_whiskerLeft, ← map_comp, ← map_comp, ← LaxMonoidal.right_unitality, right]
  flip x y := by
    rw [← map_comp, LaxBraided.braided, map_comp, flip]

def postInput (F : LaxLabels.{w} D) (R : SubsetDiagram I C) :
    F.Input (R.postObj L) ≃ (F.precomp L).Input R where
  toFun a := {
    get := a.get
    unit := by
      change F.map (L.map R.unit.hom) _ = F.map (ε L) F.unit
      rw [← a.unit, ← map_comp, R.post_unit L, Category.assoc, Monoidal.η_ε, comp_id]
    decompose := fun p => by
      change F.map (L.map (R.decompose p)) _ = F.map (μ L _ _) (F.pair _ _)
      rw [← a.decompose p, ← map_comp, R.post_decompose L,
        Category.assoc, Monoidal.δ_μ, comp_id]
  }
  invFun a := {
    get := a.get
    unit := by
      have e : F.map (L.map R.unit.hom) _ = F.map (ε L) F.unit := a.unit
      rw [R.post_unit L, map_comp, e, ← map_comp, Monoidal.ε_η, map_id]
    decompose := fun p => by
      have e : F.map (L.map (R.decompose p)) _ = F.map (μ L _ _) (F.pair _ _) := a.decompose p
      rw [R.post_decompose L, map_comp, e, ← map_comp, Monoidal.μ_δ, map_id]
  }
  left_inv _ := rfl
  right_inv _ := rfl

end LaxLabels

variable {F : LaxLabels.{w} D}

namespace SupportedMap

def mapAlong (q : SupportedMap R X) : SupportedMap (R.postObj L) (L.obj X) :=
  ⟨q.support, L.map q.map⟩

theorem mapAlong_eval (q : SupportedMap R X) (a : F.Input (R.postObj L)) :
    (q.mapAlong L).eval a = q.eval (F.postInput L R a) := rfl

theorem mapAlong_atSupport (q : SupportedMap R X) {t} (h : q.support = t) :
    (q.mapAlong L).atSupport h = L.map (q.atSupport h) := by
  subst t
  rw [atSupport_rfl, atSupport_rfl]
  rfl

theorem mapAlong_var (t) :
    (SupportedMap.var R t).mapAlong L = SupportedMap.var (R.postObj L) t := by
  apply ext_eval
  intro G a
  rw [mapAlong_eval, var_eval, var_eval]
  rfl

theorem mapAlong_post (q : SupportedMap R X) (f : X ⟶ Y) :
    (q.post f).mapAlong L = (q.mapAlong L).post (L.map f) :=
  congrArg (mk _) (L.map_comp _ _)

theorem mapAlong_unit :
    (SupportedMap.unit R).mapAlong L = (SupportedMap.unit (R.postObj L)).post (ε L) := by
  apply ext_eval
  intro G a
  rw [mapAlong_eval, unit_eval, post_eval, unit_eval]
  rfl

theorem mapAlong_ofPoint (p : 𝟙_ C ⟶ X) :
    (SupportedMap.ofPoint R p).mapAlong L = SupportedMap.ofPoint (R.postObj L) (ε L ≫ L.map p) := by
  rw [ofPoint, mapAlong_post, mapAlong_unit, ← SupportedMap.post_ofPoint]
  rfl

end SupportedMap

namespace SupportMap

def mapAlong (f : SupportMap R S) : SupportMap (R.postObj L) (S.postObj L) :=
  ofAct (fun t => (f.component t).mapAlong L)
    (fun G a => (G.postInput L S).symm (f.act (G.postInput L R a))) (by intros; rfl)

theorem mapAlong_map (f : SupportMap R S) {t s} (e : f.support t = s) :
    (f.mapAlong L).map e = L.map (f.map e) := SupportedMap.mapAlong_atSupport ..

theorem mapAlong_substitute (f : SupportMap R S) (q : SupportedMap S X) :
    (f.substitute q).mapAlong L = (f.mapAlong L).substitute (q.mapAlong L) :=
  SupportedMap.mapAlong_post ..

theorem mapAlong_id : (id R).mapAlong L = id _ :=
  ext (fun _ => SupportedMap.mapAlong_var ..)

theorem mapAlong_comp (f : SupportMap R S) (g : SupportMap S T) :
    (f.comp g).mapAlong L = (f.mapAlong L).comp (g.mapAlong L) :=
  ext (fun _ => mapAlong_substitute ..)

end SupportMap

theorem SubsetDiagram.Strong.post (h : R.Strong) : (R.postObj L).Strong := by
  intro t a b p
  have := h p
  rw [R.post_decompose L]
  exact IsIso.comp_isIso

variable {α : Set I} {β : Set J} {γ : Set K}

namespace PointedDiagram

variable (a : PointedDiagram α C)

def mapAlong : PointedDiagram α D where
  factor i := L.obj (a.factor i)
  subsetDiagram := a.subsetDiagram.postObj L
  singletonIso i := L.mapIso (a.singletonIso i)
  fill m h := (a.fill m h).mapAlong L
  support_fill := a.support_fill
  fill_empty := by rw [a.fill_empty,SupportMap.mapAlong_id]
  fill_union _ _ _ _ := by rw [← SupportMap.mapAlong_comp,a.fill_union]
  localize m hm n hn t e :=
    congrArg (SupportedMap.mapAlong L) (a.localize m hm n hn t e)
  point i h := ε L ≫ L.map (a.point i h)
  fill_singleton i hi := by
    rw [← SupportedMap.mapAlong_ofPoint, ← a.fill_singleton]
    exact (SupportedMap.mapAlong_post ..).symm

theorem strong_mapAlong (h : a.Strong) : (a.mapAlong L).Strong := h.post L

end PointedDiagram

namespace PointedMap

variable {a : PointedDiagram α C} {b : PointedDiagram β C} {c : PointedDiagram γ C}

def mapAlong (f : PointedMap a b) : PointedMap (a.mapAlong L) (b.mapAlong L) where
  supportMap := f.supportMap.mapAlong L
  support_marked := f.support_marked
  fill_comm n hn :=
    ((SupportMap.mapAlong_comp L _ _).symm.trans (congrArg (SupportMap.mapAlong L) (f.fill_comm n hn))).trans
      (SupportMap.mapAlong_comp ..)

theorem mapAlong_support (f : PointedMap a b) (t) : (f.mapAlong L).support t = f.support t := rfl

theorem mapAlong_op (f : PointedMap a b) (j) :
    (f.op j).mapAlong L = (f.mapAlong L).op j :=
  SupportMap.mapAlong_substitute ..

theorem mapAlong_id (a : PointedDiagram α C) : (id a).mapAlong L = id _ :=
  ext (SupportMap.mapAlong_id ..)

theorem mapAlong_comp (f : PointedMap a b) (g : PointedMap b c) :
    (f.comp g).mapAlong L = (f.mapAlong L).comp (g.mapAlong L) :=
  ext (SupportMap.mapAlong_comp ..)

theorem mapAlong_singletonMap {b : PointedDiagram α C} (f : PointedMap a b)
    (hf : f.PreservesSupport) (i) :
    (f.mapAlong L).singletonMap hf i = L.map (f.singletonMap hf i) := by
  unfold singletonMap
  rw [L.map_comp, L.map_comp, ← SupportMap.mapAlong_map]
  rfl

end PointedMap

namespace MarkedDiagram
universe v'' u''
variable {Base : Type u''} [Category.{v''} Base] {s : MarkedSlots Base}

def post (A : MarkedDiagram s C) : MarkedDiagram s D where
  pointedDiagram x := (A.pointedDiagram x).mapAlong L
  map f := (A.map f).mapAlong L
  over f := A.over f
  map_id x := by rw [map_id, PointedMap.mapAlong_id]
  map_comp _ _ := by rw [map_comp, PointedMap.mapAlong_comp]

variable (s) in
def postFunctor : MarkedDiagram s C ⥤ MarkedDiagram s D where
  obj A := A.post L
  map f := {
    atPointedDiagram := fun x => (f.atPointedDiagram x).mapAlong L
    straight := fun x => f.straight x
    natural := fun g =>
      (PointedMap.mapAlong_comp ..).symm.trans
        ((congrArg (PointedMap.mapAlong L) (f.natural g)).trans (PointedMap.mapAlong_comp ..))
  }
  map_id _ := Hom.ext (fun _ => PointedMap.mapAlong_id ..)
  map_comp _ _ := Hom.ext (fun _ => PointedMap.mapAlong_comp ..)

theorem strong_post (A : MarkedDiagram s C) (h : A.Strong) : (A.post L).Strong :=
  fun x => (A.pointedDiagram x).strong_mapAlong L (h x)

theorem post_send (A : MarkedDiagram s C) {x y} (f : MarkedArrow s x y) :
    (A.send f).mapAlong L = (A.post L).send f :=
  SupportMap.mapAlong_comp ..

theorem activeCatMap_post (A : MarkedDiagram s C) {x y : ActiveCat (SlotSubset s)} (h : x ⟶ y) :
    (A.post L).activeCatMap h = L.map (A.activeCatMap h) := by
  unfold activeCatMap
  rw [← SupportMap.mapAlong_map]
  exact (SupportMap.map_eq_iff ..).mpr (by rw [post_send])

/-- Realization commutes with postcomposition. -/
theorem splitDiagram_post (A : MarkedDiagram s C) :
    (A.post L).splitDiagram = A.splitDiagram.postObj L := by
  refine SplitDiagram.ext_structure rfl ?_ ?_ ?_
  · intro x y f hf
    exact heq_of_eq (A.activeCatMap_post L (x := ⟨x⟩) (y := ⟨y⟩) ⟨f, hf⟩)
  · rintro ⟨x, t⟩ hx
    obtain rfl : t = ∅ := (SlotSubset.blank_iff _).mp hx
    exact heq_of_eq (Iso.ext (by rfl))
  · rintro ⟨x, t⟩ _ _ _ _ c
    cases c.fst
    cases c.snd
    exact heq_of_eq ((A.pointedDiagram x).subsetDiagram.post_decompose L (s.disjointUnion c))

theorem splitDiagram_map_post {A B : MarkedDiagram s C} (f : A ⟶ B) (x) :
    (((postFunctor L s).map f).splitDiagram).app x = L.map (f.splitDiagram.app x) :=
  SupportMap.mapAlong_map L (f.atPointedDiagram x.base).supportMap (f.straight x.base x.subset)

end MarkedDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open LaxMonoidal (ε)

universe v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type t} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D]
  {I J K : Type} {α : Set I} {β : Set J} {γ : Set K}
  {a : PointedDiagram α C} {b : PointedDiagram β C} {c : PointedDiagram γ C}
  {R : SubsetDiagram I C} {S : SubsetDiagram J C} {X Y : C}

namespace SupportedMap

def At (q : SupportedMap R X) (s : Set I) (f : R.obj s ⟶ X) : Prop :=
  q = ⟨s, f⟩

variable {q r : SupportedMap R X} {s : Set I} {f g : R.obj s ⟶ X}

lemma at_atSupport (q : SupportedMap R X) (e : q.support = s) : q.At s (q.atSupport e) :=
  ext e rfl

lemma At.support (h : q.At s f) : q.support = s :=
  congrArg SupportedMap.support h

lemma At.eq (h : q.At s f) (k : q.At s g) : f = g :=
  eq_of_heq <| ((mk.injEq ..).mp (Eq.trans (Eq.symm h) k)).2

lemma At.iff (h : q.At s f) (k : r.At s g) : q = r ↔ f = g := by
  rw [h, k]
  simp only [mk.injEq, true_and, heq_eq_eq]

lemma At.post (h : q.At s f) (a : X ⟶ Y) :
    (q.post a).At s (f ≫ a) := by rw [h]; rfl

lemma At.mapAlong {R : SubsetDiagram I D} {X : D}
    {q : SupportedMap R X} {f : R.obj s ⟶ X} (h : q.At s f) (F : D ⥤ C) [F.Braided] :
    (q.mapAlong F).At s (F.map f) := by rw [h]; rfl

end SupportedMap

lemma SupportMap.at_substitute {t : Set J} {q : SupportedMap S X} {g : S.obj t ⟶ X}
    (f : SupportMap R S)
    (h : q.At t g) {s} (e : f.support t = s) :
    (f.substitute q).At s (f.map e ≫ g) := by
  rw [h]
  exact ((f.component t).at_atSupport e).post g

namespace PointedDiagram
variable (a) {s : Set I}

def markedPoint (h : s ⊆ α) : 𝟙_ C ⟶ a.subsetDiagram.obj s :=
  (a.fillMarked.component s).toPoint ((a.fillMarked_support s).trans (Set.sdiff_eq_empty.mpr h))

lemma fillMarked_markedPoint (h : s ⊆ α) :
    a.fillMarked.component s = SupportedMap.ofPoint _ (a.markedPoint h) :=
  (SupportedMap.ofPoint_toPoint ..).symm

lemma markedPoint_sub (h : s ⊆ α) {q : SupportedMap a.subsetDiagram X}
    {g : a.subsetDiagram.obj s ⟶ X}
    (e : q.At s g) : a.fillMarked.substitute q = SupportedMap.ofPoint _ (a.markedPoint h ≫ g) := by
  rw [e]
  change (a.fillMarked.component s).post g = _
  rw [a.fillMarked_markedPoint h, SupportedMap.post_ofPoint]

lemma markedPoint_mapAlong (a : PointedDiagram α D) (F : D ⥤ C) [F.Braided] (h : s ⊆ α) :
    (a.mapAlong F).markedPoint h = ε F ≫ F.map (a.markedPoint h) := by
  apply SupportedMap.ofPoint_injective (a.mapAlong F).subsetDiagram
  rw [← fillMarked_markedPoint]
  change (a.fillMarked.component s).mapAlong F = _
  rw [a.fillMarked_markedPoint h, SupportedMap.mapAlong_ofPoint]
  rfl

end PointedDiagram

namespace PointedMap

variable {f : PointedMap a b} {j : J} {s : Set I} {g : a.subsetDiagram.obj s ⟶ b.factor j}

abbrev IsComponent (f : PointedMap a b) (j) (s : Set I) (g : a.subsetDiagram.obj s ⟶ b.factor j) :
    Prop :=
  (f.op j).At s g

lemma IsComponent.fill_comm (h : f.IsComponent j s g) (hj : j ∈ β) (hs : s ⊆ α) :
    a.markedPoint hs ≫ g = b.point j hj :=
  SupportedMap.ofPoint_injective a.subsetDiagram ((a.markedPoint_sub hs h).symm.trans
      (f.point j hj))

lemma markedPoint_map (f : PointedMap a b) {t} (e : f.support t = s) (hs : s ⊆ α) (ht : t ⊆ β) :
    a.markedPoint hs ≫ f.supportMap.map e = b.markedPoint ht := by
  apply SupportedMap.ofPoint_injective a.subsetDiagram
  rw [SupportMap.map, ← a.markedPoint_sub hs ((f.supportMap.component t).at_atSupport e)]
  have p := congrArg (fun k => k.component t) (f.fill_comm t ht)
  erw [SupportMap.component_comp, SupportMap.component_comp] at p
  have r : (b.fill t ht).component t = SupportedMap.ofPoint _ (b.markedPoint ht) :=
    (b.localize t ht _ (.refl _) t (by rw [Set.sdiff_self, Set.sdiff_eq_empty.mpr ht])).trans
      (b.fillMarked_markedPoint ht)
  rw [a.fill_of_support _ _ _ (.refl _), r, SupportMap.substitute_ofPoint] at p
  exact p

lemma IsComponent.mapAlong {a : PointedDiagram α D} {b : PointedDiagram β D} {f : PointedMap a b}
    {g : a.subsetDiagram.obj s ⟶ b.factor j} (h : f.IsComponent j s g) (F : D ⥤ C) [F.Braided] :
    (f.mapAlong F).IsComponent j s (F.map g) := by
  unfold IsComponent; rw [← mapAlong_op]
  exact SupportedMap.At.mapAlong h F

lemma IsComponent.post (h : f.IsComponent j s g) {b' : PointedDiagram β C} (k : PointedMap b b')
    (hk : k.PreservesSupport) :
    (f.comp k).IsComponent j s (g ≫ k.singletonMap hk j) := by
  unfold IsComponent; rw [op_comp_preservesSupport f k hk]; exact SupportedMap.At.post h _

lemma IsComponent.pre (h : f.IsComponent j s g) (k : PointedMap c a) {t} (e : k.support s = t) :
    (k.comp f).IsComponent j t (k.supportMap.map e ≫ g) := by
  unfold IsComponent; rw [op_comp]; exact k.supportMap.at_substitute h e

end PointedMap

variable {R : Type} [SmallCategory R] {r : MarkedSlots R} {x y : R}

namespace MarkedSlots

lemma pack_out {p : PointedDiagram (r.mark x) C} {q : PointedDiagram (r.mark y) C}
    (hq : q.Strong) (f : x ⟶ y)
    (m : ∀ j, p.subsetDiagram.obj (r.preimage f {j}) ⟶ q.factor j)
    (s : ∀ j (hj : j ∈ r.mark y),
      p.markedPoint (r.preimage_marked f (Set.singleton_subset_iff.mpr hj)) ≫ m j = q.point j hj) :
    ∃ g : PointedMap p q, ∀ j, g.IsComponent j _ (m j) := by
  let z : ∀ j, SupportedMap p.subsetDiagram (q.factor j) := fun j => ⟨_, m j⟩
  have h j : (z j).At _ (m j) := rfl
  have n j hj : p.fillMarked.substitute (z j) = SupportedMap.ofPoint _ (q.point j hj) :=
    (p.markedPoint_sub (r.preimage_marked f (Set.singleton_subset_iff.mpr hj)) (h j)).trans
      (congrArg _ (s j hj))
  exact ⟨r.pack f hq z (fun _ => rfl) n,
    fun _ => r.pack_op f hq z (fun _ => rfl) n _⟩

end MarkedSlots

end

end OAI.CategoryTheory.DG
