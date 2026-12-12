import OAI.CategoryTheory.DG.Displayed
import OAI.CategoryTheory.DG.PointedMap

/-!
Choices of lifts for the individual slots of a marked diagram form a displayed category whose total
category carries the lifted diagram.
-/

/-! Models bearing a comparison map under a functor. And the category of such with a strict leg
bearing witness to a square on the comparison. Also the point-bearing variant for monoidal
categories. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open LaxMonoidal (ε)

universe v u t

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{0} D]

namespace DiagramLifting

structure Candidates (F : D ⥤ C) (Y : C) where
  Index : Type
  val (s : Index) : D
  compare (s : Index) : Y ⟶ F.obj (val s)

variable {F : D ⥤ C} {X Y : C} {Z : D}

structure Candidates.Arr (M : Candidates F Y) (s t : M.Index) where
  map : M.val s ⟶ M.val t
  comm : M.compare s ≫ F.map map = M.compare t

attribute [reassoc] Candidates.Arr.comm

lemma Candidates.Arr.ext {M : Candidates F Y} {s t : M.Index} {u v : M.Arr s t}
    (e : u.map = v.map) : u = v := by cases u; cases v; cases e; rfl

instance (M : Candidates F Y) : SmallCategory M.Index where
  Hom := M.Arr
  id _ := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.map ≫ g.map, by rw [F.map_comp, f.comm_assoc, g.comm]⟩
  id_comp _ := Candidates.Arr.ext (id_comp _)
  comp_id _ := Candidates.Arr.ext (comp_id _)
  assoc _ _ _ := Candidates.Arr.ext (assoc ..)

structure Factorization (M : Candidates F Y) (a : X ⟶ Y) (d : X ⟶ F.obj Z) where
  index : M.Index
  lift : Z ⟶ M.val index
  comm : a ≫ M.compare index = d ≫ F.map lift

namespace Factorization

variable {M : Candidates F Y} {a : X ⟶ Y} {d : X ⟶ F.obj Z}

@[ext]
structure Hom (s t : Factorization M a d) where
  indexMap : s.index ⟶ t.index
  comm : s.lift ≫ indexMap.map = t.lift

lemma ext {s t : Factorization M a d} {f g : Hom s t}
    (e : f.indexMap.map = g.indexMap.map) : f = g := Hom.ext (Candidates.Arr.ext e)

instance : SmallCategory (Factorization M a d) where
  Hom := Hom
  id _ := ⟨𝟙 _, comp_id _⟩
  comp f g := ⟨f.indexMap ≫ g.indexMap,
    (assoc _ f.indexMap.map g.indexMap.map).symm.trans <| by rw [f.comm,g.comm]⟩
  id_comp f := ext (id_comp f.indexMap.map)
  comp_id f := ext (comp_id f.indexMap.map)
  assoc _ _ _ := ext (assoc ..)

end Factorization

variable [MonoidalCategory C] [MonoidalCategory D] [LaxMonoidal F]

structure LiftedPoint (M : Candidates F Y) {p : Prop} (a : p → (𝟙_ C ⟶ Y)) where
  index : M.Index
  point (hp : p) : 𝟙_ D ⟶ M.val index
  comm (hp : p) : a hp ≫ M.compare index = ε F ≫ F.map (point hp)

namespace LiftedPoint

variable {M : Candidates F Y} {p : Prop} {a : p → (𝟙_ C ⟶ Y)}

@[ext]
structure Hom (s t : LiftedPoint M a) where
  indexMap : s.index ⟶ t.index
  comm (hp) : s.point hp ≫ indexMap.map = t.point hp

lemma ext {s t : LiftedPoint M a} {f g : Hom s t}
    (e : f.indexMap.map = g.indexMap.map) : f = g := Hom.ext (Candidates.Arr.ext e)

instance : SmallCategory (LiftedPoint M a) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ => comp_id _⟩
  comp f g := ⟨f.indexMap ≫ g.indexMap, fun _ =>
    (assoc _ f.indexMap.map g.indexMap.map).symm.trans <| by rw [f.comm,g.comm]⟩
  id_comp f := ext (id_comp f.indexMap.map)
  comp_id f := ext (comp_id f.indexMap.map)
  assoc _ _ _ := ext (assoc ..)

variable (M a) in
def unmarked (h : ¬p) : LiftedPoint M a ≌ M.Index where
  functor := { obj := index, map := fun f => f.indexMap }
  inverse := {
    obj := fun s => ⟨s, fun hp => (h hp).elim, fun hp => (h hp).elim⟩
    map := fun f => ⟨f, fun hp => (h hp).elim⟩ }
  unitIso := NatIso.ofComponents
    (fun _ => {
      hom := ⟨𝟙 _, fun hp => (h hp).elim⟩
      inv := ⟨𝟙 _, fun hp => (h hp).elim⟩
      hom_inv_id := Hom.ext (id_comp _)
      inv_hom_id := Hom.ext (id_comp _) })
    (fun f => Hom.ext ((comp_id f.indexMap).trans (id_comp _).symm))
  counitIso := Iso.refl _
  functor_unitIso_comp _ := id_comp _

variable (M a) in
def marked (hp : p) : LiftedPoint M a ≌ Factorization M (a hp) (ε F) where
  functor := {
    obj := fun s => ⟨s.index, s.point hp, s.comm hp⟩
    map := fun f => ⟨f.indexMap, f.comm hp⟩ }
  inverse := {
    obj := fun s => ⟨s.index, fun _ => s.lift, fun _ => s.comm⟩
    map := fun f => ⟨f.indexMap, fun _ => f.comm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := id_comp _

end LiftedPoint
end DiagramLifting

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
  {J : Type} [SmallCategory J] {s : MarkedSlots J}
  {F : D ⥤ C} [F.Braided] {A : MarkedDiagram s C}
  {x y z : J}

structure DiagramLifting (F : D ⥤ C) (A : MarkedDiagram s C) where
  choices (x : J) (i : s.Cell x) : DiagramLifting.Candidates F ((A.pointedDiagram x).factor i)

namespace DiagramLifting

variable (P : DiagramLifting F A)

abbrev LiftedSlot (x : J) (i : s.Cell x) :=
  LiftedPoint (P.choices x i) ((A.pointedDiagram x).point i)

abbrev LiftFamily (x : J) := ∀ i, P.LiftedSlot x i

abbrev value (u : P.LiftFamily x) (i : s.Cell x) :=
  (P.choices x i).val (u i).index

def pointedDiagram (u : P.LiftFamily x) : PointedDiagram (s.mark x) D :=
  (IndexedTensor.choose (P.value u)).pointedDiagram (fun i => (u i).point)

lemma strong (u : P.LiftFamily x) : (P.pointedDiagram u).Strong :=
  (IndexedTensor.choose _).strong_pointedDiagram _

abbrev compareSlot (u : P.LiftFamily x) (i) := (P.choices x i).compare (u i).index

def comparison (u : P.LiftFamily x) :
    PointedMap (A.pointedDiagram x) ((P.pointedDiagram u).mapAlong F) :=
  PointedMap.lift ((P.pointedDiagram u).strong_mapAlong F (P.strong u)) (P.compareSlot u)
    (fun i => (u i).comm)

lemma preservesSupport (u : P.LiftFamily x) : (P.comparison u).PreservesSupport :=
  PointedMap.lift_preservesSupport ((P.pointedDiagram u).strong_mapAlong F (P.strong u))
    (P.compareSlot u) _

lemma singletonMap (u : P.LiftFamily x) (i) :
    (P.comparison u).singletonMap (P.preservesSupport u) i = P.compareSlot u i :=
  PointedMap.singletonMap_lift ((P.pointedDiagram u).strong_mapAlong F (P.strong u))
    (P.compareSlot u) _ i

lemma preservesSupport_support (u : P.LiftFamily x) (t) : (P.comparison u).support t = t :=
  P.preservesSupport u t

@[ext]
structure LiftedMap (f : x ⟶ y) (u : P.LiftFamily x) (v : P.LiftFamily y) where
  pointedMap : PointedMap (P.pointedDiagram u) (P.pointedDiagram v)
  comm : (A.map f).comp (P.comparison v) = (P.comparison u).comp (pointedMap.mapAlong F)

variable {P} {u : P.LiftFamily x} {v : P.LiftFamily y}
  {w : P.LiftFamily z} {f : x ⟶ y} {g : y ⟶ z}

namespace LiftedMap

lemma over (a : P.LiftedMap f u v) : s.Over f a.pointedMap := by
  intro t
  have h := congrArg (fun k => k.support t) a.comm
  erw [PointedMap.support_comp, P.preservesSupport_support, A.over, PointedMap.support_comp,
    P.preservesSupport_support, PointedMap.mapAlong_support] at h
  exact h.symm

def id' (u : P.LiftFamily x) {f : x ⟶ x} (e : f = 𝟙 _) : P.LiftedMap f u u where
  pointedMap := .id _
  comm := by rw [e,A.map_id,PointedMap.id_comp,PointedMap.mapAlong_id,PointedMap.comp_id]

def comp' (a : P.LiftedMap f u v) (b : P.LiftedMap g v w) {h} (e : f ≫ g = h) :
    P.LiftedMap h u w where
  pointedMap := a.pointedMap.comp b.pointedMap
  comm := by
    rw [← e, A.map_comp, PointedMap.assoc, b.comm, ← PointedMap.assoc, a.comm,
      PointedMap.assoc, PointedMap.mapAlong_comp]

end LiftedMap

def displayed (P : DiagramLifting F A) : Displayed J where
  Obj := P.LiftFamily
  Hom := P.LiftedMap
  id' u e := LiftedMap.id' u e
  comp' a b e := LiftedMap.comp' a b e
  id_comp' _ a := LiftedMap.ext (PointedMap.id_comp a.pointedMap)
  comp_id' a _ := LiftedMap.ext (PointedMap.comp_id a.pointedMap)
  assoc' a b c _ _ _ _ := LiftedMap.ext (PointedMap.assoc a.pointedMap b.pointedMap c.pointedMap)

variable (P)

abbrev Total := P.displayed.Total

abbrev projection : P.Total ⥤ J := P.displayed.fst

def liftedDiagram : MarkedDiagram (s.pull P.projection) D where
  pointedDiagram x := P.pointedDiagram x.val
  map a := a.val.pointedMap
  over a := a.val.over
  map_id _ := rfl
  map_comp _ _ := rfl

lemma liftedDiagram_strong : P.liftedDiagram.Strong := fun x => P.strong x.val

def displayMap : A.pull P.projection ⟶ P.liftedDiagram.post F where
  atPointedDiagram x := P.comparison x.val
  straight x := P.preservesSupport x.val
  natural a := a.val.comm

lemma displayMap_singletonMap (x : P.Total) (i) :
    P.displayMap.singleton x i = P.compareSlot x.val i := P.singletonMap x.val i

end DiagramLifting

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open LaxMonoidal (ε)

universe v u t

namespace DiagramLifting
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type t} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D]
  {J : Type} [SmallCategory J] {s : MarkedSlots J}
  {F : D ⥤ C} [F.Braided] {A : MarkedDiagram s C}
  {x y z : J}
  {P : DiagramLifting F A}

variable (P)

def comparisonMap (u : P.LiftFamily x) (t : Set (s.Cell x)) :
    (A.pointedDiagram x).subsetDiagram.obj t ⟶ F.obj ((P.pointedDiagram u).subsetDiagram.obj t) :=
  (P.comparison u).supportMap.map (P.preservesSupport u t)

lemma comparisonMap_markedPoint (u : P.LiftFamily x) {t} (h : t ⊆ s.mark x) :
    (A.pointedDiagram x).markedPoint h ≫ P.comparisonMap u t = ε F ≫
      F.map ((P.pointedDiagram u).markedPoint h) :=
  ((P.comparison u).markedPoint_map (P.preservesSupport u t) h h).trans
    ((P.pointedDiagram u).markedPoint_mapAlong F h)

def input (A : MarkedDiagram s C) (f : x ⟶ y) (j) :
    (A.pointedDiagram x).subsetDiagram.obj (s.preimage f {j}) ⟶ (A.pointedDiagram y).factor j :=
  ((A.map f).op j).atSupport (A.over f {j})

lemma input_out (A : MarkedDiagram s C) (f : x ⟶ y) (j) :
    (A.map f).IsComponent j _ (input A f j) :=
  SupportedMap.at_atSupport ((A.map f).op j) (A.over f {j})

variable {P} {f : x ⟶ y} {u u' : P.LiftFamily x} {v v' : P.LiftFamily y}

lemma compare_iff {k : PointedMap (P.pointedDiagram u) (P.pointedDiagram v)}
    {m : ∀ j, (P.pointedDiagram u).subsetDiagram.obj (s.preimage f {j}) ⟶ P.value v j}
    (h : ∀ j, k.IsComponent j _ (m j)) :
    (A.map f).comp (P.comparison v) = (P.comparison u).comp (k.mapAlong F) ↔
    ∀ j, input A f j ≫ P.compareSlot v j = P.comparisonMap u _ ≫ F.map (m j) := by
  rw [show _ = _ ↔ ∀ j, ((A.map f).comp (P.comparison v)).op j =
        ((P.comparison u).comp (k.mapAlong F)).op j from
      ⟨by intro e j; rw [e], PointedMap.op_ext ((P.pointedDiagram _).strong_mapAlong F (P.strong v))⟩]
  refine forall_congr' fun j => ?_
  rw [← P.singletonMap]
  exact SupportedMap.At.iff
    ((input_out ..).post _ (P.preservesSupport v))
    (((h j).mapAlong F).pre _ (P.preservesSupport u _))

namespace LiftedMap

def component (a : P.LiftedMap f u v) (j) :
    (P.pointedDiagram u).subsetDiagram.obj (s.preimage f {j}) ⟶ P.value v j :=
  (a.pointedMap.op j).atSupport (a.over _)

lemma component_out (a : P.LiftedMap f u v) (j) : a.pointedMap.IsComponent j _ (a.component j) :=
  (a.pointedMap.op j).at_atSupport _

lemma component_comm (a : P.LiftedMap f u v) (j) :
    input A f j ≫ P.compareSlot v j = P.comparisonMap u _ ≫ F.map (a.component j) :=
  (compare_iff a.component_out).mp a.comm j

lemma component_fillComm (a : P.LiftedMap f u v) (j) (hj : j ∈ s.mark y) :
    (P.pointedDiagram u).markedPoint (s.preimage_marked f (Set.singleton_subset_iff.mpr hj)) ≫
      a.component j =
      (v j).point hj :=
  (a.component_out j).fill_comm hj _

lemma component_ext {a b : P.LiftedMap f u v} (e : ∀ j, a.component j = b.component j) : a = b :=
  LiftedMap.ext (PointedMap.op_ext (P.strong v)
    (fun j => (SupportedMap.At.iff (a.component_out j) (b.component_out j)).mpr (e j)))

lemma of_component
    (m : ∀ j, (P.pointedDiagram u).subsetDiagram.obj (s.preimage f {j}) ⟶ P.value v j)
    (point : ∀ j hj, (P.pointedDiagram u).markedPoint (s.preimage_marked f
          (Set.singleton_subset_iff.mpr hj)) ≫
        m j = (v j).point hj)
    (sq : ∀ j, input A f j ≫ P.compareSlot v j = P.comparisonMap u _ ≫ F.map (m j)) :
    ∃ a : P.LiftedMap f u v, ∀ j, a.component j = m j := by
  obtain ⟨k, p⟩ := MarkedSlots.pack_out (P.strong v) f m point
  let a : P.LiftedMap f u v := ⟨k, (compare_iff p).mpr sq⟩
  exact ⟨a, fun j => SupportedMap.At.eq (a.component_out j) (p j)⟩

lemma preservesSupport (a : P.LiftedMap (𝟙 x) u u') : a.pointedMap.PreservesSupport :=
  fun t => (a.over t).trans (s.preimage_id t)

def singletonMap (a : P.LiftedMap (𝟙 x) u u') (i) :
    P.value u i ⟶ P.value u' i :=
  a.pointedMap.singletonMap a.preservesSupport i

lemma id_singletonMap (i) :
    (id' u rfl).singletonMap i = 𝟙 _ :=
  PointedMap.singletonMap_id (P.pointedDiagram u) i

lemma comp_singletonMap {u'' : P.LiftFamily x} (a : P.LiftedMap (𝟙 x) u u')
    (b : P.LiftedMap (𝟙 x) u' u'') (i) :
    (a.comp' b (id_comp _)).singletonMap i = a.singletonMap i ≫ b.singletonMap i :=
  PointedMap.singletonMap_comp _ _ a.preservesSupport b.preservesSupport i

lemma singletonMap_ext {a b : P.LiftedMap (𝟙 x) u u'} (e : ∀ i, a.singletonMap i =
      b.singletonMap i) :
    a = b :=
  LiftedMap.ext (PointedMap.preservesSupport_ext (P.strong u') a.preservesSupport b.preservesSupport
      e)

end LiftedMap

lemma pointedMap_iff {I : Type} [Finite I] {α : Set I} {a b : PointedDiagram α C}
    {k l : PointedMap a b}
    (sb : b.Strong) (hk : k.PreservesSupport) (hl : l.PreservesSupport) :
    k = l ↔ ∀ i, k.singletonMap hk i = l.singletonMap hl i :=
  ⟨by rintro rfl; intros; rfl, PointedMap.preservesSupport_ext sb hk hl⟩

lemma preservesSupport_iff {k : PointedMap (P.pointedDiagram u) (P.pointedDiagram u')}
    (h : k.PreservesSupport) :
    (A.map (𝟙 x)).comp (P.comparison u') = (P.comparison u).comp (k.mapAlong F) ↔
    ∀ i, P.compareSlot u i ≫ F.map (k.singletonMap h i) = P.compareSlot u' i := by
  rw [A.map_id, PointedMap.id_comp]
  have g : (k.mapAlong F).PreservesSupport := h
  have t := (P.preservesSupport u).comp g
  rw [pointedMap_iff ((P.pointedDiagram _).strong_mapAlong F (P.strong u'))
      (P.preservesSupport u') t]

  refine forall_congr' fun i => ?_
  rw [PointedMap.singletonMap_comp _ _ (P.preservesSupport u) g,
      PointedMap.mapAlong_singletonMap F k h,
    P.singletonMap, P.singletonMap]
  exact eq_comm

namespace LiftedMap

lemma singletonMap_comm (a : P.LiftedMap (𝟙 x) u u') (i) :
    P.compareSlot u i ≫ F.map (a.singletonMap i) = P.compareSlot u' i :=
  (preservesSupport_iff a.preservesSupport).mp a.comm i

lemma of_singletonMap
    (m : ∀ i, P.value u i ⟶ P.value u' i)
    (point : ∀ i hi, (u i).point hi ≫ m i = (u' i).point hi)
    (sq : ∀ i, P.compareSlot u i ≫ F.map (m i) = P.compareSlot u' i) :
    ∃ a : P.LiftedMap (𝟙 x) u u', ∀ i, a.singletonMap i = m i :=
  let k := PointedMap.lift (a := P.pointedDiagram u) (P.strong u') m point
  have h := PointedMap.lift_preservesSupport (a := P.pointedDiagram u) (P.strong u') m point
  ⟨⟨k, (preservesSupport_iff h).mpr (by intro i; rw [PointedMap.singletonMap_lift]; exact sq i)⟩,
    PointedMap.singletonMap_lift (a := P.pointedDiagram u) (P.strong u') m point⟩

lemma post_component (a : P.LiftedMap f u v) (b : P.LiftedMap (𝟙 y) v v') (j) :
    (a.comp' b (comp_id _)).component j = a.component j ≫ b.singletonMap j :=
  SupportedMap.At.eq (a.comp' b (comp_id _) |>.component_out j)
    ((a.component_out j).post b.pointedMap b.preservesSupport)

end LiftedMap
end DiagramLifting

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open LaxMonoidal (ε)

universe v u t

namespace DiagramLifting
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type t} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D]
  {J : Type} [SmallCategory J] {s : MarkedSlots J}
  {F : D ⥤ C} [F.Braided] {A : MarkedDiagram s C}
  {x y z : J}
  {P : DiagramLifting F A}

variable {T : Type} [SmallCategory T] {p : T ⥤ J}
  {B : MarkedDiagram (s.pull p) D}

structure DiagramLift (P : DiagramLifting F A) (m : A.pull p ⟶ B.post F) where
  strong : B.Strong
  index (x : T) (i) : (P.choices (p.obj x) i).Index
  matchIso (x : T) (i) : (B.pointedDiagram x).factor i ≅ (P.choices _ i).val (index x i)
  square (x : T) (i) :
    m.singleton x i ≫ F.map (matchIso x i).hom = (P.choices _ i).compare (index x i)

namespace DiagramLift
variable {m : A.pull p ⟶ B.post F} (c : P.DiagramLift m) {r s' : T}

def liftFamily (x : T) : P.LiftFamily (p.obj x) := fun i => {
  index := c.index x i
  point h := (B.pointedDiagram x).point i h ≫ (c.matchIso x i).hom
  comm h := by
    have w :
        (A.pointedDiagram (p.obj x)).point i h ≫ m.singleton x i = ε F ≫ F.map ((B.pointedDiagram x).point i h) :=
      (m.atPointedDiagram x).point_singletonMap (m.straight x) i h
    erw [← c.square, ← assoc, w, F.map_comp, assoc]
}

def toComponent (x : T) : PointedMap (B.pointedDiagram x) (P.pointedDiagram (c.liftFamily x)) :=
  PointedMap.lift (P.strong _) (fun i => (c.matchIso x i).hom) (fun _ _ => rfl)

def fromComponent (x : T) : PointedMap (P.pointedDiagram (c.liftFamily x)) (B.pointedDiagram x) :=
  PointedMap.lift (c.strong x) (fun i => (c.matchIso x i).inv) (fun i h =>
    (assoc ((B.pointedDiagram x).point i h) (c.matchIso x i).hom _).trans
      (by rw [Iso.hom_inv_id,comp_id]))

lemma preservesSupport (x : T) : (c.toComponent x).PreservesSupport :=
  PointedMap.lift_preservesSupport _ _ _

lemma preservesSupport_inv (x : T) : (c.fromComponent x).PreservesSupport :=
  PointedMap.lift_preservesSupport _ _ _

lemma toComponent_singleton (x : T) (i) :
    (c.toComponent x).singletonMap (c.preservesSupport x) i = (c.matchIso x i).hom :=
  PointedMap.singletonMap_lift ..

lemma fromComponent_singleton (x : T) (i) :
    (c.fromComponent x).singletonMap (c.preservesSupport_inv x) i = (c.matchIso x i).inv :=
  PointedMap.singletonMap_lift ..

lemma hom_inv (x : T) : (c.toComponent x).comp (c.fromComponent x) = .id _ :=
  PointedMap.preservesSupport_ext (c.strong x) ((c.preservesSupport x).comp
      (c.preservesSupport_inv x)) PointedMap.preservesSupport_id (by
    intro i; rw [PointedMap.singletonMap_comp _ _ (c.preservesSupport x) (c.preservesSupport_inv x),
      c.toComponent_singleton, c.fromComponent_singleton, PointedMap.singletonMap_id, Iso.hom_inv_id])

lemma inv_hom (x : T) : (c.fromComponent x).comp (c.toComponent x) = .id _ :=
  PointedMap.preservesSupport_ext (P.strong _) ((c.preservesSupport_inv x).comp
      (c.preservesSupport x)) PointedMap.preservesSupport_id (by
    intro i; rw [PointedMap.singletonMap_comp _ _ (c.preservesSupport_inv x) (c.preservesSupport x),
      c.fromComponent_singleton, c.toComponent_singleton, PointedMap.singletonMap_id, Iso.inv_hom_id])

lemma toComponent_comm (x : T) :
    (m.atPointedDiagram x).comp ((c.toComponent x).mapAlong F) = P.comparison (c.liftFamily x) := by
  have h : ((c.toComponent x).mapAlong F).PreservesSupport := c.preservesSupport x
  refine PointedMap.preservesSupport_ext ((P.pointedDiagram _).strong_mapAlong F (P.strong _))
    ((m.straight x).comp h) (P.preservesSupport _) fun i => ?_
  rw [PointedMap.singletonMap_comp _ _ (m.straight x) h,
    PointedMap.mapAlong_singletonMap F _ (c.preservesSupport x), c.toComponent_singleton, P.singletonMap]
  exact c.square x i

def move (f : r ⟶ s') : P.LiftedMap (p.map f) (c.liftFamily r) (c.liftFamily s') where
  pointedMap := (c.fromComponent r).comp ((B.map f).comp (c.toComponent s'))
  comm := by
    have w : (c.toComponent r).comp ((c.fromComponent r).comp ((B.map f).comp (c.toComponent s'))) =
        (B.map f).comp (c.toComponent s') := by
      rw [← PointedMap.assoc, c.hom_inv, PointedMap.id_comp]
    have n : (A.map (p.map f)).comp (m.atPointedDiagram s') =
        (m.atPointedDiagram r).comp ((B.map f).mapAlong F) := m.natural f
    rw [← c.toComponent_comm, ← PointedMap.assoc, n, ← c.toComponent_comm r,
      PointedMap.assoc (m.atPointedDiagram r) ((B.map f).mapAlong F),
      PointedMap.assoc (m.atPointedDiagram r) ((c.toComponent r).mapAlong F),
      ← PointedMap.mapAlong_comp, ← PointedMap.mapAlong_comp F (c.toComponent r), w]

lemma move_toComponent (f : r ⟶ s') :
    (c.toComponent r).comp (c.move f).pointedMap = (B.map f).comp (c.toComponent s') := by
  unfold move; dsimp only
  rw [← PointedMap.assoc, c.hom_inv, PointedMap.id_comp]

lemma move_id (x : T) :
    c.move (𝟙 x) = .id' _ (p.map_id x) := by
  apply LiftedMap.ext
  dsimp only [move, LiftedMap.id']
  rw [B.map_id, PointedMap.id_comp, c.inv_hom]

lemma move_comp {t} (f : r ⟶ s') (g : s' ⟶ t) :
    c.move (f ≫ g) = (c.move f).comp' (c.move g) (p.map_comp f g).symm := by
  apply LiftedMap.ext
  dsimp only [move, LiftedMap.comp']
  rw [B.map_comp, PointedMap.assoc (B.map f), PointedMap.assoc (c.fromComponent r),
    PointedMap.assoc (B.map f), ← PointedMap.assoc (c.toComponent s'), c.hom_inv, PointedMap.id_comp]

def lift : T ⥤ P.Total where
  obj x := ⟨_, c.liftFamily x⟩
  map f := ⟨p.map f, c.move f⟩
  map_id x :=
    (congrArg (Displayed.totalHom (W := P.displayed)) (c.move_id x)).trans
      (Displayed.totalHom_id _ (p.map_id x))
  map_comp f g :=
    (congrArg (Displayed.totalHom (W := P.displayed)) (c.move_comp f g)).trans
      (Displayed.totalHom_comp _ _ (p.map_comp f g).symm)

def toLift : B ⟶ P.liftedDiagram.pull c.lift where
  atPointedDiagram := c.toComponent
  straight := c.preservesSupport
  natural f := (c.move_toComponent f).symm

lemma join : m ≫ (MarkedDiagram.postFunctor F _).map c.toLift =
    (MarkedDiagram.pullFunctor c.lift).map P.displayMap :=
  MarkedDiagram.Hom.ext fun x => c.toComponent_comm x

instance : IsIso c.toLift :=
  (MarkedDiagram.isIso_iff c.strong (fun x => P.liftedDiagram_strong (c.lift.obj x)) _).mpr fun x
    i =>
    show IsIso ((c.toComponent x).singletonMap _ i) by rw [c.toComponent_singleton]; infer_instance

end DiagramLift
end DiagramLifting

end

end OAI.CategoryTheory.DG
