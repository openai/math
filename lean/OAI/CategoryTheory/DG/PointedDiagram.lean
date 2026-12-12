import OAI.CategoryTheory.DG.SupportMap

/-!
Distinguished points fill marked input slots. Morphisms of pointed diagrams commute with filling
these slots.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

universe w
open MonoidalCategory
variable {I J K L : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
  {R : SubsetDiagram I C} {S : SubsetDiagram J C} {T : SubsetDiagram K C} {V : SubsetDiagram L C}
  {X Y : C} {F : LaxLabels.{w} C}

structure PointedDiagram (mark : Set I) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] where
  factor (i : I) : C
  subsetDiagram : SubsetDiagram I C
  singletonIso (i : I) : subsetDiagram.obj {i} ≅ factor i
  fill (m : Set I) (h : m ⊆ mark) : SupportMap subsetDiagram subsetDiagram
  support_fill (m) (h) (t) : (fill m h).support t = t \ m
  fill_empty : fill ∅ (Set.empty_subset _) = .id _
  fill_union (m) (hm) (n) (hn) :
    (fill m hm).comp (fill n hn) = fill (m ∪ n) (Set.union_subset hm hn)
  localize (m) (hm) (n) (hn) (t) (h : t \ m = t \ n) :
    (fill m hm).component t = (fill n hn).component t

  point (i : I) (hi : i ∈ mark) : 𝟙_ C ⟶ factor i
  fill_singleton (i : I) (hi : i ∈ mark) :
    ((fill mark (Set.Subset.refl _)).component {i}).post (singletonIso i).hom =
      SupportedMap.ofPoint subsetDiagram (point i hi)

variable {α : Set I} {β : Set J} {γ : Set K} {δ : Set L}

namespace PointedDiagram
variable (a : PointedDiagram α C)

def var (i : I) : SupportedMap a.subsetDiagram (a.factor i) := ⟨{i}, (a.singletonIso i).hom⟩

theorem var_support (i) : (a.var i).support = {i} := rfl

def fillMarked : SupportMap a.subsetDiagram a.subsetDiagram := a.fill α Set.Subset.rfl

theorem fillMarked_support (t) : a.fillMarked.support t = t \ α := a.support_fill _ _ _

theorem fillMarked_var (i : I) (hi : i ∈ α) :
    a.fillMarked.substitute (a.var i) = SupportedMap.ofPoint a.subsetDiagram (a.point i hi) :=
  a.fill_singleton i hi

abbrev Strong := a.subsetDiagram.Strong

def indexedTensor (ha : a.Strong) : IndexedTensor a.factor := ⟨a.subsetDiagram, ha, a.singletonIso⟩

theorem fill_local (m hm n hn) (q : SupportedMap a.subsetDiagram X)
    (h : q.support \ m = q.support \ n) :
    (a.fill m hm).substitute q = (a.fill n hn).substitute q := by
  unfold SupportMap.substitute
  rw [a.localize m hm n hn q.support h]

variable (m : Set I) (hm : m ⊆ α)

theorem fill_of_support (q : SupportedMap a.subsetDiagram X) (h : q.support ⊆ m) :
    (a.fill m hm).substitute q = a.fillMarked.substitute q := by
  refine a.fill_local _ _ _ _ _ ?_
  rw [Set.sdiff_eq_empty.mpr h, Set.sdiff_eq_empty.mpr (h.trans hm)]

theorem fill_disj (q : SupportedMap a.subsetDiagram X) (h : Disjoint q.support m) :
    (a.fill m hm).substitute q = q := by
  rw [a.fill_local m hm ∅ (Set.empty_subset _), fill_empty, SupportMap.id_substitute]
  rw [h.sdiff_eq_left, Set.sdiff_empty]

theorem fill_var_mem (i : I) (hi : i ∈ m) :
    (a.fill m hm).substitute (a.var i) = SupportedMap.ofPoint a.subsetDiagram
      (a.point i (hm hi)) := by
  rw [fill_of_support, fillMarked_var]
  exact Set.singleton_subset_iff.mpr hi

theorem fill_var_notMem (i : I) (hi : i ∉ m) :
    (a.fill m hm).substitute (a.var i) = a.var i := by
  rw [fill_disj]; rw [var_support]; simpa

end PointedDiagram

namespace IndexedTensor

variable {D : I → C} (B : IndexedTensor D)
  (p : ∀ i ∈ α, 𝟙_ C ⟶ D i)

open Classical

private def specializeSlot (m : Set I) (hm : m ⊆ α) (i : I) : SupportedMap B.diagram (D i) :=
  if hi : i ∈ m then SupportedMap.ofPoint B.diagram (p i (hm hi)) else B.var i

private theorem specializeSlot_support (m hm i) :
    (B.specializeSlot p m hm i).support = {i} \ m := by
  unfold specializeSlot
  split
  next h =>
    rw [Set.sdiff_eq_empty.mpr (Set.singleton_subset_iff.mpr h)]
    rfl
  next h =>
    rw [sdiff_eq_left.mpr (by simpa)]
    rfl

variable [Finite I]

private def specializeMarked (m : Set I) (hm : m ⊆ α) : SupportMap B.diagram B.diagram :=
  B.supportMap (B.specializeSlot p m hm) (by
    intro i j n
    rw [specializeSlot_support, specializeSlot_support]
    exact (Set.disjoint_singleton.mpr n).mono Set.sdiff_subset Set.sdiff_subset)

private theorem specializeMarked_var (m hm i) :
    (B.specializeMarked p m hm).substitute (B.var i) = B.specializeSlot p m hm i :=
  B.supportMap_var _ _ _

def pointedDiagram : PointedDiagram α C where
  factor := D
  subsetDiagram := B.diagram
  singletonIso := B.singletonIso
  fill := B.specializeMarked p
  support_fill m hm t := by
    have h (i : I) : (B.specializeMarked p m hm).support {i} = {i} \ m :=
      (congrArg SupportedMap.support (B.specializeMarked_var p m hm i)).trans (B.specializeSlot_support p m hm i)
    rw [SupportMap.support_eq]
    ext i; simp [h]
  fill_empty := by
    apply B.supportMap_ext
    intro i
    rw [specializeMarked_var, specializeSlot, dite_eq_right (Set.notMem_empty _),
        SupportMap.id_substitute]
  fill_union m hm n hn := by
    apply B.supportMap_ext
    intro i
    rw [SupportMap.comp_substitute, specializeMarked_var, specializeMarked_var]
    by_cases hi : i ∈ n
    · rw [specializeSlot, dite_eq_left hi, SupportMap.substitute_ofPoint, specializeSlot,
        dite_eq_left (show i ∈ m ∪ n from .inr hi)]
    · rw [specializeSlot, dite_eq_right hi, specializeMarked_var]
      simp [specializeSlot, hi]
  localize m hm n hn t h := by
    apply B.component_congr
    intro i hi
    have e : i ∈ m ↔ i ∈ n :=
      not_iff_not.mp (by simpa [hi] using Set.ext_iff.mp h i)
    rw [specializeMarked_var, specializeMarked_var]
    simp [specializeSlot, e]
  point := p
  fill_singleton i hi := (B.specializeMarked_var p α Set.Subset.rfl i).trans (dite_eq_left hi)

theorem strong_pointedDiagram : (B.pointedDiagram p).Strong := B.strong

end IndexedTensor

structure PointedMap (a : PointedDiagram α C) (b : PointedDiagram β C) where
  supportMap : SupportMap a.subsetDiagram b.subsetDiagram
  support_marked (n : Set J) (hn : n ⊆ β) : supportMap.support n ⊆ α
  fill_comm (n : Set J) (hn : n ⊆ β) :
    (a.fill _ (support_marked n hn)).comp supportMap = supportMap.comp (b.fill n hn)

namespace PointedMap
variable {a : PointedDiagram α C} {b : PointedDiagram β C} {c : PointedDiagram γ C}
  {d : PointedDiagram δ C}
  (f : PointedMap a b) (g : PointedMap b c)

abbrev support (t : Set J) := f.supportMap.support t

theorem ext {f g : PointedMap a b} (h : f.supportMap = g.supportMap) : f = g := by
  cases f; cases g; cases h; rfl

def op (j : J) : SupportedMap a.subsetDiagram (b.factor j) := f.supportMap.substitute (b.var j)

theorem point (j : J) (hj : j ∈ β) :
    a.fillMarked.substitute (f.op j) = SupportedMap.ofPoint _ (b.point j hj) := by
  have hj' := Set.singleton_subset_iff.mpr hj
  rw [← a.fill_of_support _ (f.support_marked {j} hj') (f.op j) Set.Subset.rfl]
  rw [op, ← SupportMap.comp_substitute, f.fill_comm _ hj', SupportMap.comp_substitute,
    b.fill_var_mem {j} hj' j rfl, SupportMap.substitute_ofPoint]

def id (a : PointedDiagram α C) : PointedMap a a where
  supportMap := .id _
  support_marked _ h := h
  fill_comm _ _ := by rw [SupportMap.comp_id,SupportMap.id_comp]; rfl

def comp : PointedMap a c where
  supportMap := f.supportMap.comp g.supportMap
  support_marked n hn := f.support_marked _ (g.support_marked n hn)
  fill_comm n hn := by
    rw [← SupportMap.assoc]
    change (((a.fill _ (f.support_marked _ (g.support_marked n hn))).comp f.supportMap).comp _) = _
    rw [f.fill_comm _ (g.support_marked n hn), SupportMap.assoc, g.fill_comm n hn, SupportMap.assoc]

theorem supportMap_id (a : PointedDiagram α C) : (id a).supportMap = .id _ := rfl

theorem supportMap_comp : (f.comp g).supportMap = f.supportMap.comp g.supportMap := rfl

theorem support_comp (t) : (f.comp g).support t = f.support (g.support t) := rfl

theorem op_id (a : PointedDiagram α C) (i) : (id a).op i = a.var i := SupportMap.id_substitute _

theorem op_comp (k) : (f.comp g).op k = f.supportMap.substitute (g.op k) :=
  f.supportMap.comp_substitute g.supportMap _

theorem id_comp : (id a).comp f = f := ext (SupportMap.id_comp _)

theorem comp_id : f.comp (id b) = f := ext (SupportMap.comp_id _)

theorem assoc (h : PointedMap c d) : (f.comp g).comp h = f.comp (g.comp h) :=
  ext (f.supportMap.assoc _ _)

theorem op_ext [Finite J] (hb : b.Strong) {f g : PointedMap a b}
    (h : ∀ j, f.op j = g.op j) : f = g :=
  ext ((b.indexedTensor hb).supportMap_ext h)

section Pack
variable [Finite J] (hb : b.Strong)
  (q : ∀ j : J, SupportedMap a.subsetDiagram (b.factor j)) (d : SupportedMap.DisjointSupports q)
  (l : ∀ j ∈ β, (q j).support ⊆ α)
  (p : ∀ j, ∀ hj : j ∈ β,
    a.fillMarked.substitute (q j) = SupportedMap.ofPoint _ (b.point j hj))

def pack : PointedMap a b where
  supportMap := (b.indexedTensor hb).supportMap q d
  support_marked n hn := by
    rw [SupportMap.support_eq]
    apply Set.iUnion₂_subset
    intro j hj
    have w := congrArg SupportedMap.support ((b.indexedTensor hb).supportMap_var q d j)
    exact w.le.trans (l _ (hn hj))
  fill_comm n hn := by
    let B := b.indexedTensor hb
    let f : SupportMap a.subsetDiagram b.subsetDiagram := B.supportMap q d
    have r (j : J) : f.substitute (b.var j) = q j := B.supportMap_var q d j
    apply B.supportMap_ext
    intro j
    change ((a.fill (f.support n) _).comp f).substitute (b.var j) =
      (f.comp (b.fill n hn)).substitute (b.var j)
    rw [SupportMap.comp_substitute, SupportMap.comp_substitute]
    by_cases hj : j ∈ n
    · rw [b.fill_var_mem n hn j hj, SupportMap.substitute_ofPoint, a.fill_of_support, r,
          p j (hn hj)]
      exact f.mono (Set.singleton_subset_iff.mpr hj)
    · rw [b.fill_var_notMem n hn j hj, a.fill_disj]
      exact f.disj (Set.disjoint_singleton_left.mpr hj)

theorem pack_op (j) : (pack hb q d l p).op j = q j :=
  (b.indexedTensor hb).supportMap_var q d j

theorem pack_support (t) : (pack hb q d l p).support t = ⋃ j ∈ t, (q j).support :=
  (b.indexedTensor hb).pack_support q d _

end Pack

section
variable {b c : PointedDiagram α C} (f : PointedMap a b) (g : PointedMap b c)

/-- `PointedMap` over the identity wiring. -/
def PreservesSupport : Prop := f.supportMap.PreservesSupport

theorem preservesSupport_id : (id a).PreservesSupport := fun _ => rfl

theorem PreservesSupport.comp {f : PointedMap a b} {g : PointedMap b c} (hf : f.PreservesSupport)
    (hg : g.PreservesSupport) :
    (f.comp g).PreservesSupport :=
  fun _ => (hf _).trans (hg _)

def singletonMap (hf : f.PreservesSupport) (i : I) : a.factor i ⟶ b.factor i :=
  (a.singletonIso i).inv ≫ f.supportMap.map (hf {i}) ≫ (b.singletonIso i).hom

theorem singletonMap_id (a : PointedDiagram α C) (i) :
    (id a).singletonMap preservesSupport_id i = 𝟙 _ := by
  unfold singletonMap
  dsimp only [supportMap_id]
  rw [SupportMap.map_id, Category.id_comp, Iso.inv_hom_id]

theorem singletonMap_comp (hf : f.PreservesSupport) (hg : g.PreservesSupport) (i) :
    (f.comp g).singletonMap (hf.comp hg) i = f.singletonMap hf i ≫ g.singletonMap hg i := by
  unfold singletonMap
  dsimp only [supportMap_comp]
  rw [SupportMap.map_comp _ _ (hf {i}) (hg {i})]
  simp

@[reassoc]
theorem singletonIso_singletonMap (hf : f.PreservesSupport) (i) :
    (a.singletonIso i).hom ≫ f.singletonMap hf i = f.supportMap.map (hf {i}) ≫
      (b.singletonIso i).hom := by
  rw [singletonMap, Iso.hom_inv_id_assoc]

theorem op_singletonMap (hf : f.PreservesSupport) (i) :
    f.op i = (a.var i).post (f.singletonMap hf i) := by
  apply SupportedMap.ext_eval
  intro F x
  rw [op, SupportMap.substitute_eval, SupportedMap.post_eval]
  change F.map (b.singletonIso i).hom _ = F.map _ (F.map (a.singletonIso i).hom (x.get {i}))
  rw [← LaxLabels.map_comp, singletonIso_singletonMap, LaxLabels.map_comp, SupportMap.map_eval]
  rfl

@[reassoc]
theorem point_singletonMap (hf : f.PreservesSupport) (i) (hi : i ∈ α) :
    a.point i hi ≫ f.singletonMap hf i = b.point i hi := by
  apply SupportedMap.ofPoint_injective a.subsetDiagram
  rw [← f.point i hi, f.op_singletonMap hf, SupportMap.substitute_post, a.fillMarked_var i hi,
      SupportedMap.post_ofPoint]

variable [Finite I]

theorem preservesSupport_ext (hb : b.Strong) {f g : PointedMap a b} (hf : f.PreservesSupport)
    (hg : g.PreservesSupport)
    (e : ∀ i, f.singletonMap hf i = g.singletonMap hg i) : f = g :=
  op_ext hb (fun i => by rw [f.op_singletonMap hf, g.op_singletonMap hg, e])

variable (hb : b.Strong) (m : ∀ i, a.factor i ⟶ b.factor i)
    (p : ∀ i, ∀ hi : i ∈ α, a.point i hi ≫ m i = b.point i hi)

def lift : PointedMap a b :=
  pack hb (fun i => (a.var i).post (m i))
    (fun _ _ n => Set.disjoint_singleton.mpr n)
    (fun _ hi => Set.singleton_subset_iff.mpr hi)
    (fun i
        hi => by rw [SupportMap.substitute_post, a.fillMarked_var i hi, SupportedMap.post_ofPoint, p])

theorem lift_op (i) : (lift hb m p).op i = (a.var i).post (m i) :=
  pack_op ..

theorem lift_preservesSupport : (lift hb m p).PreservesSupport := by
  intro t
  change (lift hb m p).support t = _
  rw [lift, pack_support]
  ext; simp [PointedDiagram.var_support]

theorem singletonMap_lift (i) :
    (lift hb m p).singletonMap (lift_preservesSupport hb m p) i = m i := by
  have h := ((lift hb m p).op_singletonMap (lift_preservesSupport hb m p) i).symm.trans
    (lift_op hb m p i)
  rw [← cancel_epi (a.singletonIso i).hom]
  simpa only [SupportedMap.post, PointedDiagram.var, SupportedMap.mk.injEq, true_and,
      heq_eq_eq] using h

end

theorem op_comp_preservesSupport {c : PointedDiagram β C} (g : PointedMap b c)
    (hg : g.PreservesSupport) (j) :
    (f.comp g).op j = (f.op j).post (g.singletonMap hg j) := by
  rw [op_comp, g.op_singletonMap hg, SupportMap.substitute_post]; rfl

theorem square_iff [Finite J] {c : PointedDiagram α C} {d : PointedDiagram β C} (hd : d.Strong)
    (f : PointedMap a b) (g : PointedMap c d)
    (l : PointedMap a c) (r : PointedMap b d) (hr : r.PreservesSupport) :
    f.comp r = l.comp g ↔
      ∀ j, (f.op j).post (r.singletonMap hr j) = l.supportMap.substitute (g.op j) := by
  simp only [← op_comp_preservesSupport f r hr, ← op_comp]
  exact ⟨fun h j => congrArg (·.op j) h, op_ext hd⟩

theorem lift_sub {b : PointedDiagram α C} [Finite I] (hb : b.Strong)
    (m : ∀ i, a.factor i ⟶ b.factor i) (p) (q : SupportedMap b.subsetDiagram X) :
    (lift hb m p).supportMap.substitute q =
      (b.indexedTensor hb).substitute (fun i => (a.var i).post (m i))
        (fun _ _ n => Set.disjoint_singleton.mpr n) q := rfl

end PointedMap

end

end OAI.CategoryTheory.DG
