import OAI.CategoryTheory.DG.PointedDiagram
import OAI.CategoryTheory.DG.SlotProjections

/-!
Marked arrows specify which constants to substitute. Their actions on subset diagrams are compatible
with change of base.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

universe w
open MonoidalCategory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {J : Type u'} [Category.{v'} J] {s : MarkedSlots J} {x y z : J}

section
variable (s : MarkedSlots J)

def MarkedSlots.Over (f : x ⟶ y)
    {a : PointedDiagram (s.mark x) C} {b : PointedDiagram (s.mark y) C} (G : PointedMap a b) :
      Prop :=
  ∀ t, G.support t = s.preimage f t

theorem MarkedSlots.over_iff {f : x ⟶ y}
    {a : PointedDiagram (s.mark x) C} {b : PointedDiagram (s.mark y) C} (G : PointedMap a b) :
    s.Over f G ↔ ∀ j, (G.op j).support = s.preimage f {j} := by
  refine ⟨fun h _ => h _, ?_⟩
  intro h t
  change ∀ j, G.supportMap.support {j} = _ at h
  unfold PointedMap.support
  rw [SupportMap.support_eq]
  ext i
  simp only [h, preimage, Set.mem_iUnion, Set.mem_ofPred, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, j', g, rfl⟩
    exact ⟨_, g, hj⟩
  · rintro ⟨j, g, hj⟩
    exact ⟨_, hj, j, g, rfl⟩

namespace MarkedSlots

theorem preimage_single (f : x ⟶ y) (i j) :
    i ∈ s.preimage f {j} ↔ s.hit f i j := by
  simp [preimage]

theorem preimage_marked (f : x ⟶ y) {t} (h : t ⊆ s.mark y) :
    s.preimage f t ⊆ s.mark x :=
  fun _ ⟨_, p, k⟩ => s.marked_preimage p (h k)

theorem preimage_disjoint (f : x ⟶ y) {t t'} (h : Disjoint t t') :
    Disjoint (s.preimage f t) (s.preimage f t') :=
  Set.disjoint_left.mpr fun _ ⟨_, p, k⟩ v =>
    Set.disjoint_left.mp h k ((s.preimage_hit p).mp v)

variable (f : x ⟶ y)
  {a : PointedDiagram (s.mark x) C} {b : PointedDiagram (s.mark y) C} (hb : b.Strong)
  (q : ∀ j, SupportedMap a.subsetDiagram (b.factor j))
  (w : ∀ j, (q j).support = s.preimage f {j})
  (p : ∀ j, ∀ hj : j ∈ s.mark y,
    a.fillMarked.substitute (q j) = SupportedMap.ofPoint _ (b.point j hj))

include w in
theorem apart_of_scope : SupportedMap.DisjointSupports q := by
  intro i j n
  rw [w, w]
  exact s.preimage_disjoint f (Set.disjoint_singleton.mpr n)

/-- Bundle single-letter operations. -/
def pack : PointedMap a b :=
  PointedMap.pack hb q
    (s.apart_of_scope f q w)
    (fun j hj => by
      rw [w]
      exact s.preimage_marked f (Set.singleton_subset_iff.mpr hj))
    p

theorem pack_op (j) : (s.pack f hb q w p).op j = q j := PointedMap.pack_op ..

theorem over_pack : s.Over f (s.pack f hb q w p) :=
  (s.over_iff _).mpr fun _ => by rw [pack_op, w]

end MarkedSlots

end

structure MarkedDiagram (s : MarkedSlots J) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] where
  pointedDiagram (x : J) : PointedDiagram (s.mark x) C
  map {x y : J} (f : x ⟶ y) : PointedMap (pointedDiagram x) (pointedDiagram y)
  over {x y : J} (f : x ⟶ y) : s.Over f (map f)
  map_id (x : J) : map (𝟙 x) = .id _
  map_comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    map (f ≫ g) = (map f).comp (map g)

namespace MarkedDiagram
variable (A B : MarkedDiagram s C)

def Strong : Prop := ∀ x, (A.pointedDiagram x).Strong

structure Hom where
  atPointedDiagram (x : J) : PointedMap (A.pointedDiagram x) (B.pointedDiagram x)
  straight (x : J) : (atPointedDiagram x).PreservesSupport
  natural {x y : J} (f : x ⟶ y) :
    (A.map f).comp (atPointedDiagram y) = (atPointedDiagram x).comp (B.map f)

variable {A B}

theorem Hom.ext {F G : Hom A B} (h : ∀ x, F.atPointedDiagram x = G.atPointedDiagram x) :
    F = G := by
  cases F; cases G; congr; exact funext h

instance : Category.{max v u'} (MarkedDiagram s C) where
  Hom := Hom
  id A := {
    atPointedDiagram := fun _ => .id _
    straight := fun _ => PointedMap.preservesSupport_id
    natural := fun _ => (PointedMap.comp_id _).trans (PointedMap.id_comp _).symm
  }
  comp F G := {
    atPointedDiagram := fun x => (F.atPointedDiagram x).comp (G.atPointedDiagram x)
    straight := fun x => (F.straight x).comp (G.straight x)
    natural := fun f => by
      rw [← PointedMap.assoc, F.natural, PointedMap.assoc, G.natural, PointedMap.assoc]
  }
  id_comp _ := Hom.ext (fun _ => PointedMap.id_comp _)
  comp_id _ := Hom.ext (fun _ => PointedMap.comp_id _)
  assoc _ _ _ := Hom.ext (fun _ => PointedMap.assoc ..)

def Hom.singleton (F : A ⟶ B) (x : J) (i : s.Cell x) :
    (A.pointedDiagram x).factor i ⟶ (B.pointedDiagram x).factor i :=
  (F.atPointedDiagram x).singletonMap (F.straight x) i

theorem singleton_id (A : MarkedDiagram s C) (x) (i) :
    (𝟙 A : A ⟶ A).singleton x i = 𝟙 _ :=
  PointedMap.singletonMap_id ..

theorem singleton_comp {D : MarkedDiagram s C} (F : A ⟶ B) (G : B ⟶ D) (x) (i) :
    (F ≫ G).singleton x i = F.singleton x i ≫ G.singleton x i :=
  PointedMap.singletonMap_comp ..

theorem Hom.singleton_ext (hB : B.Strong) {F G : A ⟶ B}
    (e : ∀ x i, F.singleton x i = G.singleton x i) : F = G :=
  Hom.ext (fun x => PointedMap.preservesSupport_ext (hB x) (F.straight x) (G.straight x) (e x))

section
variable (hB : B.Strong) (m : ∀ x i, (A.pointedDiagram x).factor i ⟶ (B.pointedDiagram x).factor i)

/-- Test letter maps for naturality. -/
structure Compatible : Prop where
  point (x : J) (i) (hi : i ∈ s.mark x) :
    (A.pointedDiagram x).point i hi ≫ m x i = (B.pointedDiagram x).point i hi
  op {x y : J} (f : x ⟶ y) (j) :
    ((A.map f).op j).post (m y j) =
      ((B.pointedDiagram x).indexedTensor (hB x)).substitute (fun i => ((A.pointedDiagram x).var i).post (m x i))
        (fun _ _ n => Set.disjoint_singleton.mpr n) ((B.map f).op j)

/-- Build map into strong target. -/
def lift (h : Compatible hB m) : A ⟶ B where
  atPointedDiagram x := PointedMap.lift (hB x) _ (h.point x)
  straight x := PointedMap.lift_preservesSupport (hB x) _ (h.point x)
  natural {x y} f := (PointedMap.square_iff (hB y) _ _ _ _
    (PointedMap.lift_preservesSupport (hB y) _ (h.point y))).mpr (by
    intro j
    rw [PointedMap.singletonMap_lift, PointedMap.lift_sub]
    exact h.op f j)

theorem lift_singleton (h : Compatible hB m) (x i) :
    (lift hB m h).singleton x i = m x i :=
  PointedMap.singletonMap_lift (hB x) _ (h.point x) _

theorem Hom.compatible (F : A ⟶ B) : Compatible hB F.singleton := by
  have p (x : J) := (F.atPointedDiagram x).point_singletonMap (F.straight x)
  refine ⟨p, ?_⟩
  intro x y f j
  have e := ((PointedMap.square_iff (hB y) _ _ _ _ (F.straight y)).mp (F.natural f)) j
  have t : F.atPointedDiagram x = PointedMap.lift (hB x) (F.singleton x) (p x) :=
    PointedMap.preservesSupport_ext (hB x) (F.straight x) (PointedMap.lift_preservesSupport (hB x) _ (p x))
      (fun i => (PointedMap.singletonMap_lift (hB x) _ (p x) i).symm)
  rw [t, PointedMap.lift_sub] at e
  exact e

end

section
variable (k : ∀ x, PointedDiagram (s.mark x) C) (hk : ∀ x, (k x).Strong)
  (q : ∀ {x y}, (x ⟶ y) → ∀ j, SupportedMap (k x).subsetDiagram ((k y).factor j))

structure Coherent : Prop where
  scope {x y : J} (f : x ⟶ y) (j) : (q f j).support = s.preimage f {j}
  point {x y : J} (f : x ⟶ y) (j) (hj : j ∈ s.mark y) :
    (k x).fillMarked.substitute (q f j) = SupportedMap.ofPoint _ ((k y).point j hj)
  id (x : J) (i) : q (𝟙 x) i = (k x).var i
  comp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) (i) (d) :
    q (f ≫ g) i = ((k y).indexedTensor (hk y)).substitute (q f) d (q g i)

def buildStrong (h : Coherent k hk q) : MarkedDiagram s C where
  pointedDiagram := k
  map f := s.pack f (hk _) _ (h.scope f) (h.point f)
  over f := s.over_pack _ _ _ (h.scope f) (h.point f)
  map_id x := PointedMap.op_ext (hk x) (fun i => by rw [PointedMap.op_id, MarkedSlots.pack_op, h.id])
  map_comp {x y z} f g := PointedMap.op_ext (hk z) (fun i => by
    rw [PointedMap.op_comp, MarkedSlots.pack_op, MarkedSlots.pack_op]
    exact h.comp f g i (s.apart_of_scope f (q f) (h.scope f)))

theorem buildStrong_op (h : Coherent k hk q) (f : x ⟶ y) (j) :
    ((buildStrong k hk q h).map f).op j = q f j :=
  s.pack_op f _ _ (h.scope f) (h.point f) j

end

universe v'' u''
variable {K : Type u''} [Category.{v''} K]

def pull (A : MarkedDiagram s C) (p : K ⥤ J) : MarkedDiagram (s.pull p) C where
  pointedDiagram x := A.pointedDiagram (p.obj x)
  map f := A.map (p.map f)
  over f := A.over (p.map f)
  map_id _ := by rw [p.map_id]; exact A.map_id _
  map_comp _ _ := by rw [p.map_comp]; exact A.map_comp ..

def pullFunctor (p : K ⥤ J) : MarkedDiagram s C ⥤ MarkedDiagram (s.pull p) C where
  obj A := A.pull p
  map F := {
    atPointedDiagram := fun x => F.atPointedDiagram (p.obj x)
    straight := fun _ => F.straight _
    natural := fun _ => F.natural _
  }
  map_id _ := rfl
  map_comp _ _ := rfl

end MarkedDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

universe w
open MonoidalCategory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {J : Type u'} [Category.{v'} J] {s : MarkedSlots J} {x y z : J}

namespace MarkedSlots
variable (s)

theorem preimage_empty (f : x ⟶ y) : s.preimage f ∅ = ∅ := by simp [preimage]

theorem preimage_union (f : x ⟶ y) (a b) :
    s.preimage f (a ∪ b) = s.preimage f a ∪ s.preimage f b := by
  ext i
  simp [preimage, and_or_left, exists_or]

theorem preimage_sdiff (f : x ⟶ y) (a b) :
    s.preimage f (a \ b) = s.preimage f a \ s.preimage f b := by
  ext i
  constructor
  · rintro ⟨j, h, j₁, j₂⟩
    exact ⟨⟨_, h, j₁⟩, fun k => j₂ ((s.preimage_hit h).mp k)⟩
  · rintro ⟨⟨j, h, j₁⟩, n⟩
    exact ⟨j, h, j₁, fun k => n ((s.preimage_hit h).mpr k)⟩

abbrev slotActiveCat (x : J) (a : Set (s.Cell x)) : ActiveCat (SlotSubset s) := ⟨⟨x, a⟩⟩

end MarkedSlots

structure MarkedArrow (s : MarkedSlots J) (x y : J) where
  base : x ⟶ y
  omitted : Set (s.Cell x)
  marked : omitted ⊆ s.mark x

namespace MarkedArrow
variable (f : MarkedArrow s x y) (g : MarkedArrow s y z)

theorem ext {f g : MarkedArrow s x y} (h : f.base = g.base) (k : f.omitted = g.omitted) :
    f = g := by
  cases f; cases g; cases h; cases k; rfl

def full (s : MarkedSlots J) (h : x ⟶ y) : MarkedArrow s x y := ⟨h,∅, Set.empty_subset _⟩

def omitMarked (s : MarkedSlots J) (x : J) (m) (hm : m ⊆ s.mark x) :
    MarkedArrow s x x := ⟨𝟙 _, m, hm⟩

def comp : MarkedArrow s x z where
  base := f.base ≫ g.base
  omitted := f.omitted ∪ s.preimage f.base g.omitted
  marked := Set.union_subset f.marked (s.preimage_marked _ g.marked)

def scope (b : Set (s.Cell y)) := s.preimage f.base b \ f.omitted

theorem scope_empty : f.scope ∅ = ∅ := by simp [scope, MarkedSlots.preimage_empty]

theorem disjointUnion {t a b} (p : DisjointUnion t a b) :
    DisjointUnion (f.scope t) (f.scope a) (f.scope b) where
  disj := (s.preimage_disjoint _ p.disj).mono Set.sdiff_subset Set.sdiff_subset
  union_eq := by rw [← p.union_eq]; simp only [scope,s.preimage_union,Set.union_sdiff_distrib]

theorem full_scope (h : x ⟶ y) (b) : (full s h).scope b = s.preimage h b := Set.sdiff_empty

theorem omitMarked_scope (x : J) (m hm b) : (omitMarked s x m hm).scope b = b \ m := by
  change s.preimage (𝟙 x) b \ m = _
  rw [s.preimage_id]

theorem comp_scope (c) : (f.comp g).scope c = f.scope (g.scope c) := by
  simp only [scope, comp, s.preimage_comp, s.preimage_sdiff]
  rw [Set.union_comm f.omitted, Set.sdiff_sdiff]

theorem full_comp (h : x ⟶ y) (k : y ⟶ z) :
    (full s h).comp (full s k) = full s (h ≫ k) :=
  ext rfl (by simp only [full, comp, s.preimage_empty, Set.union_empty])

theorem omitMarked_union (x : J) (m hm n hn) :
    (omitMarked s x m hm).comp (omitMarked s x n hn) =
      omitMarked s x (m ∪ n) (Set.union_subset hm hn) :=
  ext (id_comp _) (by simp only [omitMarked, comp, s.preimage_id])

theorem exchange (h : x ⟶ y) (n hn) :
    (omitMarked s x (s.preimage h n) (s.preimage_marked _ hn)).comp (full s h) =
      (full s h).comp (omitMarked s y n hn) :=
  ext ((id_comp _).trans (comp_id _).symm)
    (by simp only [omitMarked, comp, full, s.preimage_empty, Set.union_empty, Set.empty_union])

theorem factor :
    (omitMarked s x f.omitted f.marked).comp (full s f.base) = f :=
  ext (id_comp _) (by simp only [omitMarked, comp, full, s.preimage_empty, Set.union_empty])

def activeMap {a b} (e : f.scope b = a) : s.slotActiveCat x a ⟶ s.slotActiveCat y b :=
  SlotSubset.active f.base
    (by subst a; exact Set.sdiff_subset)
    (by
      subst a
      intro i hi
      by_cases h : i ∈ f.omitted
      · exact .inr (f.marked h)
      · exact .inl ⟨hi, h⟩)

variable {X Y : ActiveCat (SlotSubset s)}

def canonical (h : X ⟶ Y) : MarkedArrow s X.underlying.base Y.underlying.base :=
  ⟨h.underlying.base, s.preimage h.underlying.base Y.underlying.subset \ X.underlying.subset,
      fun _ hi =>
    (SlotSubset.activeCat_markedCompl h hi.1).resolve_left hi.2⟩

theorem canonical_scope (h : X ⟶ Y) :
    (canonical h).scope Y.underlying.subset = X.underlying.subset := by
  unfold scope canonical
  dsimp only
  rw [Set.sdiff_sdiff_right_self]
  exact Set.inter_eq_self_of_subset_right (SlotSubset.activeCat_domainSubset h)

theorem canonical_activeMap (h : X ⟶ Y) :
    (canonical h).activeMap (canonical_scope h) = h := SlotSubset.activeCat_ext rfl

theorem square_iff {a a' : Set (s.Cell x)} {b b' : Set (s.Cell y)}
    (e : f.scope b = a)
    (h : s.slotActiveCat x a' ⟶ s.slotActiveCat y b') (p : a' ⊆ a) (q : b' ⊆ b) :
    (f.activeMap e).underlying ≫ SlotSubset.proj _ b' q = SlotSubset.proj _ a' p ≫ h.underlying ↔
      f.scope b' = a' ∧ f.base = h.underlying.base := by
  have r :
      (SlotSubset.proj (s.slotActiveCat x a).underlying a' p ≫ h.underlying).domain = a' :=
    (SlotSubset.proj_comp_domain ..).trans ((SlotSubset.active_iff _).mp h.active)
  have l : ((f.activeMap e).underlying ≫ SlotSubset.proj _ b' q).domain = f.scope b' := by
    change a ∩ s.preimage f.base b' = f.scope b'
    rw [← e]
    ext
    exact ⟨fun ⟨⟨_, n⟩, h'⟩ => ⟨h', n⟩, fun ⟨h', n⟩ => ⟨⟨s.preimage_mono _ q h', n⟩, h'⟩⟩
  have k : ((f.activeMap e).underlying ≫ SlotSubset.proj _ b' q).base = f.base := comp_id _
  rw [SlotSubset.Hom.ext_iff, r, l, k, SlotSubset.proj_comp_base, and_comm]

end MarkedArrow

namespace MarkedDiagram
variable (A : MarkedDiagram s C)

def send (f : MarkedArrow s x y) :
    SupportMap (A.pointedDiagram x).subsetDiagram (A.pointedDiagram y).subsetDiagram :=
  ((A.pointedDiagram x).fill f.omitted f.marked).comp (A.map f.base).supportMap

theorem send_scope (f : MarkedArrow s x y) (b) : (A.send f).support b = f.scope b := by
  rw [send, SupportMap.support_comp, PointedDiagram.support_fill]
  exact congrArg (· \ f.omitted) (A.over f.base b)

theorem send_full (f : x ⟶ y) : A.send (MarkedArrow.full s f) = (A.map f).supportMap := by
  simp only [send, MarkedArrow.full, PointedDiagram.fill_empty, SupportMap.id_comp]

theorem send_omitMarked (x : J) (m hm) :
    A.send (MarkedArrow.omitMarked s x m hm) = (A.pointedDiagram x).fill m hm := by
  simp only [send, MarkedArrow.omitMarked, A.map_id, PointedMap.supportMap_id, SupportMap.comp_id]

private theorem respectsMarking_map (f : x ⟶ y) (n hn) :
    ((A.pointedDiagram x).fill (s.preimage f n) (s.preimage_marked f hn)).comp
      (A.map f).supportMap =
      (A.map f).supportMap.comp ((A.pointedDiagram y).fill n hn) := by
  rw [← (A.map f).fill_comm n hn]
  congr 2
  exact (A.over f n).symm

theorem send_comp (f : MarkedArrow s x y) (g : MarkedArrow s y z) :
    A.send (f.comp g) = (A.send f).comp (A.send g) := by
  unfold send
  dsimp only [MarkedArrow.comp]
  rw [← PointedDiagram.fill_union _ _ f.marked _ (s.preimage_marked _ g.marked),
    A.map_comp, PointedMap.supportMap_comp, SupportMap.assoc, ← SupportMap.assoc _ (A.map f.base).supportMap,
    respectsMarking_map _ f.base _ g.marked]
  simp only [SupportMap.assoc]

theorem send_local {f g : MarkedArrow s x y} (h : f.base = g.base) {b}
    (e : f.scope b = g.scope b) :
    (A.send f).component b = (A.send g).component b := by
  obtain ⟨f, m, hm⟩ := f
  obtain ⟨g, n, hn⟩ := g
  cases h
  refine (A.pointedDiagram x).fill_local m hm n hn ((A.map f).supportMap.component b) ?_
  change (A.map f).support b \ m = (A.map f).support b \ n
  rw [A.over f b]
  exact e

theorem Hom.send_comm {A B : MarkedDiagram s C} (F : A ⟶ B) (f : MarkedArrow s x y) :
    (A.send f).comp (F.atPointedDiagram y).supportMap =
      (F.atPointedDiagram x).supportMap.comp (B.send f) := by
  have r :
      ((A.pointedDiagram x).fill f.omitted f.marked).comp (F.atPointedDiagram x).supportMap =
        (F.atPointedDiagram x).supportMap.comp ((B.pointedDiagram x).fill f.omitted f.marked) := by
    rw [← (F.atPointedDiagram x).fill_comm]
    congr 2
    exact (F.straight x f.omitted).symm
  unfold send
  rw [SupportMap.assoc, show (A.map f.base).supportMap.comp _ = _ from
    congrArg PointedMap.supportMap (F.natural f.base), PointedMap.supportMap_comp, ← SupportMap.assoc, r, SupportMap.assoc]

variable {X Y : ActiveCat (SlotSubset s)}

def activeCatMap (h : X ⟶ Y) :
    (A.pointedDiagram X.underlying.base).subsetDiagram.obj X.underlying.subset ⟶
      (A.pointedDiagram Y.underlying.base).subsetDiagram.obj Y.underlying.subset :=
  (A.send (MarkedArrow.canonical h)).map ((A.send_scope ..).trans (MarkedArrow.canonical_scope h))

theorem activeCatMap_of_markedArrow (h : X ⟶ Y)
    (f : MarkedArrow s X.underlying.base Y.underlying.base)
    (p : f.base = h.underlying.base) (e : f.scope Y.underlying.subset = X.underlying.subset) :
    A.activeCatMap h = (A.send f).map ((A.send_scope ..).trans e) :=
  (SupportMap.map_eq_iff ..).mpr (A.send_local p.symm ((MarkedArrow.canonical_scope h).trans
        e.symm))

theorem activeCatMap_arr (f : MarkedArrow s x y) {a b} (e : f.scope b = a) :
    A.activeCatMap (f.activeMap e) = (A.send f).map ((A.send_scope ..).trans e) :=
  A.activeCatMap_of_markedArrow (f.activeMap e) f rfl e

theorem activeCatMap_id (X : ActiveCat (SlotSubset s)) : A.activeCatMap (𝟙 X) = 𝟙 _ := by
  rw [A.activeCatMap_of_markedArrow _ (MarkedArrow.full s (𝟙 _)) rfl
    ((MarkedArrow.full_scope ..).trans (s.preimage_id _))]
  simp only [send_full, map_id, PointedMap.supportMap_id, SupportMap.map_id]

theorem activeCatMap_comp {Z : ActiveCat (SlotSubset s)} (h : X ⟶ Y) (k : Y ⟶ Z) :
    A.activeCatMap (h ≫ k) = A.activeCatMap h ≫ A.activeCatMap k := by
  have e :
      ((MarkedArrow.canonical h).comp (MarkedArrow.canonical k)).scope Z.underlying.subset =
        X.underlying.subset := by
    rw [MarkedArrow.comp_scope, MarkedArrow.canonical_scope, MarkedArrow.canonical_scope]
  rw [A.activeCatMap_of_markedArrow _ _ rfl e]
  simp only [send_comp]
  exact SupportMap.map_comp _ _
    ((A.send_scope ..).trans (MarkedArrow.canonical_scope h))
    ((A.send_scope ..).trans (MarkedArrow.canonical_scope k)) _

theorem activeCatMap_unit (h : s.slotActiveCat x ∅ ⟶ s.slotActiveCat y ∅) :
    A.activeCatMap h ≫ (A.pointedDiagram y).subsetDiagram.unit.hom =
      (A.pointedDiagram x).subsetDiagram.unit.hom :=
  SupportMap.map_unit _

theorem activeCatMap_apart {a a₁ a₂ : Set (s.Cell x)} {b b₁ b₂ : Set (s.Cell y)}
    (p : DisjointUnion a a₁ a₂) (q : DisjointUnion b b₁ b₂)
    (h : s.slotActiveCat x a ⟶ s.slotActiveCat y b)
    (l : s.slotActiveCat x a₁ ⟶ s.slotActiveCat y b₁)
    (r : s.slotActiveCat x a₂ ⟶ s.slotActiveCat y b₂)
    (hl : h.underlying ≫ SlotSubset.proj _ _ q.left_sub = SlotSubset.proj _ _ p.left_sub ≫
        l.underlying)
    (hr : h.underlying ≫ SlotSubset.proj _ _ q.right_sub = SlotSubset.proj _ _ p.right_sub ≫
        r.underlying) :
    A.activeCatMap h ≫ (A.pointedDiagram y).subsetDiagram.decompose q =
      (A.pointedDiagram x).subsetDiagram.decompose p ≫ (A.activeCatMap l ⊗ₘ A.activeCatMap r) := by
  let f : MarkedArrow s x y := MarkedArrow.canonical h
  have e : f.scope b = a := MarkedArrow.canonical_scope h
  have k : f.activeMap e = h := MarkedArrow.canonical_activeMap h
  rw [← k, f.square_iff] at hl hr
  rw [A.activeCatMap_of_markedArrow h f rfl e, A.activeCatMap_of_markedArrow l f hl.2 hl.1,
    A.activeCatMap_of_markedArrow r f hr.2 hr.1]
  exact SupportMap.map_decompose ..

def Hom.subsetDiagram {A B : MarkedDiagram s C} (F : A ⟶ B) (x : J) :
    (A.pointedDiagram x).subsetDiagram ⟶ (B.pointedDiagram x).subsetDiagram :=
  (F.atPointedDiagram x).supportMap.hom (F.straight x)

theorem Hom.activeCatMap_comm {A B : MarkedDiagram s C} (F : A ⟶ B) (h : X ⟶ Y) :
    A.activeCatMap h ≫ (F.subsetDiagram Y.underlying.base).app Y.underlying.subset =
      (F.subsetDiagram X.underlying.base).app X.underlying.subset ≫ B.activeCatMap h := by
  apply SubsetDiagram.ext_eval
  intro P a
  unfold activeCatMap subsetDiagram
  dsimp only [SupportMap.hom]
  rw [LaxLabels.map_comp, LaxLabels.map_comp, SupportMap.map_eval, SupportMap.map_eval,
      SupportMap.map_eval, SupportMap.map_eval,
      ← SupportMap.comp_act, ← SupportMap.comp_act, F.send_comm]

theorem Hom.subsetDiagram_id (x : J) : (𝟙 A : A ⟶ A).subsetDiagram x = 𝟙 _ := by
  apply SubsetDiagram.Hom.ext
  funext
  exact SupportMap.map_id _

theorem Hom.subsetDiagram_comp {A B D : MarkedDiagram s C} (F : A ⟶ B) (G : B ⟶ D) (x : J) :
    (F ≫ G).subsetDiagram x = F.subsetDiagram x ≫ G.subsetDiagram x := by
  apply SubsetDiagram.Hom.ext
  funext t
  exact SupportMap.map_comp _ _ (F.straight x t) (G.straight x t)
    ((F.straight x).comp (G.straight x) t)

end MarkedDiagram

end

end OAI.CategoryTheory.DG
