import OAI.CategoryTheory.DG.Multimap
import OAI.CategoryTheory.DG.SubsetProbe

/-!
A section labels every arrow out of a context compatibly with active maps, units and splits. For
strong diagrams it is determined by independent choices at single slots.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

universe w v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {J : Type u'} [Category.{v'} J] [HasProjections J]
variable {K : Type u''} [Category.{v''} K] [HasProjections K]
variable {x y z : J} {X X' : SplitDiagram J C} {F : LaxLabels.{w} C}

structure SectionLabels (X : SplitDiagram J C) (F : LaxLabels.{w} C) (x : J) where
  get {y : J} (f : x ⟶ y) : F.obj (X.obj y)
  active {y z : J} (f : x ⟶ y) {g : y ⟶ z} (h : Active g) :
    F.map (X.map h) (get f) = get (f ≫ g)
  unit {y : J} (f : x ⟶ y) (e : IsEmpty (Slot y)) :
    F.map (X.unit e).hom (get f) = F.unit
  split {y a b : J} (f : x ⟶ y) {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q) :
    F.map (X.split c) (get f) = F.pair (get (f ≫ p)) (get (f ≫ q))

namespace SectionLabels

lemma ext {b b' : SectionLabels X F x}
    (e : ∀ {y} (f : x ⟶ y), b.get f = b'.get f) : b = b' := by
  cases b; cases b'; congr; exact funext (fun _ => funext (e ·))

/-- Value at the root. -/
def value (b : SectionLabels X F x) : F.obj (X.obj x) := b.get (𝟙 _)

def push (b : SectionLabels X F x) (f : x ⟶ y) : SectionLabels X F y where
  get g := b.get (f ≫ g)
  active g _ h := by rw [b.active, assoc]
  unit _ _ := b.unit ..
  split g _ _ c := by rw [b.split, assoc, assoc]

lemma push_get (b : SectionLabels X F x) (f : x ⟶ y) (g : y ⟶ z) :
    (b.push f).get g = b.get (f ≫ g) := rfl

lemma push_value (b : SectionLabels X F x) (f : x ⟶ y) :
    (b.push f).value = b.get f := by rw [value, push_get, comp_id]

lemma active_value (b : SectionLabels X F x) {f : x ⟶ y} (h : Active f) :
    F.map (X.map h) b.value = b.get f := by rw [value, b.active, id_comp]

/-- Action of `SplitDiagram` maps. -/
def post (b : SectionLabels X F x) (m : X ⟶ X') : SectionLabels X' F x where
  get {y} f := F.map (m.app y) (b.get f)
  active f _ h := by rw [← F.map_comp, ← m.natural, F.map_comp, b.active]
  unit f e := by rw [← F.map_comp, m.unit, b.unit]
  split f _ _ c := by rw [← F.map_comp, m.split, F.map_comp, b.split, F.map_tensor]

lemma post_get (b : SectionLabels X F x) (m : X ⟶ X') (f : x ⟶ y) :
    (b.post m).get f = F.map (m.app y) (b.get f) := rfl

variable {R : J ⥤ K} {Y : SplitDiagram K C}

def restrict (h : PreservesCuts R) (b : SectionLabels Y F (R.obj x)) :
    SectionLabels (h.pullObj Y) F x where
  get f := b.get (R.map f)
  active f _ k := by simpa using! b.active (R.map f) (h.active k)
  unit f e := b.unit ..
  split f _ _ c := by simpa using! b.split (R.map f) (h.cuts c)

lemma restrict_get (h : PreservesCuts R) (b : SectionLabels Y F (R.obj x)) (f : x ⟶ y) :
    (b.restrict h).get f = b.get (R.map f) := rfl

end SectionLabels

namespace SectionLabels

lemma ext_projects {b b' : SectionLabels X F x}
    (e : ∀ {y} (p : x ⟶ y), Projects p → b.get p = b'.get p) : b = b' := by
  apply ext
  intro y f
  obtain ⟨z, p, a, h, k, rfl⟩ := HasProjections.factor f
  rw [← b.active p k, ← b'.active p k, e p h]

/-- Restricted data on projections. -/
structure ProjectionData (X : SplitDiagram J C) (F : LaxLabels.{w} C) (x : J) where
  get {y : J} (f : x ⟶ y) (h : Projects f) : F.obj (X.obj y)
  unit {y : J} (f : x ⟶ y) (h : Projects f) (e : IsEmpty (Slot y)) :
    F.map (X.unit e).hom (get f h) = F.unit
  split {y a b : J} (f : x ⟶ y) (h : Projects f)
    {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q) :
    F.map (X.split c) (get f h) =
      F.pair (get _ (proj_comp h c.fst)) (get _ (proj_comp h c.snd))

namespace ProjectionData

variable (s : ProjectionData X F x)

private lemma exists_val (f : x ⟶ y) :
    ∃ v, ∀ {z : J} (p : x ⟶ z) (a : z ⟶ y) (h : Projects p) (k : Active a),
      p ≫ a = f → v = F.map (X.map k) (s.get p h) := by
  obtain ⟨z, p, a, h, k, rfl⟩ := HasProjections.factor f
  refine ⟨F.map (X.map k) (s.get p h), ?_⟩
  intro z' p' a' h' k' e
  obtain ⟨rfl, d⟩ := HasProjections.proj_unique h h'
    (by rw [← k.live_comp p, ← e, k'.live_comp])
  have : p = p' := by simpa using d
  clear d
  subst p'
  have := HasProjections.proj_epi h
  cases (cancel_epi p).mp e
  rfl

private def val (f : x ⟶ y) : F.obj (X.obj y) :=
  (s.exists_val f).choose

private lemma val_factor (p : x ⟶ z) (a : z ⟶ y) (h : Projects p) (k : Active a) :
    s.val (p ≫ a) = F.map (X.map k) (s.get p h) :=
  (s.exists_val _).choose_spec p a h k rfl

/-- Extend to all arrows. -/
def extend : SectionLabels X F x where
  get := s.val
  active {y b} f {g} l := by
    obtain ⟨z, p, a, h, k, rfl⟩ := HasProjections.factor f
    rw [s.val_factor p a h k, assoc, s.val_factor p _ h (k.comp l), X.map_comp, F.map_comp]
  unit f e := by
    obtain ⟨z, p, a, h, k, rfl⟩ := HasProjections.factor f
    rw [s.val_factor p a h k, ← F.map_comp, X.unit_natural k (k.isEmpty e), s.unit]
  split {y t u} f {p q} c := by
    obtain ⟨z, r, a, h, k, rfl⟩ := HasProjections.factor f
    obtain ⟨t', p', b, hp, l, e⟩ := HasProjections.factor (a ≫ p)
    obtain ⟨u', q', d, hq, m, e'⟩ := HasProjections.factor (a ≫ q)
    have c' : Cuts p' q' := ⟨hp, hq, by
      rw [← l.live_comp, e, ← m.live_comp, e']
      exact k.comp_live_compl c.compl⟩
    rw [s.val_factor r a h k, ← F.map_comp, X.natural c' c k l m e.symm e'.symm,
      F.map_comp, s.split, F.map_tensor, ← s.val_factor, ← s.val_factor]
    simp only [assoc, e, e']

lemma extend_get (f : x ⟶ y) (h : Projects f) :
    s.extend.get f = s.get f h := by
  simpa [extend] using s.val_factor f _ h (Active.id y)

end ProjectionData
end SectionLabels

variable {I : Type} [Finite I] (P : SubsetProbe I J)

namespace SubsetProbe

abbrev outTo (s : Set I) : P.root ⟶ P.obj s := P.proj (Set.subset_univ _)

private def localVal (a : F.Input (P.subsetDiagram X)) {y : J}
    (p : P.root ⟶ y) (h : Projects p) : F.obj (X.obj y) :=
  P.projInduction (motive := fun {z} _ _ => F.obj (X.obj z)) (fun {s} _ => a.get s) p h

private lemma localVal_proj (a : F.Input (P.subsetDiagram X)) (s : Set I) :
    P.localVal a (P.outTo s) (P.good _) = a.get s := P.projInduction_proj ..

private def projectionLabels (a : F.Input (P.subsetDiagram X)) :
    SectionLabels.ProjectionData X F P.root where
  get := P.localVal a
  unit := by
    refine @SubsetProbe.projInduction _ _ _ _ _ P _ _ ?_
    intro s h e
    have : s = ∅ :=
      (Set.ncard_eq_zero (s := s)).mp ((P.arity_obj s).symm.trans (arity_eq_zero.mpr e))
    subst s
    rw [localVal_proj]
    exact a.unit
  split := by
    intro y t u f hf
    revert t u
    revert y f hf
    refine @SubsetProbe.projInduction _ _ _ _ _ P _ _ ?_
    intro s h
    refine @SubsetProbe.cutCases _ _ _ _ _ P _ _ ?_
    intro t u d
    simp only [SubsetProbe.proj_comp]
    rw [localVal_proj, localVal_proj, localVal_proj, ← apart]
    exact a.decompose d

def restrictLabels (b : SectionLabels X F P.root) : F.Input (P.subsetDiagram X) where
  get s := b.get (P.outTo s)
  unit := b.unit _ P.blank
  decompose d := by rw [apart, b.split]; simp [outTo, SubsetProbe.proj_comp]

lemma restrictLabels_bijective : Function.Bijective (P.restrictLabels (X := X) (F := F)) := by
  constructor
  · intro b b' e
    apply SectionLabels.ext_projects
    refine @SubsetProbe.projInduction _ _ _ _ _ P _ _ ?_
    intro s h
    exact congrArg (fun z => z.get s) e
  · intro a
    refine ⟨(P.projectionLabels a).extend, LaxLabels.Input.ext fun s => ?_⟩
    exact (SectionLabels.ProjectionData.extend_get _ _ (P.good _)).trans (P.localVal_proj a s)

lemma restrictLabels_full (b : SectionLabels X F P.root) :
    (P.restrictLabels b).get Set.univ = b.value :=
  congrArg b.get (P.proj_id _)

end SubsetProbe

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

universe w v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {J : Type u'} [Category.{v'} J] [HasProjections J]
variable {K : Type u''} [Category.{v''} K] [HasProjections K]
variable {x y z : J} {X X' : SplitDiagram J C} {F : LaxLabels.{w} C}

variable {I : Type} {d : I → J} {p : ∀ i, x ⟶ d i}

def SplitDiagram.Strong (X : SplitDiagram J C) : Prop :=
  ∀ ⦃x a b : J⦄ {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q), IsIso (X.split c)

lemma SplitDiagram.Strong.pull {R : J ⥤ K} {Y : SplitDiagram K C} (s : Y.Strong)
    (t : PreservesCuts R) :
    (t.pullObj Y).Strong :=
  fun _ _ _ _ _ c => s (t.cuts c)

/-- Enumeration of the atomic projections. -/
def SlotProjections (p : ∀ i, x ⟶ d i) : Prop :=
  ∃ e : I ≃ Slot x, ∀ i, Projects (p i) ∧ live (p i) = {e i}

namespace SlotProjections

section

variable {L : Type} [Finite L] (P : SubsetProbe L J) {p : ∀ i, P.root ⟶ d i}

private def slotEquiv : L ≃ Slot P.root where
  toFun i := P.slot _ ⟨i, trivial⟩
  invFun j := ((P.slot _).symm j).1
  left_inv _ := by simp
  right_inv _ := by simp

private lemma singleton_live (i : L) :
    live (P.outTo {i}) = {slotEquiv P i} := by
  ext j
  obtain ⟨k, rfl⟩ := (slotEquiv P).surjective j
  rw [Set.mem_singleton_iff, (slotEquiv P).injective.eq_iff]
  exact P.proj_live (Set.subset_univ {i}) ⟨k, trivial⟩

lemma subsetProbe : SlotProjections (fun i => P.outTo {i}) :=
  ⟨slotEquiv P, fun i => ⟨P.good _, singleton_live P i⟩⟩

private lemma exists_reindex (hp : SlotProjections p) :
    ∃ (e : L ≃ I) (E : ∀ i, P.obj {i} = d (e i)),
      ∀ i, P.outTo {i} ≫ eqToHom (E i) = p (e i) := by
  obtain ⟨a, h⟩ := hp
  let e := (slotEquiv P).trans a.symm
  have same i : live (P.outTo {i}) = live (p (e i)) := by
    rw [singleton_live, (h (e i)).2]
    simp [e]
  choose E g using fun i => HasProjections.proj_unique (P.good _) (h (e i)).1 (same i)
  exact ⟨e, E, g⟩

variable (s : X.Strong) (e : L ≃ I) (E : ∀ i, P.obj {i} = d (e i))

private def productFamily : IndexedTensor (fun i => X.obj (d (e i))) where
  diagram := P.subsetDiagram X
  strong := by
    intro x a b g
    rw [P.apart]
    exact s _
  singletonIso i := eqToIso (congrArg X.obj (E i))

variable (G : ∀ i, P.outTo {i} ≫ eqToHom (E i) = p (e i))
include G

private lemma productFamily_var (b : SectionLabels X F P.root) (i : L) :
    ((productFamily P s e E).var i).eval (P.restrictLabels b) = b.get (p (e i)) := by
  rw [← G]
  change F.map (eqToHom (congrArg X.obj (E i))) (b.get (P.outTo {i})) = _
  suffices ∀ y (h : P.obj {i} = y), F.map (eqToHom (congrArg X.obj h))
      (b.get (P.outTo {i})) = b.get (P.outTo {i} ≫ eqToHom h) from this _ _
  rintro _ rfl
  simp

end

lemma bijective (hp : SlotProjections p) (s : X.Strong) (F : LaxLabels.{w} C) :
    Function.Bijective (fun b : SectionLabels X F x => fun i => b.get (p i)) := by
  induction x using SubsetProbe.induction with
  | step L P =>
    obtain ⟨e, E, G⟩ := exists_reindex P hp
    constructor
    · intro b b' h
      apply P.restrictLabels_bijective.1
      apply (productFamily P s e E).input_ext
      intro i
      rw [productFamily_var P s e E G, productFamily_var P s e E G]
      exact congrFun h (e i)
    · intro z
      obtain ⟨b, hb⟩ :=
        P.restrictLabels_bijective.2 ((productFamily P s e E).input (fun i => z (e i)))
      refine ⟨b, funext fun i => ?_⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      change b.get _ = _
      rw [← productFamily_var P s e E G, hb]
      simp

lemma ext (hp : SlotProjections p) (s : X.Strong) {b b' : SectionLabels X F x}
    (h : ∀ i, b.get (p i) = b'.get (p i)) : b = b' :=
  (hp.bijective s F).1 (funext h)

lemma exists_get (hp : SlotProjections p) (s : X.Strong) (F : LaxLabels.{w} C)
    (z : ∀ i, F.obj (X.obj (d i))) :
    ∃ b : SectionLabels X F x, ∀ i, b.get (p i) = z i := by
  obtain ⟨b, h⟩ := (hp.bijective s F).2 z
  exact ⟨b, congrFun h⟩

variable [Finite I]

private def ComputesLabels (p : ∀ i, x ⟶ d i)
    (q : Multimap (fun i => X.obj (d i)) (X.obj x)) : Prop :=
  ∀ (F : LaxLabels.{w} C) (b : SectionLabels X F x),
    q.eval F (fun i => b.get (p i)) = b.value

section
variable {L : Type} [Finite L] (P : SubsetProbe L J)
  (s : X.Strong) (e : L ≃ I) (E : ∀ i, P.obj {i} = d (e i))

private def permutedProduct : Multimap (fun i => X.obj (d i)) (X.obj P.root) :=
  ⟨Multimap.perm (IndexedTensor.choose (fun i => X.obj (d i))) (productFamily P s e E) e
      (fun _ => Iso.refl _)⟩

private lemma permutedProduct_computesLabels {p : ∀ i, P.root ⟶ d i}
    (G : ∀ i, P.outTo {i} ≫ eqToHom (E i) = p (e i)) :
    ComputesLabels.{w} p (permutedProduct P s e E) := by
  intro F b
  change F.map (Multimap.perm _ _ _ _) ((IndexedTensor.input _ _).get _) = _
  rw [Multimap.perm_eval]
  simp only [Iso.refl_hom, F.map_id, ← productFamily_var P s e E G, IndexedTensor.input_eta]
  exact P.restrictLabels_full b

end

private lemma exists_pack (hp : SlotProjections p) (s : X.Strong) :
    ∃ q : Multimap (fun i => X.obj (d i)) (X.obj x),
      IsIso q.hom ∧ ComputesLabels.{v} p q := by
  induction x using SubsetProbe.induction with
  | step L P =>
    obtain ⟨e, E, G⟩ := exists_reindex P hp
    refine ⟨permutedProduct P s e E, ?_, permutedProduct_computesLabels P s e E G⟩
    change IsIso (Multimap.perm (IndexedTensor.choose (fun i => X.obj (d i)))
        (productFamily P s e E) _ _)
    infer_instance

private lemma changeUniverse (hp : SlotProjections p) (s : X.Strong)
    {q : Multimap (fun i => X.obj (d i)) (X.obj x)}
    (h : ComputesLabels.{v} p q) : ComputesLabels.{w} p q := by
  induction x using SubsetProbe.induction with
  | step L P =>
    obtain ⟨e, E, G⟩ := exists_reindex P hp
    have hq : q = permutedProduct P s e E := by
      apply Multimap.ext_eval
      intro F z
      obtain ⟨b, hb⟩ := hp.exists_get s F z
      rw [← funext hb, h F b]
      exact (permutedProduct_computesLabels P s e E G F b).symm
    rw [hq]
    exact permutedProduct_computesLabels P s e E G

def pack (hp : SlotProjections p) (s : X.Strong) : Multimap (fun i => X.obj (d i)) (X.obj x) :=
  (exists_pack hp s).choose

instance (hp : SlotProjections p) (s : X.Strong) : IsIso (hp.pack s).hom :=
  (exists_pack hp s).choose_spec.1

lemma pack_eval (hp : SlotProjections p) (s : X.Strong) (b : SectionLabels X F x) :
    (hp.pack s).eval F (fun i => b.get (p i)) = b.value :=
  changeUniverse hp s (exists_pack hp s).choose_spec.2 F b

end SlotProjections

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

universe w v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {J : Type u'} [Category.{v'} J] [HasProjections J]
variable {K : Type u''} [Category.{v''} K] [HasProjections K]
variable {x y z : J} {X X' : SplitDiagram J C} {F : LaxLabels.{w} C}

lemma SplitDiagram.Strong.hom_ext (s : X.Strong) {D : C} {f g : X.obj x ⟶ D}
    (h : ∀ (F : LaxLabels.{v} C) (b : SectionLabels X F x), F.map f b.value = F.map g b.value) :
    f = g := by
  induction x using SubsetProbe.induction with
  | step I P =>
    let p := SlotProjections.subsetProbe P
    let q := p.pack s
    rw [← cancel_epi q.hom]
    refine congrArg Multimap.hom (show q.post f = q.post g from ?_)
    apply Multimap.ext_eval
    intro F z
    obtain ⟨b, e⟩ := p.exists_get s F z
    rw [Multimap.post_eval, Multimap.post_eval, ← funext e, show q = p.pack s from rfl,
      SlotProjections.pack_eval, h]

end

end OAI.CategoryTheory.DG
