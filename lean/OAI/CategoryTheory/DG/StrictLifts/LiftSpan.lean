import OAI.CategoryTheory.DG.LabelledComparison
import OAI.CategoryTheory.DG.SplitCurrying

/-!
A strict lift can be described by a span of isomorphisms with an essentially surjective labelling.
This description extends to diagrams of lifts.
-/

namespace OAI.CategoryTheory.DG.StrictLifts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

/-! ## Categories of pairs with prescribed isomorphisms -/

section
variable {C : Type*} {D : Type*} {E : Type*}
    [Category* C] [Category* D] [Category* E]

structure LiftSpan (F : C ⥤ E) (G H : D ⥤ E) (p : E)
    (good : D → Prop) where
  source : C
  lift : D
  admissible : good lift
  baseIso : F.obj source ≅ G.obj lift
  targetIso : p ≅ H.obj lift

namespace LiftSpan
variable {F : C ⥤ E} {G H : D ⥤ E} {p : E} {good : D → Prop}

@[ext]
structure Hom (a b : LiftSpan F G H p good) where
  left : a.source ⟶ b.source
  right : a.lift ⟶ b.lift
  square : a.baseIso.hom ≫ G.map right = F.map left ≫ b.baseIso.hom
  triangle : a.targetIso.hom ≫ H.map right = b.targetIso.hom

instance : Category (LiftSpan F G H p good) where
  Hom := Hom
  id _ := ⟨𝟙 _, 𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.left ≫ g.left, f.right ≫ g.right,
    by rw [G.map_comp,F.map_comp,← assoc,f.square,assoc,g.square,assoc],
    by rw [H.map_comp,← assoc,f.triangle,g.triangle]⟩
  id_comp _ := Hom.ext (id_comp _) (id_comp _)
  comp_id _ := Hom.ext (comp_id _) (comp_id _)
  assoc _ _ _ := Hom.ext (assoc ..) (assoc ..)

def iso {a b : LiftSpan F G H p good}
    (l : a.source ≅ b.source) (r : a.lift ≅ b.lift)
    (s : a.baseIso.hom ≫ G.map r.hom = F.map l.hom ≫ b.baseIso.hom)
    (t : a.targetIso.hom ≫ H.map r.hom = b.targetIso.hom) :
    a ≅ b where
  hom := ⟨l.hom, r.hom, s, t⟩
  inv := ⟨l.inv, r.inv, by
    rw [← cancel_epi (F.map l.hom), ← assoc, ← s, assoc, ← G.map_comp,
      ← assoc (F.map l.hom), ← F.map_comp]
    simp, by rw [← t, assoc, ← H.map_comp]; simp⟩
  hom_inv_id := Hom.ext l.hom_inv_id r.hom_inv_id
  inv_hom_id := Hom.ext l.inv_hom_id r.inv_hom_id

variable (F G H p good)

section
variable {E' : Type*} [Category* E'] (K : E ⥤ E')

def post : LiftSpan F G H p good ⥤ LiftSpan (F ⋙ K) (G ⋙ K) (H ⋙ K) (K.obj p) good where
  obj a := ⟨a.source, a.lift, a.admissible, K.mapIso a.baseIso, K.mapIso a.targetIso⟩
  map f := ⟨f.left, f.right,
    (K.map_comp _ _).symm.trans ((congrArg K.map f.square).trans (K.map_comp _ _)),
    (K.map_comp _ _).symm.trans (congrArg K.map f.triangle)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma post_equivalence [K.Full] [K.Faithful] :
    (post F G H p good K).IsEquivalence where
  faithful := ⟨fun h => by
    have h₁ := congrArg Hom.left h
    have h₂ := congrArg Hom.right h
    exact Hom.ext h₁ h₂⟩
  full := ⟨fun f =>
    ⟨⟨f.left, f.right,
      K.map_injective (by rw [K.map_comp, K.map_comp]; exact f.square),
      K.map_injective (by rw [K.map_comp]; exact f.triangle)⟩,rfl⟩⟩
  essSurj := ⟨by
    rintro ⟨x, y, ok, l, r⟩
    refine ⟨⟨x, y, ok, K.preimageIso l, K.preimageIso r⟩, ⟨eqToIso ?_⟩⟩
    dsimp only [post]
    have rev {a b} (e : K.obj a ≅ K.obj b) : K.mapIso (K.preimageIso e) = e :=
      Iso.ext (K.map_preimage _)
    rw [rev, rev]⟩

end

section
variable {C' : Type*} {D' : Type*} [Category* C'] [Category* D']
    (L : C' ⥤ C) (R : D' ⥤ D)

def pre : LiftSpan (L ⋙ F) (R ⋙ G) (R ⋙ H) p (good ∘ R.obj) ⥤ LiftSpan F G H p good where
  obj a := ⟨L.obj a.source, R.obj a.lift, a.admissible, a.baseIso, a.targetIso⟩
  map f := ⟨L.map f.left, R.map f.right, f.square, f.triangle⟩
  map_id _ := Hom.ext (L.map_id _) (R.map_id _)
  map_comp _ _ := Hom.ext (L.map_comp ..) (R.map_comp ..)

lemma pre_equivalence [L.IsEquivalence] [R.IsEquivalence]
    (g : ∀ ⦃x y⦄, (x ≅ y) → good y → good x) :
    (pre F G H p good L R).IsEquivalence where
  faithful := ⟨fun h => Hom.ext (L.map_injective (congrArg Hom.left h))
    (R.map_injective (congrArg Hom.right h))⟩
  full := ⟨by
    rintro _ _ ⟨u, v, s, t⟩
    obtain ⟨u, rfl⟩ := L.map_surjective u
    obtain ⟨v, rfl⟩ := R.map_surjective v
    exact ⟨⟨u, v, s, t⟩, rfl⟩⟩
  essSurj := ⟨fun a => by
    obtain ⟨x, ⟨i⟩⟩ := EssSurj.mem_essImage (F := L) a.source
    obtain ⟨y, ⟨j⟩⟩ := EssSurj.mem_essImage (F := R) a.lift
    refine ⟨⟨x, y, g j a.admissible,
      (F.mapIso i ≪≫ a.baseIso) ≪≫ (G.mapIso j).symm,
      a.targetIso ≪≫ (H.mapIso j).symm⟩, ⟨iso i j ?_ ?_⟩⟩
    · change ((_ ≫ _) ≫ (G.mapIso j).inv) ≫ (G.mapIso j).hom = _
      rw [assoc, Iso.inv_hom_id, comp_id]
      rfl
    · change (_ ≫ (H.mapIso j).inv) ≫ (H.mapIso j).hom = _
      rw [assoc, Iso.inv_hom_id, comp_id]⟩

end

variable (I : Type*) [Category* I]

abbrev postcomp (A : C ⥤ E) : (I ⥤ C) ⥤ (I ⥤ E) :=
  (whiskeringRight ..).obj A

abbrev DiagramSpans :=
  LiftSpan (postcomp I F) (postcomp I G) (postcomp I H)
    ((const I).obj p) (fun y => ∀ i, good (y.obj i))

def toDiagram : DiagramSpans F G H p good I ⥤ I ⥤ LiftSpan F G H p good where
  obj a := {
    obj i := ⟨a.source.obj i, a.lift.obj i, a.admissible i, a.baseIso.app i, a.targetIso.app i⟩
    map f := ⟨a.source.map f, a.lift.map f, (a.baseIso.hom.naturality f).symm,
      (a.targetIso.hom.naturality f).symm.trans (id_comp _)⟩
    map_id _ := Hom.ext (a.source.map_id _) (a.lift.map_id _)
    map_comp _ _ := Hom.ext (a.source.map_comp ..) (a.lift.map_comp ..)
  }
  map u := {
    app i := ⟨u.left.app i, u.right.app i,
      NatTrans.congr_app u.square i, NatTrans.congr_app u.triangle i⟩
    naturality _ _ f := Hom.ext (u.left.naturality f) (u.right.naturality f)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def ofDiagram : (I ⥤ LiftSpan F G H p good) ⥤ DiagramSpans F G H p good I where
  obj X := {
    source := {
      obj i := (X.obj i).source
      map f := (X.map f).left
      map_id _ := congrArg Hom.left (X.map_id _)
      map_comp _ _ := congrArg Hom.left (X.map_comp ..)
    }
    lift := {
      obj i := (X.obj i).lift
      map f := (X.map f).right
      map_id _ := congrArg Hom.right (X.map_id _)
      map_comp _ _ := congrArg Hom.right (X.map_comp ..)
    }
    admissible i := (X.obj i).admissible
    baseIso := NatIso.ofComponents (fun i => (X.obj i).baseIso)
      (fun f => (X.map f).square.symm)
    targetIso := NatIso.ofComponents (fun i => (X.obj i).targetIso)
      (fun f => (id_comp _).trans (X.map f).triangle.symm)
  }
  map u := {
    left := ⟨fun i => (u.app i).left, fun _ _ f => congrArg Hom.left (u.naturality f)⟩
    right := ⟨fun i => (u.app i).right, fun _ _ f => congrArg Hom.right (u.naturality f)⟩
    square := NatTrans.ext (funext fun i => (u.app i).square)
    triangle := NatTrans.ext (funext fun i => (u.app i).triangle)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def diagramEquiv : DiagramSpans F G H p good I ≌ (I ⥤ LiftSpan F G H p good) where
  functor := toDiagram ..
  inverse := ofDiagram ..
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := id_comp _

variable {C' : Type*} {D' : Type*} {E' : Type*}
    [Category* C'] [Category* D'] [Category* E']

lemma diagram
    (F' : C' ⥤ E') (G' H' : D' ⥤ E') (p' : E') (good' : D' → Prop)
    (L : C' ⥤ I ⥤ C) (R : D' ⥤ I ⥤ D) (K : E' ⥤ I ⥤ E)
    [L.IsEquivalence] [R.IsEquivalence] [K.IsEquivalence]
    (f : F' ⋙ K = L ⋙ postcomp I F)
    (g : G' ⋙ K = R ⋙ postcomp I G)
    (h : H' ⋙ K = R ⋙ postcomp I H)
    (q : K.obj p' = (const I).obj p)
    (ok : ∀ y, good' y ↔ ∀ i, good ((R.obj y).obj i))
    (inv : ∀ ⦃x y⦄, (x ≅ y) → good y → good x) :
    Nonempty (LiftSpan F' G' H' p' good' ≌ (I ⥤ LiftSpan F G H p good)) := by
  let t := post F' G' H' p' good' K
  have := post_equivalence F' G' H' p' good' K
  apply Nonempty.map t.asEquivalence.trans
  rw [f, g, h, q, show good' = ((fun y : I ⥤ D => ∀ i, good (y.obj i)) ∘ R.obj) from
    funext fun y => propext (ok y)]
  have := pre_equivalence (postcomp I F) (postcomp I G) (postcomp I H) ((const I).obj p)
    (fun y => ∀ i, good (y.obj i)) L R (fun _ _ e hy i => inv (e.app i) (hy i))
  exact ⟨(pre _ _ _ _ _ L R).asEquivalence.trans (diagramEquiv ..)⟩

end LiftSpan

section
variable {F : C ⥤ E} {G H : D ⥤ E} {p : E} {good : D → Prop}
    {W : Displayed E}

structure SpanPresentation (G H : D ⥤ E) (p : E) (good : D → Prop) (W : Displayed E) where
  lift {i} : W.Obj i → D
  map {i j} {f : i ⟶ j} {a : W.Obj i} {b : W.Obj j} : W.Hom f a b → (lift a ⟶ lift b)
  map_id {i} {f : i ⟶ i} (a) (e : f = 𝟙 _) : map (W.id' a e) = 𝟙 _
  map_comp {i j k} {f : i ⟶ j} {g : j ⟶ k} {h} {a b c}
      (u : W.Hom f a b) (v : W.Hom g b c) (e : f ≫ g = h) :
    map (W.comp' u v e) = map u ≫ map v
  admissible {i} (a : W.Obj i) : good (lift a)
  baseIso {i} (a : W.Obj i) : i ≅ G.obj (lift a)
  targetIso {i} (a : W.Obj i) : p ≅ H.obj (lift a)
  square {i j} {f : i ⟶ j} {a b} (u : W.Hom f a b) :
    (baseIso a).hom ≫ G.map (map u) = f ≫ (baseIso b).hom
  triangle {i j} {f : i ⟶ j} {a b} (u : W.Hom f a b) :
    (targetIso a).hom ≫ H.map (map u) = (targetIso b).hom
  faithful {i j} {f : i ⟶ j} {a b} {u v : W.Hom f a b} :
    map u = map v → u = v
  full {i j} (f : i ⟶ j) (a : W.Obj i) (b : W.Obj j)
      (r : lift a ⟶ lift b)
      (s : (baseIso a).hom ≫ G.map r = f ≫ (baseIso b).hom)
      (t : (targetIso a).hom ≫ H.map r = (targetIso b).hom) :
    ∃ u : W.Hom f a b, map u = r
  essentiallySurjective {i} (T : D) (ok : good T)
      (addr' : i ≅ G.obj T) (link' : p ≅ H.obj T) :
    ∃ (a : W.Obj i) (e : lift a ≅ T),
      (baseIso a).hom ≫ G.map e.hom = addr'.hom ∧
      (targetIso a).hom ≫ H.map e.hom = link'.hom

variable (F) (r : SpanPresentation G H p good W)

def SpanPresentation.toSpan : (W.pull F).Total ⥤ LiftSpan F G H p good where
  obj a := ⟨a.base, r.lift a.val, r.admissible a.val, r.baseIso a.val, r.targetIso a.val⟩
  map f := ⟨f.base, r.map f.val, r.square f.val, r.triangle f.val⟩
  map_id _ := LiftSpan.Hom.ext rfl (r.map_id _ (F.map_id _))
  map_comp _ _ := LiftSpan.Hom.ext rfl (r.map_comp _ _ (F.map_comp ..).symm)

include r in
lemma SpanPresentation.equiv :
    Nonempty ((W.pull F).Total ≌ LiftSpan F G H p good) := by
  have inst : (r.toSpan F).IsEquivalence := {
    faithful := ⟨by
      rintro a b ⟨f, u⟩ ⟨g, v⟩ e
      obtain rfl : f = g := congrArg LiftSpan.Hom.left e
      exact congrArg (Displayed.arrow a b) (r.faithful (congrArg LiftSpan.Hom.right e))⟩
    full := ⟨by
      rintro a b ⟨f, g, s, t⟩
      obtain ⟨u, hu⟩ := r.full (F.map f) a.val b.val g s t
      exact ⟨⟨f, u⟩, LiftSpan.Hom.ext rfl hu⟩⟩
    essSurj := ⟨fun a => by
      obtain ⟨v, i, b, t⟩ := r.essentiallySurjective a.lift a.admissible a.baseIso a.targetIso
      refine ⟨⟨a.source, v⟩, ⟨LiftSpan.iso (Iso.refl _) i ?_ t⟩⟩
      rw [Iso.refl_hom, F.map_id, id_comp]
      exact b⟩
  }
  exact ⟨(r.toSpan F).asEquivalence⟩

end

variable {I : Type*} [Category* I]

private lemma equiv_diagrams {S : Type*} {T : Type*} [Category* S] [Category* T]
    (h : Nonempty (C ≌ D))
    (e : Nonempty (D ≌ (I ⥤ T)))
    (k : Nonempty (S ≌ T)) :
    Nonempty (C ≌ (I ⥤ S)) := by
  obtain ⟨h⟩ := h
  obtain ⟨e⟩ := e
  obtain ⟨k⟩ := k
  exact ⟨(h.trans e).trans
    (((whiskeringRight I ..).obj k.inverse).asEquivalence)⟩

end

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]

def essentiallySurjectiveLabels (T : SplitDiagram J LabelledDG) : Prop :=
  (DiagramLabelling.pack T).EssentiallySurjective

private lemma essentiallySurjectiveLabels_of_iso {S T : SplitDiagram J LabelledDG} (e : S ≅ T) :
    essentiallySurjectiveLabels T → essentiallySurjectiveLabels S :=
  (DiagramLabelling.packHom e.inv).essentiallySurjective fun x =>
    have := LabelledComparison.iso_app (f := (DiagramLabelling.base J).map e.inv) x
    MarkedDG.dk_of_iso _

abbrev PresentationSpan (P : SplitDiagram J MarkedDG) :=
  LiftSpan (SplitDiagram.name J) (DiagramLabelling.base J) (LabelledDG.inducedFunctor J) P
    essentiallySurjectiveLabels

variable {P : SplitDiagram J MarkedDG}

private lemma exists_liftHom {X Y : SplitDiagram J MarkedDG} (a : LabelledComparison X P)
    (b : LabelledComparison Y P)
    (f : X ⟶ Y) (p : a.labelling.total ⟶ b.labelling.total)
    (addr : (DiagramLabelling.base J).map p = f)
    (invite : a.isoToInduced.hom ≫ (LabelledDG.inducedFunctor J).map p = b.isoToInduced.hom) :
    ∃ u : a.Hom b f, u.labelling.total = p := by
  have label : (DiagramLabelling.label J).map p = 𝟙 ((DiagramLabelling.labels J).obj P) := by
    refine SplitDiagram.Hom.ext (funext fun x => ConcreteCategory.hom_ext _ _ fun z => ?_)
    have e : ((DiagramLabelling.label J).map p).app x ((a.isoToInduced.hom.app x).obj z) = z :=
      (congrArg (fun q => (q.app x).obj z) invite).trans (b.fixesLabels x z)
    exact (congrArg (((DiagramLabelling.label J).map p).app x) (a.fixesLabels x z).symm).trans e
  let v := DiagramLabelling.Hom.present p addr label
  have t := DiagramLabelling.Hom.total_present p addr label
  refine ⟨⟨v, ?_⟩, t⟩
  change a.isoToInduced.hom ≫ (LabelledDG.inducedFunctor J).map v.total = _
  rw [t]
  exact invite

private lemma exists_comparison {X : SplitDiagram J MarkedDG} (T : SplitDiagram J LabelledDG)
    (ok : essentiallySurjectiveLabels T) (addr : X ≅ (DiagramLabelling.base J).obj T)
    (invite : P ≅ (LabelledDG.inducedFunctor J).obj T) :
    ∃ (a : LabelledComparison X P) (i : a.labelling.total ≅ T),
      (DiagramLabelling.base J).map i.hom = addr.hom ∧
        a.isoToInduced.hom ≫ (LabelledDG.inducedFunctor J).map i.hom = invite.hom := by
  obtain ⟨s, i, b, l⟩ :=
    DiagramLabelling.exists_liftIso T addr ((DiagramLabelling.labels J).mapIso invite)
  let link : P ≅ (LabelledDG.inducedFunctor J).obj s.total :=
    invite ≪≫ ((LabelledDG.inducedFunctor J).mapIso i).symm
  have sq : link.hom ≫ (LabelledDG.inducedFunctor J).map i.hom = invite.hom := by
    change (_ ≫ ((LabelledDG.inducedFunctor J).mapIso i).inv) ≫
      ((LabelledDG.inducedFunctor J).mapIso i).hom = _
    rw [assoc, Iso.inv_hom_id, comp_id]
  refine ⟨⟨s, essentiallySurjectiveLabels_of_iso i ok, link,
        (LabelledComparison.fixesLabels_iff (s := s) link.hom).mpr ?_⟩, i, b, sq⟩
  apply (cancel_mono ((DiagramLabelling.label J).map i.hom)).mp
  rw [id_comp]
  exact (congrArg (DiagramLabelling.labels J).map sq).trans l.symm

private def spanPresentation (P : SplitDiagram J MarkedDG) :
    SpanPresentation (DiagramLabelling.base J) (LabelledDG.inducedFunctor J) P
      essentiallySurjectiveLabels (LabelledComparison.displayed P) where
  lift a := a.labelling.total
  map f := f.labelling.total
  map_id a e := LabelledComparison.Hom.total_id a e
  map_comp u v e := LabelledComparison.Hom.total_join u v e
  admissible a := a.essentiallySurjective
  baseIso _ := Iso.refl _
  targetIso a := a.isoToInduced
  square _ := (id_comp _).trans (comp_id _).symm
  triangle f := f.square
  faithful := LabelledComparison.Hom.total_ext
  full f a b r s := exists_liftHom a b f r
    ((id_comp _).symm.trans (s.trans (comp_id _)))
  essentiallySurjective T ok addr' link' := by
    obtain ⟨a, i, b, t⟩ := exists_comparison T ok addr' link'
    exact ⟨a, i, (id_comp _).trans b, t⟩

private lemma equiv_presentationSpan (P : SplitDiagram J MarkedDG) :
    Nonempty (StrictLifts P ≌ PresentationSpan P) :=
  (spanPresentation P).equiv (SplitDiagram.name J)

/-! ## Equivalence -/

open ProductIndex

abbrev constant (I : Type) [SmallCategory I] (P : SplitDiagram J MarkedDG) :
    SplitDiagram (J × I) MarkedDG :=
  preservesSlots_fst.pullObj P

variable {I : Type} [SmallCategory I]

private lemma essentiallySurjectiveLabels_iff (T : SplitDiagram (J × I) LabelledDG) :
    essentiallySurjectiveLabels T ↔ ∀ i, essentiallySurjectiveLabels ((curry.obj T).obj i) :=
  ⟨fun h i x => h (x, i), fun h x => h x.2 x.1⟩

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

private lemma ext_rows {F G : I ⥤ SplitDiagram J C}
    (o : ∀ i, F.obj i = G.obj i)
    (m : ∀ ⦃i j⦄ (f : i ⟶ j) x, HEq ((F.map f).app x) ((G.map f).app x)) :
    F = G := by
  cases F
  cases G
  cases funext o
  congr
  funext i j f
  exact SplitDiagram.Hom.ext (funext fun x => eq_of_heq (m f x))

private lemma ext_diagram {D : Type*} [Category* D] {F G : D ⥤ I ⥤ SplitDiagram J C}
    (o : ∀ t i, (F.obj t).obj i = (G.obj t).obj i)
    (v : ∀ t, ∀ ⦃i j⦄ (f : i ⟶ j) x, HEq
      (((F.obj t).map f).app x) (((G.obj t).map f).app x))
    (h : ∀ ⦃t s⦄ (f : t ⟶ s) i x, HEq
      (((F.map f).app i).app x) (((G.map f).app i).app x)) :
    F = G := by
  have e : F.obj = G.obj := funext fun t => ext_rows (o t) (v t)
  cases F
  cases G
  cases e
  congr
  funext t s f
  exact NatTrans.ext (funext fun i => SplitDiagram.Hom.ext (funext fun x => eq_of_heq (h f i x)))

end

private lemma slice_name :
    SplitDiagram.name (J × I) ⋙ ProductIndex.curry = ProductIndex.curry ⋙ LiftSpan.postcomp I
      (SplitDiagram.name J) :=
  ext_diagram (fun _ _ => rfl) (fun _ _ _ _ _ => .refl _) (fun _ _ _ _ _ => .refl _)

private lemma slice_base :
    DiagramLabelling.base (J × I) ⋙ ProductIndex.curry = ProductIndex.curry ⋙ LiftSpan.postcomp I
      (DiagramLabelling.base J) :=
  ext_diagram (fun _ _ => rfl) (fun _ _ _ _ _ => .refl _) (fun _ _ _ _ _ => .refl _)

private lemma slice_inducedFunctor :
    LabelledDG.inducedFunctor (J × I) ⋙ ProductIndex.curry = ProductIndex.curry ⋙ LiftSpan.postcomp
      I (LabelledDG.inducedFunctor J) :=
  ext_diagram (fun _ _ => rfl) (fun _ _ _ _ _ => .refl _) (fun _ _ _ _ _ => .refl _)

/-- The parameter equivalence. -/
lemma equiv (I : Type) [SmallCategory I] (P : SplitDiagram J MarkedDG) :
    Nonempty (StrictLifts (constant I P) ≌ (I ⥤ StrictLifts P)) := by
  have mid : Nonempty (PresentationSpan (constant I P) ≌ (I ⥤ PresentationSpan P)) :=
    LiftSpan.diagram (SplitDiagram.name J) (DiagramLabelling.base J) (LabelledDG.inducedFunctor J) P essentiallySurjectiveLabels I
      (SplitDiagram.name (J × I)) (DiagramLabelling.base (J × I)) (LabelledDG.inducedFunctor (J × I)) (constant I P) essentiallySurjectiveLabels
      ProductIndex.curry ProductIndex.curry ProductIndex.curry slice_name slice_base slice_inducedFunctor
      (slice_fst I P)
      essentiallySurjectiveLabels_iff (fun _ _ => essentiallySurjectiveLabels_of_iso)
  exact equiv_diagrams (equiv_presentationSpan _) mid (equiv_presentationSpan _)

end

end OAI.CategoryTheory.DG.StrictLifts
