import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.Specialization

/-!
Morita equivalences and comparisons of marked arrows extend to operations on finite tensor products.
-/

/-! ## Enhancements and perfect closure -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

variable {W X Y Z : DG.MarkedDG}

abbrev DG.MarkedDG.model (X : DG.MarkedDG) : BigradedDG.Morita.BundledCategory := X.dg.bundled

abbrev BigradedDG.Morita.BundledCategory.marked (S : Morita.BundledCategory) : DG.MarkedDG :=
  S.underlying.indexed

/-- Operation representing the hom. -/
abbrev DG.MarkedDG.Hom.modelOp (a : X ⟶ Y) : X.model ⥤ₕ Y.model := ⟨_, a.rep⟩

abbrev BigradedDG.Morita.BundledCategory.QuasiFunctor.marked {S T : Morita.BundledCategory}
    (F : S ⥤ₕ T) :
    S.marked ⟶ T.marked :=
  F.underlying.markedMap

lemma DG.MarkedDG.modelOp_marked (a : X ⟶ Y) : a.modelOp.marked = a :=
  rep_marked a

lemma DG.MarkedDG.modelOp_h (a : X ⟶ Y) {i j : X.Obj} (x : X.dg.cohomHom i j) :
    a.modelOp.mapCohomology x = a.map x := by
  change a.cls.rep.markedArrowClass.map x = _
  rw [DG.MarkedArrowClass.rep_opClass]
  rfl

lemma DG.MarkedDG.QuasiFullyFaithful.modelOp {a : X ⟶ Y} (ha : QuasiFullyFaithful a) :
    a.modelOp.underlying.FullyFaithful :=
  show QuasiFullyFaithful a.modelOp.marked from (modelOp_marked a).symm ▸ ha

/-- Enhancement comparison forgetting marks. -/
def DG.MarkedDG.EquivalentArrows (a b : X ⟶ Y) : Prop := ∃ t, Comparison a b t

lemma DG.MarkedDG.Comparison.equivalentArrows {a b : X ⟶ Y} {t} (v : Comparison a b t) :
    EquivalentArrows a b :=
  ⟨t, v⟩

namespace DG.MarkedDG.EquivalentArrows
variable {a b c : X ⟶ Y}

lemma refl (a : X ⟶ Y) : EquivalentArrows a a :=
  (Comparison.refl a).equivalentArrows

lemma of_eq (e : a = b) : EquivalentArrows a b := by
  subst b; exact refl _

lemma symm (e : EquivalentArrows a b) : EquivalentArrows b a :=
  let ⟨_, v⟩ := e
  v.symm.equivalentArrows

lemma trans (e : EquivalentArrows a b) (f : EquivalentArrows b c) : EquivalentArrows a c :=
  let ⟨_, v⟩ := e
  let ⟨_, w⟩ := f
  (v.trans w).equivalentArrows

lemma pre (e : EquivalentArrows a b) (d : W ⟶ X) : EquivalentArrows (d ≫ a) (d ≫ b) :=
  let ⟨_, v⟩ := e
  (v.pre d).equivalentArrows

lemma post (e : EquivalentArrows a b) (d : Y ⟶ Z) : EquivalentArrows (a ≫ d) (b ≫ d) :=
  let ⟨_, v⟩ := e
  (v.post d).equivalentArrows

lemma comp (e : EquivalentArrows a b) {s t : Y ⟶ Z} (f : EquivalentArrows s t) :
    EquivalentArrows (a ≫ s) (b ≫ t) :=
  (e.post _).trans (f.pre _)

lemma tensor (e : EquivalentArrows a b) {s t : W ⟶ Z} (f : EquivalentArrows s t) :
    EquivalentArrows (a ⊗ₘ s) (b ⊗ₘ t) :=
  let ⟨_, v⟩ := e
  let ⟨_, w⟩ := f
  (v.tensor w).equivalentArrows

lemma qff (e : EquivalentArrows a b) : QuasiFullyFaithful a → QuasiFullyFaithful b :=
  let ⟨_, v⟩ := e
  v.qff

lemma dk (e : EquivalentArrows a b) : DKEquivalence a → DKEquivalence b :=
  let ⟨_, v⟩ := e
  v.dk

lemma obj_iso (e : EquivalentArrows a b) (x : X.Obj) : Y.model.Isomorphic (a.obj x) (b.obj x) :=
  let ⟨_, v⟩ := e
  ⟨(v.representsIso x).iso⟩

end DG.MarkedDG.EquivalentArrows

lemma DG.MarkedDG.QuasiFullyFaithful.equivalentArrows_cancel {g : Y ⟶ Z} (h : QuasiFullyFaithful g)
    {a b : X ⟶ Y}
    (e : EquivalentArrows (a ≫ g) (b ≫ g)) : EquivalentArrows a b :=
  let ⟨_, v⟩ := e
  let ⟨_, w, _⟩ := h.comparison_lift v
  w.equivalentArrows

lemma DG.MarkedDG.DKEquivalence.invert {a : X ⟶ Y} (h : DKEquivalence a) :
    ∃ b : Y ⟶ X, EquivalentArrows (a ≫ b) (𝟙 X) ∧ EquivalentArrows (b ≫ a) (𝟙 Y) := by
  obtain ⟨b, _, v⟩ := h.lift (𝟙 Y)
  refine ⟨b, h.qff.equivalentArrows_cancel ?_, v.symm.equivalentArrows⟩
  rw [assoc, id_comp]
  simpa using v.symm.equivalentArrows.pre a

lemma DG.MarkedDG.equivalentArrows_op {S T : Morita.BundledCategory} (F G : S ⥤ₕ T) :
    EquivalentArrows F.marked G.marked ↔ Nonempty (Morita.DerivedEquivalence F.underlying.bimodule
        G.underlying.bimodule) := by
  constructor
  · rintro ⟨_, v⟩
    obtain ⟨_, _, ⟨w⟩⟩ := comparison_marked.mp v
    exact ⟨w.eqv⟩
  · rintro ⟨d⟩
    let p := (Morita.BundledCategory.CohomologyNatIso.ofDerivedIso F G d).app
    exact ⟨fun i => DG.ArrowUnit.ofIso (p i), comparison_marked.mpr
      ⟨p, fun _ => rfl, ⟨⟨d, fun i => (Morita.BundledCategory.CohomologyNatIso.ofDerivedIso_mark d i).symm⟩⟩⟩⟩

lemma DG.MarkedDG.equivalentArrows_marked {I J : Type} {A : Morita.IndexedCategory I}
    {B : Morita.IndexedCategory J} {f g : I → J}
    {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor A B g} :
    EquivalentArrows F.markedMap G.markedMap ↔ Nonempty (Morita.DerivedEquivalence F.bimodule
        G.bimodule) :=
  DG.MarkedDG.equivalentArrows_op (S := A.bundled) (T := B.bundled) ⟨_, F⟩ ⟨_, G⟩

lemma DG.MarkedDG.equivalentArrows_rep (a b : X ⟶ Y) :
    EquivalentArrows a b ↔ Nonempty (Morita.DerivedEquivalence a.rep.bimodule b.rep.bimodule) := by
  rw [← equivalentArrows_marked, rep_marked, rep_marked]

/-! ## Morita equivalences -/

/-- Fully faithful, with generating image. -/
structure DG.MarkedDG.Morita (a : X ⟶ Y) : Prop where
  qff : QuasiFullyFaithful a
  generates : Y.model.Generates a.obj

lemma DG.MarkedDG.Q_morita {A B : DG.DGCat} (f : A ⟶ B) :
    DG.MarkedDG.Morita (Q.map f) ↔ DG.DGCat.MoritaEquivalence f :=
  ⟨fun h => ⟨(Q_qff f).mp h.qff, h.generates⟩,
   fun h => ⟨(Q_qff f).mpr h.1, h.2⟩⟩

lemma DG.MarkedDG.EquivalentArrows.fills {a b : X ⟶ Y} (e : EquivalentArrows a b)
    (h : Y.model.Generates a.obj) : Y.model.Generates b.obj :=
  Morita.BundledCategory.generates_iff.mpr fun y => (h.builtFrom y).bind (by
    rintro _ ⟨x, rfl⟩
    exact (Morita.BundledCategory.BuiltFrom.of ⟨x, rfl⟩).isomorphic (e.symm.obj_iso x))

lemma DG.MarkedDG.EquivalentArrows.morita {a b : X ⟶ Y} (e : EquivalentArrows a b)
    (h : DG.MarkedDG.Morita a) :
    DG.MarkedDG.Morita b :=
  ⟨e.qff h.qff, e.fills h.generates⟩

lemma DG.MarkedDG.DKEquivalence.morita {a : X ⟶ Y} (h : DKEquivalence a) :
    DG.MarkedDG.Morita a := by
  refine ⟨h.qff, Morita.BundledCategory.generates_iff.mpr fun y => ?_⟩
  obtain ⟨x, _, q⟩ := h.cover y
  exact (Morita.BundledCategory.BuiltFrom.of ⟨x, rfl⟩).isomorphic ⟨q.iso.symm⟩

lemma DG.MarkedDG.morita_of_iso (a : X ⟶ Y) [IsIso a] : DG.MarkedDG.Morita a :=
  (dk_of_iso a).morita

lemma DG.MarkedDG.Morita.dk {a : X ⟶ Y} (h : DG.MarkedDG.Morita a) (d : X.model.IsComplete) :
    DKEquivalence a := by
  refine ⟨h.qff, fun y => ?_⟩
  obtain ⟨x, ⟨i⟩⟩ := d.essential h.qff.modelOp (h.generates.builtFrom y)
  exact ⟨x, _, DG.ArrowUnit.representsIso_ofIso i⟩

lemma DG.MarkedDG.Morita.comp {a : X ⟶ Y} {b : Y ⟶ Z} (ha : DG.MarkedDG.Morita a)
    (hb : DG.MarkedDG.Morita b) :
    DG.MarkedDG.Morita (a ≫ b) :=
  ⟨ha.qff.comp hb.qff, ha.generates.transOp b.modelOp hb.generates⟩

open Function in
lemma DG.MarkedDG.qff_of_generates (a : X ⟶ Y) {I : Type*} {x : I → X.Obj}
    (gen : X.model.Generates x)
    (ff : ∀ i j, Bijective (a.map (i := x i) (j := x j))) : QuasiFullyFaithful a := by
  rw [← modelOp_marked a]
  apply gen.fullyFaithful
  intro i j
  change Bijective (a.modelOp.mapCohomology (x := x i) (y := x j))
  rw [funext (modelOp_h a)]
  exact ff ..

open Function in
lemma DG.MarkedDG.Morita.qff_right {a : X ⟶ Y} {b : Y ⟶ Z} (ha : DG.MarkedDG.Morita a)
    (h : QuasiFullyFaithful (a ≫ b)) :
    QuasiFullyFaithful b := by
  apply qff_of_generates b ha.generates
  intro i j
  have hh := h i j
  rw [funext (comp_map a b)] at hh
  exact (Bijective.of_comp_iff _ (ha.qff i j)).mp hh

lemma DG.MarkedDG.Morita.of_comp_right {a : X ⟶ Y} {b : Y ⟶ Z} (ha : DG.MarkedDG.Morita a)
    (h : DG.MarkedDG.Morita (a ≫ b)) :
    DG.MarkedDG.Morita b :=
  ⟨ha.qff_right h.qff, fun M hy => h.generates M (fun x => hy (a.obj x))⟩

lemma DG.MarkedDG.tensor_generates {I J : Type*} {x : I → X.Obj} {y : J → Y.Obj}
    (hx : X.model.Generates x) (hy : Y.model.Generates y) :
    (X ⊗ Y).model.Generates (fun p : I × J => (x p.1, y p.2)) := by
  refine Morita.BundledCategory.generates_iff.mpr ?_
  rintro ⟨a, b⟩
  refine (hx.builtFrom a).map (DG.DGCat.quasiFunctor (DG.DGCat.rightPt X.dgCat (B := Y.dgCat) b)) ?_
  rintro _ ⟨i, rfl⟩
  refine (hy.builtFrom b).map (DG.DGCat.quasiFunctor (DG.DGCat.leftPt (A := X.dgCat) (x i) Y.dgCat))
    ?_
  rintro _ ⟨j, rfl⟩
  exact .of ⟨(i, j), rfl⟩

lemma DG.MarkedDG.Morita.tensor {a : W ⟶ X} {b : Y ⟶ Z} (ha : DG.MarkedDG.Morita a)
    (hb : DG.MarkedDG.Morita b) :
    DG.MarkedDG.Morita (a ⊗ₘ b) :=
  ⟨ha.qff.tensor hb.qff, tensor_generates ha.generates hb.generates⟩

/-! ## Extension along a Morita -/

lemma DG.MarkedDG.Morita.extend {a : X ⟶ Y} (h : DG.MarkedDG.Morita a) (d : Z.model.IsComplete)
    (g : X ⟶ Z) :
    ∃ b, EquivalentArrows (a ≫ b) g := by
  let e :=
    Morita.RightAdjoint.extend (i := a.modelOp) a.rep.rightAdjointData g.modelOp h.qff.modelOp
      h.generates d
  refine ⟨e.lift.marked, ?_⟩
  have p : EquivalentArrows (a.rep.markedMap ≫ e.lift.marked) g.rep.markedMap :=
    (equivalentArrows_marked (F := a.rep.compose e.lift.underlying) (G := g.rep)).mpr ⟨e.comparison.symm⟩
  simpa only [rep_marked] using p

attribute [local irreducible] Morita.QuasiFunctor.rightAdjointData
  Morita.RightAdjoint.applyCounitLeft

/-- Full faithfulness makes the kernel counit an equivalence on the image, so also on every
label in its generating closure. -/
private def DG.MarkedDG.cancelMorita {S T U : Morita.BundledCategory} (i : S ⥤ₕ T)
    (h : DG.MarkedDG.Morita i.marked)
    (r : Morita.RightAdjoint i.underlying) (P : Morita.Bimodule T.underlying U.underlying) :
    Morita.DerivedEquivalence (r.bimodule ⊚ i.underlying.bimodule ⊚ P) P :=
  (r.applyCounitLeft P).upgrade fun x y =>
    (h.generates.builtFrom x).testLeft _ y (by
      rintro _ ⟨j, rfl⟩
      exact r.applyCounitLeft_bij h.qff P j y)

lemma DG.MarkedDG.Morita.cancel {a : X ⟶ Y} (h : DG.MarkedDG.Morita a) {b c : Y ⟶ Z}
    (e : EquivalentArrows (a ≫ b) (a ≫ c)) : EquivalentArrows b c := by
  have e' : EquivalentArrows (a.rep.compose b.rep).markedMap (a.rep.compose c.rep).markedMap := by
    rw [marked_comp, marked_comp, rep_marked, rep_marked, rep_marked]
    exact e
  obtain ⟨p⟩ := equivalentArrows_marked.mp e'
  have h' : DG.MarkedDG.Morita a.modelOp.marked := by rw [modelOp_marked]; exact h
  rw [equivalentArrows_rep]
  exact ⟨(DG.MarkedDG.cancelMorita (U := Z.model) a.modelOp h' a.rep.rightAdjointData b.rep.bimodule).symm.trans
    ((p.prepend _).trans
      (cancelMorita (U := Z.model) a.modelOp h' a.rep.rightAdjointData c.rep.bimodule))⟩

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
variable {I J : Type} [Finite I] [Finite J]

/-! ## Tensor preservation -/

section
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X Y : I → C}

lemma IndexedTensor.map_app_induction
    (R : ∀ {x y : C}, (x ⟶ y) → (x ⟶ y) → Prop)
    (iso : ∀ {x y : C} (f : x ⟶ y), IsIso f → R f f)
    (comp : ∀ {x y z : C} {f g : x ⟶ y} {h k : y ⟶ z},
      R f g → R h k → R (f ≫ h) (g ≫ k))
    (tensor : ∀ {x y z w : C} {f g : x ⟶ y} {h k : z ⟶ w},
      R f g → R h k → R (f ⊗ₘ h) (g ⊗ₘ k))
    (A : IndexedTensor X) (B : IndexedTensor Y) {f g : ∀ i, X i ⟶ Y i}
    (h : ∀ i, R (f i) (g i)) (s) :
    R ((A.map B f).app s) ((A.map B g).app s) := by
  have cancel {x y z : C} {a b : x ⟶ y} (e : y ⟶ z) [IsIso e]
      (h : R (a ≫ e) (b ≫ e)) : R a b := by
    simpa using comp h (iso (inv e) inferInstance)
  induction s using (wellFounded_lt (α := Set I)).induction with
  | h s ih =>
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,hi⟩
    · apply cancel B.diagram.unit.hom
      rw [(A.map _ _).unit, (A.map _ _).unit]
      exact iso _ inferInstance
    have p := DisjointUnion.singleton hi
    have := B.strong p
    apply cancel (B.diagram.decompose p)
    rw [(A.map _ _).decompose, (A.map _ _).decompose]
    apply comp (iso _ (A.strong p))
    refine tensor ?_ (ih _ (Set.sdiff_singleton_ssubset.mpr hi))
    apply cancel (B.singletonIso i).hom
    rw [A.map_app_singletonIso, A.map_app_singletonIso]
    exact comp (iso _ inferInstance) (h i)

end

variable {X X' X'' : I → MarkedDG} {Y Y' Y'' : MarkedDG}

namespace Multimap

lemma equivalentArrows_tensorMap {f g : ∀ i, X i ⟶ X' i}
    (h : ∀ i, MarkedDG.EquivalentArrows (f i) (g i)) : MarkedDG.EquivalentArrows (tensorMap f)
      (tensorMap g) :=
  IndexedTensor.map_app_induction MarkedDG.EquivalentArrows (fun _ _ => .refl _)
    (fun e d => e.comp d)
    (fun e d => e.tensor d) _ _ h _

lemma morita_tensorMap {f : ∀ i, X i ⟶ X' i} (h : ∀ i, MarkedDG.Morita (f i)) :
    MarkedDG.Morita (tensorMap f) :=
  IndexedTensor.map_app_induction (fun a _ => MarkedDG.Morita a)
    (fun _ _ => MarkedDG.morita_of_iso _)
    MarkedDG.Morita.comp MarkedDG.Morita.tensor _ _ (f := f) (g := f) h _

lemma dk_tensorMap {f : ∀ i, X i ⟶ X' i} (h : ∀ i, MarkedDG.DKEquivalence (f i)) :
    MarkedDG.DKEquivalence (tensorMap f) :=
  IndexedTensor.map_app_induction (fun a _ => MarkedDG.DKEquivalence a)
    (fun _ _ => MarkedDG.dk_of_iso _)
    MarkedDG.DKEquivalence.comp MarkedDG.DKEquivalence.tensor _ _ (f := f) (g := f) h _

/-! ## Comparisons -/

def EquivalentArrows (q p : Multimap X Y) : Prop := MarkedDG.EquivalentArrows q.hom p.hom

namespace EquivalentArrows
variable {q q' q'' : Multimap X Y}

lemma refl (q : Multimap X Y) : EquivalentArrows q q :=
  MarkedDG.EquivalentArrows.refl _

lemma of_eq (e : q = q') : EquivalentArrows q q' := e ▸ refl _

lemma symm (e : EquivalentArrows q q') : EquivalentArrows q' q := MarkedDG.EquivalentArrows.symm e

lemma trans (e : EquivalentArrows q q') (f : EquivalentArrows q' q'') : EquivalentArrows q q'' :=
  MarkedDG.EquivalentArrows.trans e f

lemma post (e : EquivalentArrows q q') {a b : Y ⟶ Y'} (d : MarkedDG.EquivalentArrows a b) :
    EquivalentArrows (q.post a) (q'.post b) :=
  MarkedDG.EquivalentArrows.comp e d

lemma pre (e : EquivalentArrows q q') {a b : ∀ i, X' i ⟶ X i}
    (d : ∀ i, MarkedDG.EquivalentArrows (a i) (b i)) :
    EquivalentArrows (q.pre a) (q'.pre b) :=
  (equivalentArrows_tensorMap d).comp e

variable {T : J → MarkedDG} {L : I → Type} [∀ i, Finite (L i)] {r : ∀ i, L i → J}

private abbrev tensorBlocks (T : J → MarkedDG) (r : ∀ i, L i → J) (i : I) :=
  tensorObj (fun k => T (r i k))

private def reshuffle (T : J → MarkedDG) (h : Split r) :
    Multimap T (tensorObj (tensorBlocks T r)) :=
  Multimap.subst (⟨𝟙 _⟩ : Multimap (tensorBlocks T r) (tensorObj (tensorBlocks T r))) r
    (fun _ => ⟨𝟙 _⟩) h

private lemma factor (q : Multimap X Y)
    (p : ∀ i, Multimap (fun k => T (r i k)) (X i)) (h : Split r) :
    (q.subst r p h).hom = (reshuffle T h).hom ≫ (q.pre (fun i => (p i).hom)).hom := by
  suffices q.subst r p h = (reshuffle T h).post (q.pre (fun i => (p i).hom)).hom
    from congrArg hom this
  apply ext_eval
  intro F a
  let pots' (i) := ((IndexedTensor.choose _).input (fun k => a (r i k))).get Set.univ
  have s :
      (reshuffle T h).eval F a = ((IndexedTensor.choose (tensorBlocks T r)).input pots').get
        Set.univ := by
    rw [reshuffle, subst_eval]
    simp only [eval, supportedMap, SupportedMap.eval, F.map_id]
    rfl
  rw [subst_eval, post_eval, s]
  change _ = (q.pre (fun i => (p i).hom)).eval F pots'
  rw [pre_eval]
  rfl

lemma subst (e : EquivalentArrows q q') {p p' : ∀ i, Multimap (fun k => T (r i k)) (X i)}
    (d : ∀ i, EquivalentArrows (p i) (p' i)) (h : Split r) :
    EquivalentArrows (q.subst r p h) (q'.subst r p' h) := by
  rw [EquivalentArrows, factor, factor]
  exact MarkedDG.EquivalentArrows.pre (e.pre d) _

lemma unary {U : Unit → MarkedDG} {q p : Multimap U Y} (e : EquivalentArrows q p) :
    MarkedDG.EquivalentArrows q.unary p.unary := MarkedDG.EquivalentArrows.pre e _

lemma binary {U : Bool → MarkedDG} {q p : Multimap U Y} (e : EquivalentArrows q p) :
    MarkedDG.EquivalentArrows q.binary p.binary := MarkedDG.EquivalentArrows.pre e _

lemma obj_iso (e : EquivalentArrows q q') (x : ∀ i, (X i).Obj) :
    Y.model.Isomorphic (q.obj x) (q'.obj x) :=
  MarkedDG.EquivalentArrows.obj_iso e _

end EquivalentArrows

def CommutesUpToIso (q : Multimap X Y) (p : Multimap X' Y') (f : ∀ i, X i ⟶ X' i) (g : Y ⟶ Y') :=
  (q.post g).EquivalentArrows (p.pre f)

namespace CommutesUpToIso
variable {q : Multimap X Y} {q' : Multimap X' Y'} {q'' : Multimap X'' Y''}
  {f : ∀ i, X i ⟶ X' i} {g : Y ⟶ Y'}

lemma of_commSquare (e : q.CommSquare q' f g) : CommutesUpToIso q q' f g :=
  EquivalentArrows.of_eq e

lemma congr (e : CommutesUpToIso q q' f g) {f' g'}
    (hf : ∀ i, MarkedDG.EquivalentArrows (f i) (f' i)) (hg : MarkedDG.EquivalentArrows g g') :
    CommutesUpToIso q q' f' g' :=
  ((EquivalentArrows.refl q).post hg.symm).trans (EquivalentArrows.trans e
      ((EquivalentArrows.refl q').pre hf))

lemma var [Subsingleton I] (f : ∀ i, X i ⟶ X' i) (i : I) :
    CommutesUpToIso (Multimap.var X i) (Multimap.var X' i) f (f i) :=
  EquivalentArrows.of_eq (by apply ext_eval; intros; simp)

variable {f' : ∀ i, X' i ⟶ X'' i} {g' : Y' ⟶ Y''}

private lemma iff_comp (e : CommutesUpToIso q q' f g) :
    CommutesUpToIso q q'' (fun i => f i ≫ f' i) (g ≫ g') ↔
      EquivalentArrows ((q'.post g').pre f) ((q''.pre f').pre f) := by
  have left : EquivalentArrows (q.post (g ≫ g')) ((q'.post g').pre f) := by
    refine EquivalentArrows.trans (EquivalentArrows.of_eq ?_)
      ((EquivalentArrows.post e (MarkedDG.EquivalentArrows.refl g')).trans (EquivalentArrows.of_eq ?_)) <;>
      apply ext_eval <;> intros <;> simp
  have right : q''.pre (fun i => f i ≫ f' i) = (q''.pre f').pre f := by
    apply ext_eval; intros; simp
  rw [CommutesUpToIso, right]
  exact ⟨left.symm.trans, left.trans⟩

lemma comp (e : CommutesUpToIso q q' f g) (d : CommutesUpToIso q' q'' f' g') :
    CommutesUpToIso q q'' (fun i => f i ≫ f' i) (g ≫ g') :=
  e.iff_comp.mpr (EquivalentArrows.pre d fun _ => .refl _)

/-- Test a square after precomposing with a Morita square. -/
lemma descend (e : CommutesUpToIso q q' f g) (hf : ∀ i, MarkedDG.Morita (f i))
    (d : CommutesUpToIso q q'' (fun i => f i ≫ f' i) (g ≫ g')) :
    CommutesUpToIso q' q'' f' g' :=
  (morita_tensorMap hf).cancel (e.iff_comp.mp d)

lemma extend (q : Multimap X Y) (hf : ∀ i, MarkedDG.Morita (f i))
    (g : Y ⟶ Y') (d : Y'.model.IsComplete) :
    ∃ q', CommutesUpToIso q q' f g :=
  let ⟨b, h⟩ := (morita_tensorMap hf).extend d (q.post g).hom
  ⟨⟨b⟩, h.symm⟩

lemma unique (e : CommutesUpToIso q q' f g) {p : Multimap X' Y'}
    (d : CommutesUpToIso q p f g) (hf : ∀ i, MarkedDG.Morita (f i)) :
    EquivalentArrows q' p :=
  (morita_tensorMap hf).cancel ((EquivalentArrows.symm e).trans d)

lemma unary {U U' : Unit → MarkedDG} {a : ∀ i, U i ⟶ U' i}
    {q : Multimap U Y} {p : Multimap U' Y'} (e : CommutesUpToIso q p a g) :
    MarkedDG.EquivalentArrows (q.unary ≫ g) (a () ≫ p.unary) := by
  rw [← post_unary, ← pre_unary]
  exact EquivalentArrows.unary e

lemma binary {U U' : Bool → MarkedDG} {a : ∀ i, U i ⟶ U' i}
    {q : Multimap U Y} {p : Multimap U' Y'} (e : CommutesUpToIso q p a g) :
    MarkedDG.EquivalentArrows (q.binary ≫ g) ((a false ⊗ₘ a true) ≫ p.binary) := by
  rw [← post_binary, ← pre_binary]
  exact EquivalentArrows.binary e

lemma obj_iso (e : CommutesUpToIso q q' f g) (x : ∀ i, (X i).Obj) :
    Y'.model.Isomorphic (g.obj (q.obj x)) (q'.obj (fun i => (f i).obj (x i))) := by
  rw [← post_obj, ← pre_obj]
  exact EquivalentArrows.obj_iso e x

lemma subst {T T' : J → MarkedDG} {a : ∀ i, T i ⟶ T' i}
    {L : I → Type} [∀ i, Finite (L i)] {r : ∀ i, L i → J}
    {p : ∀ i, Multimap (fun k => T (r i k)) (X i)}
    {p' : ∀ i, Multimap (fun k => T' (r i k)) (X' i)}
    (e : CommutesUpToIso q q' f g)
    (d : ∀ i, CommutesUpToIso (p i) (p' i) (fun k => a (r i k)) (f i)) (h : Split r) :
    CommutesUpToIso (q.subst r p h) (q'.subst r p' h) a g := by
  have h₁ := EquivalentArrows.subst e (fun i => EquivalentArrows.refl (p i)) h
  have h₂ := EquivalentArrows.subst (T := T) (EquivalentArrows.refl q') d h
  refine EquivalentArrows.trans (EquivalentArrows.of_eq ?_)
    (h₁.trans ((EquivalentArrows.of_eq ?_).trans
    (h₂.trans (EquivalentArrows.of_eq ?_)))) <;> apply ext_eval <;> intros <;> simp

end CommutesUpToIso
end Multimap

namespace IndexedTensor

variable (B : IndexedTensor X)

def atLabel {s : Set I} (z : (B.diagram.obj s).Obj) (i : I) (hi : i ∈ s) : (X i).Obj :=
  (B.singletonIso i).hom.obj ((B.diagram.decompose (.singleton hi)).obj z).1

lemma atLabel_input (x : ∀ i, (X i).Obj) {s} (i : I) (hi : i ∈ s) :
    B.atLabel ((B.input (F := MarkedDG.objectLabels) x).get s) i hi = x i := by
  have h := (B.input (F := MarkedDG.objectLabels) x).decompose (.singleton hi)
  rw [MarkedDG.objectLabels_map] at h
  rw [atLabel, h]
  exact B.input_var (F := MarkedDG.objectLabels) x i

open Classical in
/-- If a padding tuple exists, every partial label is represented. -/
lemma exists_input_labels (pad : ∀ i, (X i).Obj)
    (s : Set I) (z : (B.diagram.obj s).Obj) :
    ∃ x, (B.input (F := MarkedDG.objectLabels) x).get s = z := by
  induction s using (wellFounded_lt (α := Set I)).induction with
  | h s ih =>
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,hi⟩
    · exact ⟨pad, MarkedDG.objectLabels.map_injective B.diagram.unit.hom rfl⟩
    have p := DisjointUnion.singleton hi
    let w := MarkedDG.objectLabels.map (B.diagram.decompose p) z
    obtain ⟨x, hx⟩ := ih _ (Set.sdiff_singleton_ssubset.mpr hi) w.2
    let y := Function.update x i ((B.singletonIso i).hom.obj w.1)
    have := B.strong p
    refine ⟨y, MarkedDG.objectLabels.map_injective (B.diagram.decompose p) ?_⟩
    rw [LaxLabels.Input.decompose]
    refine Prod.ext ?_ ?_
    · apply MarkedDG.objectLabels.map_injective (B.singletonIso i).hom
      have h := B.input_var (F := MarkedDG.objectLabels) y i
      have e : y i = _ := Function.update_self ..
      exact h.trans e
    · change (B.input (F := MarkedDG.objectLabels) y).get _ = w.2
      rw [← hx]
      apply B.get_congr
      intro j hj
      rw [input_var, input_var]
      exact Function.update_of_ne hj.2 _ _

lemma bijective_labels :
    Function.Bijective (fun x => (B.input (F := MarkedDG.objectLabels) x).get Set.univ) := by
  constructor
  · intro x y h
    funext i
    rw [← B.atLabel_input x i (Set.mem_univ _), ← B.atLabel_input y i (Set.mem_univ _)]
    exact congrArg (fun z => B.atLabel z i (Set.mem_univ _)) h
  · intro z
    exact B.exists_input_labels (fun i => B.atLabel z i trivial) _ _

end IndexedTensor

namespace Multimap

/-- Tuple of labels yields a label on the tensor. -/
abbrev tensorObject (X : I → MarkedDG) (x : ∀ i, (X i).Obj) : (tensorObj X).Obj :=
  ((IndexedTensor.choose X).input (F := MarkedDG.objectLabels) x).get Set.univ

lemma tensorObject_bijective : Function.Bijective (tensorObject X) :=
  IndexedTensor.bijective_labels _

lemma obj_hom (q : Multimap X Y) (x : ∀ i, (X i).Obj) :
    q.hom.obj (tensorObject X x) = q.obj x := rfl

end Multimap

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.Multimap

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set _root_.CategoryTheory MarkedDG

variable {I : Type} [Finite I] {X : I → MarkedDG}
variable {Y Z : MarkedDG} {M : Type}

/-- Send generators through an arrow with generating image. -/
theorem fill {a : M → Y.Obj} (h : Y.model.Generates a) {f : Y ⟶ Z}
    (g : Z.model.Generates f.obj) : Z.model.Generates (f.obj ∘ a) :=
  BigradedDG.Morita.BundledCategory.generates_iff.mpr fun z => (g.builtFrom z).bind (by
    rintro _ ⟨i, rfl⟩
    refine (h.builtFrom i).map f.modelOp ?_
    rintro _ ⟨j, rfl⟩
    exact .of ⟨j, rfl⟩)

variable {L : I → Type} {a : ∀ i, L i → (X i).Obj}

private lemma stages (gen : ∀ i, (X i).model.Generates (a i))
    (B : IndexedTensor X) (s : Set I) :
    ∃ (U : Type) (w : U → (B.diagram.obj s).Obj),
      (B.diagram.obj s).model.Generates w ∧
      ∀ u, ∃ d : (∀ i ∈ s, L i), ∀ x : (∀ i, L i),
        (∀ i (h : i ∈ s), x i = d i h) →
        (B.input (F := objectLabels) (fun i => a i (x i))).get s = w u := by
  classical
  induction s using (wellFounded_lt (α := Set I)).induction with
  | h s ih =>
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,hi⟩
    · refine ⟨_, _, (morita_of_iso B.diagram.unit.inv).generates,
        fun u => ⟨fun _ h => False.elim h, fun x _ => ?_⟩⟩
      change _ = objectLabels.map B.diagram.unit.inv objectLabels.unit
      rw [← (B.input (F := objectLabels) (fun i => a i (x i))).unit, LaxLabels.map_hom_inv]
    obtain ⟨U, v, g, hv⟩ := ih _ (Set.sdiff_singleton_ssubset.mpr hi)
    have p := DisjointUnion.singleton hi
    let e := B.diagram.decompose p
    have _iso : IsIso e := B.strong p
    refine ⟨_, _, fill (tensor_generates
      (fill (gen i) (morita_of_iso (B.singletonIso i).inv).generates) g)
      (morita_of_iso (inv e)).generates, ?_⟩
    rintro ⟨y, u⟩
    obtain ⟨d, h⟩ := hv u
    refine ⟨fun j hj => if h : j = i then h.symm ▸ y else d j ⟨hj, h⟩, fun x hx => ?_⟩
    apply objectLabels.map_injective e
    unfold e
    rw [LaxLabels.Input.decompose, B.get_singleton, B.input_var]
    rw [h x (fun j hj => (hx j hj.1).trans (dite_eq_right (show j ≠ i from hj.2))),
      show x i = y from (hx i hi).trans (dite_eq_left (show i = i from rfl))]
    exact (objectLabels.map_inv_hom (asIso e) _).symm

theorem generates (q : Multimap X Y)
    (g : Y.model.Generates q.hom.obj)
    (gen : ∀ i, (X i).model.Generates (a i)) :
    Y.model.Generates (fun x : (∀ i, L i) => q.obj (fun i => a i (x i))) := by
  obtain ⟨_, _, h, w⟩ := stages gen (IndexedTensor.choose X) Set.univ
  refine BigradedDG.Morita.BundledCategory.generates_iff.mpr fun y => ((fill h g).builtFrom y).mono
    ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨d, k⟩ := w u
  exact ⟨fun i => d i trivial, congrArg q.hom.obj (k _ (fun _ _ => rfl))⟩

end

end OAI.CategoryTheory.DG.Multimap
