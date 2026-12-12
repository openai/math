import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.SplitRestriction
import OAI.Geometry.ExoticSphere.SlotAction.LinearGrammar

/-!
Nullary operations label the objects of a DG diagram and give an equivalent diagram when the labels
are exhaustive.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category DG MonoidalCategory
universe u v
attribute [local instance] DGCat.relativeDK

namespace DGCat
variable {A B C : DG.DGCat} {I J : Type}

abbrev induced (s : I → A.Obj) : DGCat :=
  ((BigradedDG.Morita.IndexedCategory.ofCategory A).restrict s).toCategory

/-- Its inclusion. -/
def inducedInclusion (s : I → A.Obj) : induced s ⟶ A where
  obj := s
  map i j := 𝟙 (A.homComplex (s i) (s j))
  map_comp _ _ := rfl
  map_unit _ := rfl

def liftToInduced (s : I → A.Obj) (f : B ⟶ A)
    (r : B.Obj → I) (e : ∀ x, f.obj x = s (r x)) :
    B ⟶ induced s where
  obj := r
  map a b := on f (e a) (e b)
  map_comp := on_mul _ _ _ _
  map_unit _ := on_unit _ _

@[reassoc] lemma liftToInduced_point (s : I → A.Obj) (f : B ⟶ A)
    (r : B.Obj → I) (e : ∀ x, f.obj x = s (r x)) :
    liftToInduced s f r e ≫ inducedInclusion s = f := by
  symm
  refine hom_ext e fun _ _ => ?_
  rfl

lemma inducedInclusion_tensor (s : I → A.Obj) (t : J → B.Obj) :
    inducedInclusion s ⊗ₘ inducedInclusion t =
      inducedInclusion (A := A ⊗ B) (Prod.map s t) := by
  refine hom_ext (fun _ => rfl) fun i j => ?_
  exact id_tensorHom_id (A.homComplex (s i.1) (s j.1)) (B.homComplex (t i.2) (t j.2))

lemma inducedInclusion_ext (s : I → A.Obj) {f g : B ⟶ induced s}
    (obj : ∀ a, f.obj a = g.obj a)
    (sq : f ≫ inducedInclusion s = g ≫ inducedInclusion s) : f = g := by
  refine hom_ext obj fun i j => ?_
  have aux : on f (obj i) (obj j) ≫ on (inducedInclusion s) rfl rfl =
      on g rfl rfl ≫ on (inducedInclusion s) (a := g.obj i) (b := g.obj j) rfl rfl := by
    rw [on_comp, on_comp]
    exact on_congr sq ..
  exact aux

lemma qff_inducedInclusion (s : I → A.Obj) : QuasiFullyFaithful (inducedInclusion s) :=
  fun i j => ((weakEq_dk (𝟙 (induced s))).mp (by exact WeakEq.id _)).1 i j

lemma iso_inducedInclusion (s : I → A.Obj) (h : Function.Bijective s) :
    IsIso (inducedInclusion s) := by
  apply iso_of _ h
  rintro _ _ _ _ rfl rfl
  exact CategoryTheory.IsIso.id _

end DGCat

universe w z'
open _root_.OAI.CategoryTheory.DG.DGCat

/-- A type-small set of nullary names represented by a blank. -/
class HasObjectLabels (T : Type u) [Category.{v} T] [HasProjections T] where
  Labels (x : T) : Type
  baseObj : T
  empty_baseObj : IsEmpty (Slot baseObj)
  mapLabel {x y : T} (f : x ⟶ y) : Labels x → Labels y
  ofLabel {x : T} : Labels x → (baseObj ⟶ x)
  ofLabel_mapLabel {x y : T} (f : x ⟶ y) (n : Labels x) : ofLabel (mapLabel f n) = ofLabel n ≫ f
  ofLabel_bijective (x : T) : Function.Bijective (ofLabel (x := x))
  unique_labels {x : T} (e : IsEmpty (Slot x)) : Nonempty (Unique (Labels x))

namespace HasObjectLabels
variable {T : Type u} [Category.{v} T] [HasProjections T] [HasObjectLabels T] {x y z : T}
variable (F : SplitDiagram T DG.DGCat)

lemma active_ofLabel (n : Labels x) : Active (ofLabel n) :=
  Active.of_isEmpty (empty_baseObj (T := T))

lemma mapLabel_id (n : Labels x) : mapLabel (𝟙 _) n = n :=
  (ofLabel_bijective _).1 (by rw [ofLabel_mapLabel, comp_id])

lemma mapLabel_comp (f : x ⟶ y) (g : y ⟶ z) (n : Labels x) :
    mapLabel (f ≫ g) n = mapLabel g (mapLabel f n) :=
  (ofLabel_bijective _).1 (by rw [ofLabel_mapLabel, ofLabel_mapLabel, ofLabel_mapLabel, assoc])

lemma mapLabel_ofLabel (n : Labels x) (i : Labels (baseObj (T := T))) :
    mapLabel (ofLabel n) i = n := by
  let := (unique_labels (empty_baseObj (T := T))).some
  obtain ⟨d, e⟩ := (ofLabel_bijective _).2 (𝟙 (baseObj (T := T)))
  cases Subsingleton.elim i d
  exact (ofLabel_bijective _).1 (by rw [ofLabel_mapLabel, e, id_comp])

def mark {x : T} (n : Labels x) : (F.obj x).Obj :=
  (F.map (active_ofLabel n)).obj ((F.unit (empty_baseObj (T := T))).inv.obj ())

lemma map_mark {f : x ⟶ y} (hf : Active f) (n : Labels x) :
    (F.map hf).obj (mark F n) = mark F (mapLabel f n) := by
  unfold mark
  exact obj_congr (show (F.map (active_ofLabel n)) ≫ F.map hf =
      F.map (active_ofLabel (mapLabel f n)) from by
    rw [← F.map_comp]
    simp [ofLabel_mapLabel]) _

omit [HasObjectLabels T] in
lemma unique_obj (he : IsEmpty (Slot x)) :
    Nonempty (Unique (F.obj x).Obj) :=
  letI : Unique (𝟙_ DG.DGCat).Obj := inferInstanceAs (Unique Unit)
  ⟨(Equiv.ofBijective (F.unit he).hom.obj (obj_bijective _)).unique⟩

variable {p : x ⟶ y} {q : x ⟶ z}

lemma split_mark (c : Cuts p q) (n : Labels x) :
    (F.split c).obj (mark F n) =
      (mark F (mapLabel p n), mark F (mapLabel q n)) := by
  let := (unique_obj F (empty_baseObj (T := T))).some
  have d : Cuts (𝟙 (baseObj (T := T))) (𝟙 (baseObj (T := T))) :=
    ⟨proj_id _, proj_id _, Set.ext fun e => ((empty_baseObj (T := T)).false e).elim⟩
  have e := obj_congr (F.natural d c (active_ofLabel n) (active_ofLabel (mapLabel p n))
    (active_ofLabel (mapLabel q n)) (by rw [id_comp,ofLabel_mapLabel]) (by rw [id_comp,ofLabel_mapLabel]))
    ((F.unit (empty_baseObj (T := T))).inv.obj ())
  exact e.trans (Prod.ext (congrArg (F.map (active_ofLabel (mapLabel p n))).obj
    (Subsingleton.elim ..)) (congrArg (F.map (active_ofLabel (mapLabel q n))).obj
    (Subsingleton.elim ..)))

lemma mark_natural {F G : SplitDiagram T DG.DGCat} (e : F ⟶ G) (n : Labels x) :
    (e.app x).obj (mark F n) = mark G n := by
  let := (unique_obj G (empty_baseObj (T := T))).some
  exact (obj_congr (e.natural (active_ofLabel n))
    ((F.unit (empty_baseObj (T := T))).inv.obj ())).trans
    (congrArg (G.map (active_ofLabel n)).obj (Subsingleton.elim ..))

/-- The dg category of names. -/
def labelledCat (x : T) : BigradedDG.Morita.IndexedCategory (Labels x) :=
  (BigradedDG.Morita.IndexedCategory.ofCategory (F.obj x)).restrict (mark F)

def inclusion (x : T) : (labelledCat F x).toCategory ⟶ F.obj x :=
  inducedInclusion (mark F)

lemma inclusion_iso (he : IsEmpty (Slot x)) : IsIso (inclusion F x) := by
  let := (unique_obj F he).some
  let := (unique_labels he).some
  exact iso_inducedInclusion _ ⟨fun _ _ _ => Subsingleton.elim ..,
    fun _ => ⟨default, Subsingleton.elim ..⟩⟩

def labelledCatMap {f : x ⟶ y} (hf : Active f) :
    (labelledCat F x).toCategory ⟶ (labelledCat F y).toCategory :=
  liftToInduced _ (inclusion F x ≫ F.map hf) (mapLabel f) (map_mark F hf)

def labelledCatSplit (c : Cuts p q) :
    (labelledCat F x).toCategory ⟶ (labelledCat F y).toCategory ⊗ (labelledCat F z).toCategory :=
  liftToInduced (A := F.obj y ⊗ F.obj z) (Prod.map (mark F) (mark F)) (inclusion F x ≫ F.split c)
    (fun n => (mapLabel p n, mapLabel q n)) (split_mark F c)

def labelledCatUnit (he : IsEmpty (Slot x)) :
    (labelledCat F x).toCategory ≅ 𝟙_ DGCat :=
  letI := inclusion_iso F he
  asIso (inclusion F x) ≪≫ F.unit he

@[reassoc] lemma labelledCatMap_inclusion {f : x ⟶ y} (hf : Active f) :
    labelledCatMap F hf ≫ inclusion F y = inclusion F x ≫ F.map hf :=
  liftToInduced_point ..

@[reassoc] lemma labelledCatSplit_inclusion (c : Cuts p q) :
    labelledCatSplit F c ≫ (inclusion F y ⊗ₘ inclusion F z) = inclusion F x ≫ F.split c := by
  unfold inclusion
  rw [inducedInclusion_tensor]
  exact liftToInduced_point ..

lemma labelledCatUnit_hom (he : IsEmpty (Slot x)) :
    (labelledCatUnit F he).hom = inclusion F x ≫ (F.unit he).hom := rfl

lemma labelledCat_ext {A : DG.DGCat} {f g : A ⟶ (labelledCat F x).toCategory}
    (obj : ∀ n, f.obj n = g.obj n)
    (sq : f ≫ inclusion F x = g ≫ inclusion F x) : f = g :=
  inducedInclusion_ext _ obj sq

lemma labelledCat_ext₂ {A : DG.DGCat} {f g : A ⟶ (labelledCat F x).toCategory ⊗
      (labelledCat F y).toCategory}
    (obj : ∀ n, f.obj n = g.obj n)
    (sq : f ≫ (inclusion F x ⊗ₘ inclusion F y) = g ≫ (inclusion F x ⊗ₘ inclusion F y)) :
    f = g := by
  unfold inclusion at sq
  rw [inducedInclusion_tensor] at sq
  exact inducedInclusion_ext _ obj sq

lemma labelledCat_ext₃ {A : DG.DGCat} {f g : A ⟶
    (labelledCat F x).toCategory ⊗ (labelledCat F y).toCategory ⊗ (labelledCat F z).toCategory}
    (obj : ∀ n, f.obj n = g.obj n)
    (sq : f ≫ (inclusion F x ⊗ₘ inclusion F y ⊗ₘ inclusion F z) = g ≫
        (inclusion F x ⊗ₘ inclusion F y ⊗ₘ inclusion F z)) :
    f = g := by
  unfold inclusion at sq
  rw [inducedInclusion_tensor, inducedInclusion_tensor] at sq
  exact inducedInclusion_ext _ obj sq

lemma labelledCat_coassoc {a b c ab bc : T} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h0 : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
      (f : Cuts i h0) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h0) :
    labelledCatSplit F f ≫ labelledCatSplit F d ▷ _ ≫ (α_ _ _ _).hom =
      labelledCatSplit F g ≫ _ ◁ labelledCatSplit F e := by
  apply labelledCat_ext₃
  · intro n
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (mapLabel_comp _ _ n).symm.trans (congrArg (mapLabel · n) e₁)
    · exact ((mapLabel_comp _ _ n).symm.trans (congrArg (mapLabel · n) e₂)).trans (mapLabel_comp ..)
    · exact (congrArg (mapLabel · n) e₃.symm).trans (mapLabel_comp ..)
  · rw [assoc, assoc, assoc, ← associator_naturality,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom,
      labelledCatSplit_inclusion, labelledCatSplit_inclusion,
      ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft,
      labelledCatSplit_inclusion_assoc, labelledCatSplit_inclusion_assoc, F.coassoc d e f g e₁ e₂ e₃]

def labelledDiagram : SplitDiagram T DG.DGCat where
  obj x := (labelledCat F x).toCategory
  map := labelledCatMap F
  map_id x := labelledCat_ext F (fun n => mapLabel_id n) (by rw [labelledCatMap_inclusion, F.map_id, comp_id, id_comp])
  map_comp hf hg := labelledCat_ext F (fun n => mapLabel_comp _ _ n) (by
    rw [assoc, labelledCatMap_inclusion, labelledCatMap_inclusion, labelledCatMap_inclusion_assoc, F.map_comp])
  unit := labelledCatUnit F
  unit_natural hf hx hy := by
    rw [labelledCatUnit_hom, labelledCatUnit_hom, labelledCatMap_inclusion_assoc,
        F.unit_natural hf hx hy]
  split := labelledCatSplit F
  natural cx cy hf hl hr el er := by
    apply labelledCat_ext₂
    · intro n
      refine Prod.ext ?_ ?_
      · exact ((mapLabel_comp _ _ n).symm.trans (congrArg (mapLabel · n) el)).trans
          (mapLabel_comp ..)
      · exact ((mapLabel_comp _ _ n).symm.trans (congrArg (mapLabel · n) er)).trans
          (mapLabel_comp ..)
    · rw [assoc, assoc, tensorHom_comp_tensorHom, labelledCatMap_inclusion,
          labelledCatMap_inclusion,
        ← tensorHom_comp_tensorHom, labelledCatSplit_inclusion, labelledCatSplit_inclusion_assoc, labelledCatMap_inclusion_assoc,
        F.natural cx cy hf hl hr el er]
  flip c := labelledCat_ext₂ F (fun _ => rfl) (by
    rw [assoc, ← BraidedCategory.braiding_naturality, labelledCatSplit_inclusion, labelledCatSplit_inclusion_assoc, F.flip])
  cons c eq he := by
    rw [← cancel_mono (λ_ _).hom, Iso.inv_hom_id]
    apply labelledCat_ext
    · cases eq; intro n; exact mapLabel_id n
    · rw [assoc, assoc, ← leftUnitor_naturality,
        ← id_tensorHom, whiskerRight_comp_tensorHom_assoc,
        comp_id, labelledCatUnit_hom,
        ← tensorHom_comp_whiskerRight_assoc, labelledCatSplit_inclusion_assoc,
        F.cons_assoc c eq he, Iso.inv_hom_id, comp_id, id_comp]
  coassoc := labelledCat_coassoc F

def labelInclusion : labelledDiagram F ⟶ F where
  app := inclusion F
  natural := labelledCatMap_inclusion F
  unit _ := rfl
  split c := (labelledCatSplit_inclusion F c).symm

lemma labelledDiagram_mark (n : Labels x) : mark (labelledDiagram F) n = n := by
  exact mapLabel_ofLabel n _

lemma labelledDiagram_map_obj {f : x ⟶ y} (hf : Active f) (n : Labels x) :
    ((labelledDiagram F).map hf).obj n = mapLabel f n := rfl

lemma labelledDiagram_split_obj (c : Cuts p q) (n : Labels x) :
    ((labelledDiagram F).split c).obj n = (mapLabel p n, mapLabel q n) := rfl

lemma labelInclusion_obj (n : Labels x) : ((labelInclusion F).app x).obj n = mark F n := rfl

lemma labelInclusion_ext {A : DG.DGCat} {f g : A ⟶ (labelledDiagram F).obj x}
    (obj : ∀ n, f.obj n = g.obj n)
    (sq : f ≫ (labelInclusion F).app x = g ≫ (labelInclusion F).app x) : f = g :=
  labelledCat_ext F obj sq

lemma labelInclusion_ext₂ {A : DG.DGCat} {f g : A ⟶ (labelledDiagram F).obj x ⊗
      (labelledDiagram F).obj y}
    (obj : ∀ n, f.obj n = g.obj n)
    (sq : f ≫ ((labelInclusion F).app x ⊗ₘ (labelInclusion F).app y) =
      g ≫ ((labelInclusion F).app x ⊗ₘ (labelInclusion F).app y)) : f = g :=
  labelledCat_ext₂ F obj sq

variable {S : Type w} [Category.{z'} S] [HasProjections S] [HasObjectLabels S] {R : T ⥤ S}

structure Relabelling (R : T ⥤ S) where
  go {x : T} : Labels x → Labels (R.obj x)
  nat {x y : T} (f : x ⟶ y) (n : Labels x) :
    mapLabel (R.map f) (go n) = go (mapLabel f n)

def Relabelling.id (T : Type u) [Category.{v} T] [HasProjections T] [HasObjectLabels T] :
    Relabelling (𝟭 T) :=
  ⟨fun n => n, fun _ _ => rfl⟩

lemma mark_pull (s : PreservesCuts R) (r : Relabelling R)
    (G : SplitDiagram S DG.DGCat) (n : Labels x) :
    mark (s.pullObj G) n = mark G (r.go n) := by
  let := (unique_obj G (s.blank _ (empty_baseObj (T := T)))).some
  let i : Labels (baseObj (T := T)) := (unique_labels (empty_baseObj (T := T))).some.default
  calc
    _ = (G.map (s.active (active_ofLabel n))).obj (mark G (r.go i)) :=
      congrArg ((G.map _).obj) (Subsingleton.elim _ _)
    _ = _ := by rw [map_mark,r.nat,mapLabel_ofLabel]

namespace Relabelling
variable {F} (r : Relabelling R) (s : PreservesCuts R) {G : SplitDiagram S DG.DGCat}
variable (f : F ⟶ s.pullObj G)

/-- Restriction preserves names. -/
def sendApp (x : T) : (labelledDiagram F).obj x ⟶ (labelledDiagram G).obj (R.obj x) :=
  liftToInduced _ ((labelInclusion F).app x ≫ f.app x) r.go
    (fun n => (mark_natural f n).trans (mark_pull s r G n))

@[reassoc] lemma sendApp_inclusion (x : T) :
    sendApp r s f x ≫ (labelInclusion G).app _ = (labelInclusion F).app x ≫ f.app x :=
  liftToInduced_point ..

def send : labelledDiagram F ⟶ s.pullObj (labelledDiagram G) where
  app := sendApp r s f
  natural {x y g} hg := by
    change _ = sendApp r s f x ≫ (labelledDiagram G).map (s.active hg)
    refine labelInclusion_ext G (fun _ => (r.nat ..).symm) ?_
    rw [assoc, assoc, sendApp_inclusion, (labelInclusion G).natural,
      sendApp_inclusion_assoc, (labelInclusion F).natural_assoc]
    rw [f.natural]
    rfl
  unit he := by
    change _ ≫ ((labelledDiagram G).unit (s.blank _ he)).hom = _
    rw [← (labelInclusion G).unit, sendApp_inclusion_assoc]
    exact (congrArg (_ ≫ ·) (f.unit he)).trans ((labelInclusion F).unit he)
  split c := by
    change _ ≫ (labelledDiagram G).split (s.cuts c) = _
    refine labelInclusion_ext₂ G (fun _ => Prod.ext (r.nat ..) (r.nat ..)) ?_
    rw [assoc, assoc, tensorHom_comp_tensorHom, sendApp_inclusion, sendApp_inclusion,
      ← tensorHom_comp_tensorHom, ← (labelInclusion F).split_assoc, ← (labelInclusion G).split,
      sendApp_inclusion_assoc, ← f.split]
    rfl

lemma send_inclusion :
    send r s f ≫ (s.pull DG.DGCat).map (labelInclusion G) = labelInclusion F ≫ f :=
  SplitDiagram.Hom.ext (funext (sendApp_inclusion r s f))

lemma send_on (i j : Labels x) : ((send r s f).app x).map i j =
    on (f.app x)
      ((mark_natural f i).trans (mark_pull s r G i))
      ((mark_natural f j).trans (mark_pull s r G j)) := by
  let a := (mark_natural f i).trans (mark_pull s r G i)
  let b := (mark_natural f j).trans (mark_pull s r G j)
  exact (on_comp ((labelInclusion F).app x) (f.app x) (a := i) (b := j) rfl rfl a b).symm

lemma qff_send_app {x : T} (h : QuasiFullyFaithful (f.app x)) :
    QuasiFullyFaithful ((send r s f).app x) := by
  intro i j
  rw [send_on]
  exact h.on _ _

end Relabelling

variable {F} {F' : SplitDiagram T DG.DGCat}

def labelledDiagramMap (f : F ⟶ F') : labelledDiagram F ⟶ labelledDiagram F' :=
  (Relabelling.id T).send (G := F') (PreservesCuts.id _) f

@[reassoc] lemma labelledDiagramMap_labelInclusion (f : F ⟶ F') :
    labelledDiagramMap f ≫ labelInclusion F' = labelInclusion F ≫ f :=
  (Relabelling.id T).send_inclusion (G := F') (PreservesCuts.id _) f

lemma labelledDiagramMap_obj (f : F ⟶ F') (n : Labels x) :
    ((labelledDiagramMap f).app x).obj n = n := rfl

lemma qff_labelledDiagramMap {f : F ⟶ F'} (hff : QuasiFullyFaithful (f.app x)) :
    QuasiFullyFaithful ((labelledDiagramMap f).app x) :=
  (Relabelling.id T).qff_send_app (G := F') (PreservesCuts.id _) f hff

lemma labelledDiagram_ext {e d : F' ⟶ labelledDiagram F}
    (obj : ∀ x n, (e.app x).obj n = (d.app x).obj n)
    (sq : e ≫ labelInclusion F = d ≫ labelInclusion F) : e = d := by
  refine SplitDiagram.Hom.ext (funext fun x => labelInclusion_ext F (obj x) ?_)
  exact congrArg (fun a => SplitDiagram.Hom.app a x) sq

lemma labelledDiagramMap_id (F : SplitDiagram T DG.DGCat) :
    labelledDiagramMap (𝟙 F) = 𝟙 (labelledDiagram F) :=
  labelledDiagram_ext (fun _ _ => rfl) (by rw [labelledDiagramMap_labelInclusion, comp_id, id_comp])

lemma labelledDiagramMap_comp {G : SplitDiagram T DG.DGCat} (f : F ⟶ G) (g : G ⟶ F') :
    labelledDiagramMap (f ≫ g) = labelledDiagramMap f ≫ labelledDiagramMap g :=
  labelledDiagram_ext (fun _ _ => rfl)
    (by rw [labelledDiagramMap_labelInclusion, assoc, labelledDiagramMap_labelInclusion, labelledDiagramMap_labelInclusion_assoc])

def labelledDiagramFunctor (T : Type u) [Category.{v} T] [HasProjections T] [HasObjectLabels T] :
    SplitDiagram T DG.DGCat ⥤ SplitDiagram T DG.DGCat where
  obj := labelledDiagram
  map := labelledDiagramMap
  map_id := labelledDiagramMap_id
  map_comp := labelledDiagramMap_comp

def labelInclusionNat (T : Type u) [Category.{v} T] [HasProjections T] [HasObjectLabels T] :
    labelledDiagramFunctor T ⟶ 𝟭 (SplitDiagram T DG.DGCat) where
  app := labelInclusion
  naturality _ _ := labelledDiagramMap_labelInclusion

variable (F)

def LabelsEssSurj : Prop :=
  ∀ (x : T) (a : (F.obj x).Obj), ∃ n, (F.obj x).bundled.Isomorphic (mark F n) a

/-- Pointer weak equivalence only tests names cover. -/
lemma weakEq_labelInclusion : WeakEq (labelInclusion F) ↔ LabelsEssSurj F :=
  ⟨fun h x => (h x).2, fun h x => ⟨qff_inducedInclusion _, h x⟩⟩

lemma pop_labelledDiagram : LabelsEssSurj (labelledDiagram F) := by
  intro x a
  refine ⟨a, ?_⟩
  rw [labelledDiagram_mark]
  exact ⟨HCategory.toIso (Iso.refl (HCategory.mk a))⟩

lemma homotopical_labelledDiagram (T : Type u) [Category.{v} T] [HasProjections T]
    [HasObjectLabels T] :
    Homotopical (labelledDiagramFunctor T) := by
  intro F G f hf x
  exact ⟨qff_labelledDiagramMap (hf x).1,
    fun a => ⟨a, ⟨HCategory.toIso (Iso.refl (HCategory.mk a))⟩⟩⟩

abbrev byBaseObj {J : Type u} [Category.{0} J] [HasProjections J]
    (o : J) (e : IsEmpty (Slot o))
    (u : ∀ x : J, IsEmpty (Slot x) → Nonempty (Unique (o ⟶ x))) :
    HasObjectLabels J where
  Labels x := o ⟶ x
  baseObj := o
  empty_baseObj := e
  mapLabel f n := n ≫ f
  ofLabel n := n
  ofLabel_mapLabel _ _ := rfl
  ofLabel_bijective _ := Function.bijective_id
  unique_labels := u _

end HasObjectLabels

end

end OAI.CategoryTheory.DG

/-! A singleton arrow and a strict object naming convention. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open SubstitutionSystem
universe u v

variable {C : Type u} [SubstitutionSystem.{v} C]
variable {x y : TermContext C} {c : C}

/-- A term as arrow to a singleton. -/
def termArrow (t : Term x c) : x ⟶ ctx⟦c⟧ :=
  ⟨Fin.cases t (fun i => Fin.elim0 i),
    fun {_ _ _} _ _ => Subsingleton.elim (α := Fin 1) ..⟩

lemma termArrow_eq (t : Term x c) (f : x ⟶ ctx⟦c⟧) :
    termArrow t = f ↔ t = f.term (0 : Fin 1) :=
  ⟨fun h => congrArg (fun g => g.term (0 : Fin 1)) h,
    fun h => TermContext.hom_ext <| by
      intro i
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      exact h⟩

lemma termArrow_comp (t : Term x c) (f : y ⟶ x) :
    termArrow (sub t f.term f.apart) = f ≫ termArrow t :=
  (termArrow_eq ..).mpr rfl

lemma active_termArrow (t : Term x c) (h : used t = Set.univ) :
    Active (termArrow t) :=
  (TermContext.active_iff _).mpr (fun i => ⟨(0 : Fin 1), show i ∈ used t from
    h ▸ Set.mem_univ _⟩)

lemma termArrow_nil (t : Term ctx⟦⟧ c) :
    Active (termArrow t) :=
  Active.of_isEmpty (inferInstanceAs (IsEmpty (Fin 0)))

namespace SplitDiagram

variable {J : Type u} [Category.{v} J] [HasProjections J]
variable (P : SplitDiagram J DG.DGCat) {a b d : J}

/-- The canonical value of an arrow from any empty slot. -/
def nullaryObject (e : IsEmpty (Slot a)) (t : a ⟶ b) : (P.obj b).Obj :=
  (P.map (Active.of_isEmpty e (f := t))).obj ((P.unit e).inv.obj ())

lemma nullaryObject_comp (e : IsEmpty (Slot a)) (t : a ⟶ b) {f : b ⟶ d}
    (h : Active f) :
    P.nullaryObject e (t ≫ f) = (P.map h).obj (P.nullaryObject e t) :=
  DGCat.obj_congr (P.map_comp (Active.of_isEmpty e (f := t)) h) _

lemma nullaryObject_natural {P Q : SplitDiagram J DG.DGCat} (k : P ⟶ Q)
    (e : IsEmpty (Slot a)) (t : a ⟶ b) :
    (k.app b).obj (P.nullaryObject e t) = Q.nullaryObject e t := by
  let := (HasObjectLabels.unique_obj Q e).some
  exact (DGCat.obj_congr (k.natural (Active.of_isEmpty e (f := t)))
    ((P.unit e).inv.obj ())).trans (congrArg
      (Q.map (Active.of_isEmpty e (f := t))).obj (Subsingleton.elim ..))

universe u' v'

lemma nullaryObject_pull {K : Type u'} [Category.{v'} K] [HasProjections K]
    {R : J ⥤ K} (s : PreservesCuts R) (Q : SplitDiagram K DG.DGCat)
    (e : IsEmpty (Slot a)) (t : a ⟶ b) :
    (s.pullObj Q).nullaryObject e t = Q.nullaryObject (s.blank _ e) (R.map t) :=
  rfl

def closedTermValue (F : SplitDiagram (TermContext C) DG.DGCat) (t : Term ctx⟦⟧ c) :
    (F.obj ctx⟦c⟧).Obj :=
  F.nullaryObject (inferInstanceAs (IsEmpty (Fin 0))) (termArrow t)

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI

noncomputable section

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.Geometry.ExoticSphere.SlotAction

attribute [local instance] asGrammar

variable {C D : Type} [LinearGrammar C] [LinearGrammar D]

namespace Geometry.ExoticSphere.SlotAction.LinearGrammar

/-- The only arrow from empty. -/
def vacuumMap (x : TermContext C) : ctx⟦⟧ ⟶ x :=
  asHom ⟨fun _ => vac _ _, fun _ _ _ _ _ => by simp_all⟩

theorem eq_vacuumMap {x : TermContext C} (f : ctx⟦⟧ ⟶ x) : f = vacuumMap x := by
  apply TermContext.hom_ext
  intro i
  exact (used_empty (x := inputs ctx⟦⟧) (f.term i)).mp
    (Set.ext fun j => Fin.elim0 j)

theorem empty_zero : IsEmpty (Slot (ctx⟦⟧ : TermContext C)) := ⟨fun i => Fin.elim0 i⟩

theorem active_vacuumMap (x : TermContext C) : Active (vacuumMap x) :=
  .of_isEmpty empty_zero

/-- Unique mark. -/
abbrev naming : HasObjectLabels (TermContext C) where
  baseObj := ctx⟦⟧
  Labels _ := Unit
  empty_baseObj := empty_zero
  mapLabel _ := id
  ofLabel _ := vacuumMap _
  ofLabel_mapLabel _ _ := (eq_vacuumMap _).symm
  ofLabel_bijective _ := ⟨fun _ _ _ => rfl, fun f => ⟨(), (eq_vacuumMap f).symm⟩⟩
  unique_labels _ := ⟨inferInstance⟩

end Geometry.ExoticSphere.SlotAction.LinearGrammar
attribute [local instance] LinearGrammar.naming

namespace CategoryTheory.DG.SplitDiagram

variable (F : SplitDiagram (TermContext C) DG.DGCat)

/-- Vacuum mark. -/
def distinguishedObj (x : TermContext C) : (F.obj x).Obj := HasObjectLabels.mark F ()

theorem map_distinguishedObj {x y : TermContext C} {f : x ⟶ y} (hf : Active f) :
    (F.map hf).obj (F.distinguishedObj x) = F.distinguishedObj y :=
  HasObjectLabels.map_mark F hf ()

theorem split_distinguishedObj {x y z : TermContext C} {p : x ⟶ y} {q : x ⟶ z}
    (c : Cuts p q) :
    (F.split c).obj (F.distinguishedObj x) = (F.distinguishedObj y, F.distinguishedObj z) :=
  HasObjectLabels.split_mark F c ()

theorem Hom.distinguishedObj_natural {F G : SplitDiagram (TermContext C) DG.DGCat} (e : F ⟶ G) (x) :
    (e.app x).obj (F.distinguishedObj x) = G.distinguishedObj x :=
  HasObjectLabels.mark_natural e ()

/-- Pullback preserves vacuum at all words. -/
theorem distinguishedObj_pull {g : TermContext C ⥤ TermContext D} (s : PreservesCuts g)
    (G : SplitDiagram (TermContext D) DG.DGCat)
    (x : TermContext C) :
    (s.pullObj G).distinguishedObj x = G.distinguishedObj (g.obj x) := by
  rw [← map_distinguishedObj _ (LinearGrammar.active_vacuumMap x),
      ← map_distinguishedObj _ (s.active (LinearGrammar.active_vacuumMap x))]
  apply congrArg (G.map _).obj
  let := (HasObjectLabels.unique_obj G (s.blank _ LinearGrammar.empty_zero)).some
  exact Subsingleton.elim ..

end CategoryTheory.DG.SplitDiagram

end

end OAI
