import OAI.CategoryTheory.BigradedDG.CategoriesWithPotential
import OAI.CategoryTheory.DG.DGCat.Opposite
import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.SplitColimits
import OAI.CategoryTheory.DG.SplitRestriction
import OAI.CategoryTheory.StrictBar.WeightedSites

/-!
We track the cohomology class of an endomorphism at a specified object through a DG functor.
-/

/-! A class is transported along an arrow, with a specific value at a specific object.
Composition, full faithfulness lifting, and tensor-leg action. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

open MonoidalCategory DG.DGCat BigradedDG OAI.Algebra.BigradedComplex
open BigradedDG.Curved (includeRight includeLeft)

variable {A B D E : DG.DGCat}

abbrev EndClass (A : DG.DGCat) (x : A.Obj) := Morita.Cohomology (A.homComplex x x)

abbrev mapClass (f : A ⟶ B) {x : A.Obj} {y : B.Obj} (e : f.obj x = y) :=
  Morita.CohomologyMap.ofMap (on f e e)

def MapsClass (f : A ⟶ B) {x : A.Obj} {y : B.Obj}
    (a : EndClass A x) (b : EndClass B y) : Prop :=
  ∃ e : f.obj x = y, mapClass f e a = b

namespace MapsClass

variable {x : A.Obj} {y : B.Obj} {z : D.Obj}
  {f : A ⟶ B} {g : B ⟶ D}
  {a : EndClass A x} {b : EndClass B y} {c : EndClass D z}

lemma obj (h : MapsClass f a b) : f.obj x = y := h.choose

lemma sends (h : MapsClass f a b) : mapClass f h.obj a = b := h.choose_spec

lemma here (f : A ⟶ B) (a : EndClass A x) : MapsClass f a (mapClass f rfl a) := ⟨rfl, rfl⟩

lemma id (a : EndClass A x) : MapsClass (𝟙 A) a a := by
  refine ⟨rfl, ?_⟩
  change mapH (A.homComplex _ _).id a = a
  rw [mapH_id]
  rfl

lemma unique {b' : EndClass B y} (h : MapsClass f a b) (k : MapsClass f a b') : b = b' :=
  h.sends.symm.trans k.sends

lemma mapClass_comp (f : A ⟶ B) (g : B ⟶ D) (e : f.obj x = y) (t : g.obj y = z) (a : EndClass A x) :
    mapClass (f ≫ g) ((congrArg g.obj e).trans t) a = mapClass g t (mapClass f e a) := by
  subst y z
  change mapH ((g.map _ _).comp (f.map _ _)) a = _
  rw [mapH_comp]; rfl

lemma comp (h : MapsClass f a b) (k : MapsClass g b c) : MapsClass (f ≫ g) a c :=
  ⟨_, (mapClass_comp f g h.obj k.obj a).trans (by rw [h.sends, k.sends])⟩

lemma right (h : MapsClass f a b) (k : MapsClass (f ≫ g) a c) : MapsClass g b c := by
  have e := (congrArg g.obj h.obj).symm.trans k.obj
  exact ⟨e, by rw [← h.sends, ← mapClass_comp]; exact k.sends⟩

lemma bij (w : QuasiFullyFaithful f) (e : f.obj x = y) : Function.Bijective (mapClass f e) :=
  (quasi_iff_total _).mp (w.on e e)

lemma lift (w : QuasiFullyFaithful f) (e : f.obj x = y) (b : EndClass B y) :
    ∃! a : EndClass A x, MapsClass f a b :=
  let ⟨a, h⟩ := (bij w e).2 b
  ⟨a, ⟨e, h⟩, fun _ t => (bij w e).1 (t.sends.trans h.symm)⟩

lemma left (w : QuasiFullyFaithful g) (k : MapsClass g b c) (e : f.obj x = y)
    (h : MapsClass (f ≫ g) a c) : MapsClass f a b := by
  refine ⟨e, (bij w k.obj).1 ?_⟩
  rw [← mapClass_comp, h.sends, k.sends]

abbrev rightEndClass (x : A.Obj) (b : EndClass B y) : EndClass (A ⊗ B) (x, y) :=
  mapClass (includeRight x B) rfl b

lemma tensor_right {u : E.Obj} {l : E ⟶ A} (e : l.obj u = x) (k : MapsClass g b c) :
    MapsClass (l ⊗ₘ g) (rightEndClass u b) (rightEndClass x c) := by
  subst x
  refine (here (includeRight u B) b).right ?_
  rw [BigradedDG.Curved.includeRight_nat]
  exact k.comp (here _ _)

lemma sum {ι : Type*} (s : Finset ι) (e : f.obj x = y)
    (p : ι → EndClass A x) (q : ι → EndClass B y)
    (h : ∀ i ∈ s, MapsClass f (p i) (q i)) :
    MapsClass f (∑ i ∈ s, p i) (∑ i ∈ s, q i) :=
  ⟨e, by rw [map_sum]; exact Finset.sum_congr rfl fun i hi => (h i hi).sends⟩

lemma smul (r : ℂ) (h : MapsClass f a b) :
    MapsClass f (r • a) (r • b) :=
  ⟨h.obj, by rw [map_smul, h.sends]⟩

end MapsClass

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
  (F : SplitDiagram J DG.DGCat) {x e : J}

abbrev emptyObject (h : IsEmpty (Slot e)) : (F.obj e).Obj :=
  (F.unit h).inv.obj ()

lemma emptyObject_unique (h : IsEmpty (Slot e)) (a : (F.obj e).Obj) : a = emptyObject F h :=
  (obj_bijective (F.unit h).hom).1 rfl

lemma split_nil_left {p : x ⟶ e} (c : Cuts p (𝟙 x)) (h : IsEmpty (Slot e)) :
    F.split c = includeRight (emptyObject F h) (F.obj x) := by
  rw [← cancel_mono ((F.unit h).hom ▷ F.obj x), F.cons _ rfl h, BigradedDG.Curved.left_includeRight_inv,
    ← tensorHom_id, BigradedDG.Curved.includeRight_nat, id_comp]
  rfl

lemma split_nil_right {q : x ⟶ e} (c : Cuts (𝟙 x) q) (h : IsEmpty (Slot e)) :
    F.split c = includeLeft (F.obj x) (emptyObject F h) := by
  change F.split c.flip.flip = _
  rw [F.flip c.flip, split_nil_left F c.flip h, BigradedDG.Curved.braid_includeRight]

variable (S : ActionDiagram J)

abbrev insertedUnit : (F.obj S.strand).Obj :=
  (F.map S.active_unit).obj (emptyObject F S.empty_slots)

lemma insertion_split :
    F.map S.active ≫ F.split S.cuts = includeLeft _ (insertedUnit F S) := by
  rw [F.natural S.base_cuts S.cuts S.active (Active.id _) S.active_unit
    (by rw [S.fill_toSite, id_comp]) S.fill_toStrand, split_nil_right F S.base_cuts S.empty_slots,
    BigradedDG.Curved.includeLeft_nat, F.map_id, id_comp]

lemma insertion_pair (a : (F.obj S.site).Obj) :
    (F.split S.cuts).obj ((F.map S.active).obj a) = (a, insertedUnit F S) :=
  obj_congr (insertion_split F S) a

variable {f : S.pair ⟶ S.site}

def ActsBy (h : Active f) (a : (F.obj S.site).Obj)
    (b : EndClass _ (insertedUnit F S))
    {y : (F.obj S.site).Obj} (c : EndClass _ y) : Prop :=
  ∃ r : EndClass _ ((F.map S.active).obj a),
    MapsClass (F.split S.cuts) r (MapsClass.rightEndClass a b) ∧
    MapsClass (F.map h) r c

lemma exists_actsBy (w : QuasiFullyFaithful (F.split S.cuts)) (h : Active f)
    (a : (F.obj S.site).Obj)
    (b : EndClass _ (insertedUnit F S)) {y : (F.obj S.site).Obj}
    (ey : (F.map (S.active.comp h)).obj a = y) :
    ∃ c : EndClass _ y, ActsBy F S h a b c := by
  rw [F.map_comp S.active h] at ey
  obtain ⟨r, hr, -⟩ := MapsClass.lift w (insertion_pair F S a) (MapsClass.rightEndClass a b)
  exact ⟨_, r, hr, ey, rfl⟩

lemma exists_actsBy_of (w : QuasiFullyFaithful (F.split S.cuts)) (h : Active f)
    (id : S.fill ≫ f = 𝟙 _) (a : (F.obj S.site).Obj) (b : EndClass _ (insertedUnit F S)) :
    ∃ c : EndClass _ a, ActsBy F S h a b c :=
  exists_actsBy F S w h a b (by simp only [id, F.map_id]; rfl)

variable {F S}
  {h : Active f} {a : (F.obj S.site).Obj} {b : EndClass _ (insertedUnit F S)}
  {y : (F.obj S.site).Obj} {c : EndClass _ y}

lemma ActsBy.obj (t : ActsBy F S h a b c) :
    (F.map (S.active.comp h)).obj a = y := by
  obtain ⟨r, -, k⟩ := t
  rw [F.map_comp S.active h]
  exact k.obj

lemma ActsBy.unique (w : QuasiFullyFaithful (F.split S.cuts)) {d : EndClass _ y}
    (t : ActsBy F S h a b c) (u : ActsBy F S h a b d) : c = d := by
  obtain ⟨r, hr, tr⟩ := t
  obtain ⟨s, hs, ts⟩ := u
  obtain rfl := (MapsClass.lift w (insertion_pair F S a) _).unique hr hs
  exact tr.unique ts

variable {G : SplitDiagram J DG.DGCat}

lemma insertedUnit_nat (S : ActionDiagram J) (p : F ⟶ G) :
    (p.app _).obj (insertedUnit F S) = insertedUnit G S :=
  (obj_congr (p.natural _) (emptyObject F S.empty_slots)).trans
    (congrArg (G.map S.active_unit).obj (emptyObject_unique G S.empty_slots _))

lemma ActsBy.naturality (p : F ⟶ G) (t : ActsBy F S h a b c)
    {a' : (G.obj S.site).Obj} {b' : EndClass _ (insertedUnit G S)}
    {y' : (G.obj S.site).Obj} {c' : EndClass _ y'}
    (ea : (p.app _).obj a = a')
    (hb : MapsClass (p.app _) b b')
    (hc : MapsClass (p.app _) c c') : ActsBy G S h a' b' c' := by
  obtain ⟨r, hr, kr⟩ := t
  have e : (p.app _).obj ((F.map S.active).obj a) = (G.map S.active).obj a' :=
    (obj_congr (p.natural S.active) a).trans (congrArg _ ea)
  have s : MapsClass _ r (mapClass (p.app _) e r) := ⟨e, rfl⟩
  refine ⟨_, s.right ?_, s.right ?_⟩
  · rw [p.split]; exact hr.comp (MapsClass.tensor_right ea hb)
  · rw [← p.natural]; exact kr.comp hc

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open DG.DGCat

abbrev singleColor {i : I} (c : C i) := (fiberIncl C i).obj (StrandInsertion.single c)

abbrev strandUnitObject (F : SplitDiagram (TotalContext C) DG.DGCat) {i : I} (c : C i)
    (h : shape c = strand) :
    (F.obj (singleColor c)).Obj :=
  insertedUnit F (StrandInsertion.unitAction (fun _ => c) h)

omit [StrandGrammar.FunctorialWiring C] in
lemma strandUnitObject_nat {F G : SplitDiagram (TotalContext C) DG.DGCat} (f : F ⟶ G)
    {i : I} (c : C i) (h : shape c = strand) :
    (f.app _).obj (strandUnitObject F c h) = strandUnitObject G c h :=
  insertedUnit_nat (StrandInsertion.unitAction (fun _ => c) h) f

def ConcentratedCohomology (A : Cochain) : Prop :=
  ∀ (d : Degree), d.1 ≠ 0 → ∀ x : Morita.Cohomology A, Morita.Homogeneous d x → x = 0

def ConcentratedStrands (F : SplitDiagram (TotalContext C) DG.DGCat) : Prop :=
  ∀ ⦃i : I⦄ (c : C i) (h : shape c = strand),
    ConcentratedCohomology ((F.obj _).homComplex (strandUnitObject F c h) (strandUnitObject F c h))

omit [StrandGrammar.FunctorialWiring C] [∀ i, StrandGrammar (C i)] in
lemma step_active {i j : I} (f : i ⟶ j) (a : TermContext (C i)) :
    Active (Grothendieck.lift (IndexedSubstitution.indexedCat C) f a) :=
  Active.id (((IndexedSubstitution.indexedCat C).act f).obj a)

structure StrandClass (F : SplitDiagram (TotalContext C) DG.DGCat) where
  classAt {i : I} (c : C i) (h : shape c = strand) : EndClass _ (strandUnitObject F c h)
  degree {i : I} (c : C i) (h : shape c = strand) : Morita.Homogeneous (0, 2) (classAt c h)
  natural {i j : I} (f : i ⟶ j) (c : C i)
      (h : shape c = strand) (h' : shape (IndexedSubstitution.carry f c) = strand) :
    MapsClass (F.map (step_active f (StrandInsertion.single c))) (classAt c h) (classAt _ h')

def oppositePullback {J : Type*} [Category* J] [HasProjections J]
    {R : J ⥤ J} (h : PreservesCuts R) : SplitDiagram J DG.DGCat ⥤ SplitDiagram J DGCat :=
  h.pull DG.DGCat ⋙ SplitDiagram.post J opp

abbrev mirrorContext {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) :=
  oppositePullback s.strictOnSlots.preservesSlots.toPreservesCuts

abbrev mirrorWeightedSites {T : I ⥤ I} (s : IndexedSubstitution.Map C C T)
    (hs : PreservesWiring true s) :=
  oppositePullback (WeightedSites.mirrorIndex_trim (m := true) s hs).preservesSlots.toPreservesCuts

namespace StrandClass

variable {F G : SplitDiagram (TotalContext C) DG.DGCat} (p : StrandClass F) (q : StrandClass G)

def Keeps (f : F ⟶ G) : Prop :=
  ∀ ⦃i : I⦄ (c : C i) (h : shape c = strand),
    MapsClass (f.app _) (p.classAt c h) (q.classAt c h)

def RespectsMirror {T : I ⥤ I} (s : IndexedSubstitution.Map C C T)
    (f : F ⟶ (mirrorContext s).obj G) : Prop :=
  ∀ ⦃i : I⦄ (c : C i) (h : shape c = strand)
    (h' : shape (s.send i c) = strand),
    MapsClass (f.app (singleColor c))
      (y := strandUnitObject G (s.send i c) h') (p.classAt c h) (q.classAt _ h')

end StrandClass

variable {F : SplitDiagram (TotalContext C) DG.DGCat}
  {i : I} (d : Fin 2 → C i) (hs : shape (d 0) ≠ strand)
  (ha : shape (d 1) = strand)

abbrev weightedSite (d : Fin 2 → C i) (hs : shape (d 0) ≠ strand)
    (price : ℕ → ℝ) : WeightedSites C true where
  context := singleColor (d 0)
  site _ := hs
  weight _ := price

abbrev PinIndex (d : Fin 2 → C i) := Fin (shape (d 0)).count

def PinClasses (p : StrandClass F) (x : (F.obj (singleColor (d 0))).Obj)
    (v : PinIndex d → EndClass _ x) : Prop :=
  ∀ n : PinIndex d, ActsBy F (StrandInsertion.unitAction d ha)
    (StrandInsertion.active_inducedOp d hs ha n n.isLt)
    x (p.classAt (d 1) ha) (v n)

def weightedClass (price : ℕ → ℝ) {x : (F.obj (singleColor (d 0))).Obj}
    (v : PinIndex d → EndClass _ x) : EndClass _ x :=
  ∑ n : PinIndex d, ((weightedSite d hs price).signed ⟨(0 : Fin 1), n⟩ : ℂ) • v n

omit [FunctorialWiring C] in
lemma pinClasses (w : QuasiFullyFaithful (F.split (StrandInsertion.unitAction d ha).cuts))
    (p : StrandClass F) (x : (F.obj (singleColor (d 0))).Obj) :
    ∃! v, PinClasses d hs ha p x v := by
  choose v hv using fun n : PinIndex d =>
    exists_actsBy_of F (StrandInsertion.unitAction d ha) w (StrandInsertion.active_inducedOp d hs ha n n.isLt)
      (StrandInsertion.fill_inducedOp ..) x (p.classAt (d 1) ha)
  exact ⟨v, hv, fun _ hk => funext fun n => ActsBy.unique w (hk n) (hv n)⟩

end

end OAI.CategoryTheory.StrictBar
