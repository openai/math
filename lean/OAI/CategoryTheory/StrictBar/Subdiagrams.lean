import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.StrictBar.ClassTransport

/-!
Pointwise monomorphisms and epimorphisms give factorization criteria for split diagrams.
-/

/-! Tensor exactness for finite connected limits. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open Limits

variable {J : Type} [SmallCategory J] [FinCategory J] [IsConnected J]
  {F : J ⥤ DG.DGCat} {c : Cone F}

def tensorLimit (A : DG.DGCat) (h : IsLimit c) :
    IsLimit ((tensorLeft A).mapCone c) := by
  refine limitOfFiber _ (Classical.choice ((Types.isLimit_iff _).mpr ?_)) ?_
  · intro z hz
    let j : J := Classical.arbitrary _
    have eq := constant_of_preserves_morphisms (fun i => (z i).1)
      (fun _ _ f => congrArg Prod.fst (hz f)) j
    let s : DGCat.Section F := ⟨fun i => (z i).2, fun f => congrArg Prod.snd (hz f)⟩
    obtain ⟨a, ha⟩ := lift_section h s
    exact ⟨((z j).1, a), fun i => Prod.ext (eq i) (ha i), fun b hb =>
      Prod.ext (by have := congrArg Prod.fst (hb j); exact this)
        (obj_ext h fun i => (congrArg Prod.snd (hb i)).trans (ha i).symm)⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩
    let l : IsLimit (diagonalCone c x y) := fiberLimit h ..
    refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ (isLimitOfPreserves (tensorLeft (A.homComplex a b))
        l)
    · refine NatIso.ofComponents (fun i => Iso.refl _) ?_
      intro i j f
      exact (onLeft A a b (F.map f)
        ((coneSection c x).map f) ((coneSection c y).map f)).symm
    · exact Cone.ext (Iso.refl _) (fun i => by rfl)

lemma left_limits (A : DG.DGCat) : PreservesLimitsOfShape J (tensorLeft A) :=
  ⟨fun {_} => ⟨fun {_} h => ⟨tensorLimit A h⟩⟩⟩

attribute [local instance] left_limits

lemma right_limits (A : DG.DGCat) : PreservesLimitsOfShape J (tensorRight A) :=
  preservesLimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight A)

attribute [local instance] right_limits

lemma tensor_mono {A B C D : DG.DGCat} (f : A ⟶ B) (g : C ⟶ D) [Mono f] [Mono g] :
    Mono (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact inferInstanceAs (Mono ((tensorRight C).map f ≫ (tensorLeft B).map g))

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open BraidedCategory

attribute [local instance] tensor_mono

variable {J : Type*} [Category* J] [HasProjections J] {F G K : SplitDiagram J DG.DGCat}

structure Subdiagram (F : SplitDiagram J DG.DGCat) where
  obj : J → DG.DGCat
  ι (x : J) : obj x ⟶ F.obj x
  mono (x) : Mono (ι x)
  blank (x) (h : IsEmpty (Slot x)) : IsIso (ι x)
  active {x y : J} {f : x ⟶ y} (h : Active f) :
    ∃ g, g ≫ ι y = ι x ≫ F.map h
  split {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    ∃ g, g ≫ (ι y ⊗ₘ ι z) = ι x ≫ F.split c

namespace Subdiagram

attribute [local instance] mono

variable (s : Subdiagram F) {x y z : J} {f p : x ⟶ y} {q : x ⟶ z}

def map (h : Active f) := (s.active h).choose

def cut (c : Cuts p q) := (s.split c).choose

@[reassoc] lemma map_ι (h : Active f) :
    s.map h ≫ s.ι y = s.ι x ≫ F.map h :=
  (s.active h).choose_spec

@[reassoc] lemma cut_ι (c : Cuts p q) :
    s.cut c ≫ (s.ι y ⊗ₘ s.ι z) = s.ι x ≫ F.split c :=
  (s.split c).choose_spec

def raw : SplitDiagram J DG.DGCat where
  obj := s.obj
  map h := s.map h
  map_id x := by rw [← cancel_mono (s.ι x),map_ι,F.map_id,comp_id,id_comp]
  map_comp {_ _ z _ _} _ _ := by
    rw [← cancel_mono (s.ι z), map_ι, assoc, map_ι, map_ι_assoc, F.map_comp]
  unit {x} h :=
    letI := s.blank x h
    asIso (s.ι x) ≪≫ F.unit h
  unit_natural h _ _ := by
    change s.map h ≫ s.ι _ ≫ _ = s.ι _ ≫ _
    rw [map_ι_assoc, F.unit_natural]
  split c := s.cut c
  natural {_ _ _ _ a b _ _ _ _ _ _ _} cx cy hf hl hr el er := by
    rw [← cancel_mono (s.ι a ⊗ₘ s.ι b), assoc, cut_ι, map_ι_assoc,
      F.natural cx cy hf hl hr el er, assoc, tensorHom_comp_tensorHom,
      map_ι, map_ι, ← tensorHom_comp_tensorHom, cut_ι_assoc]
  flip {_ a b _ _} c := by
    rw [← cancel_mono (s.ι b ⊗ₘ s.ι a), cut_ι, F.flip, assoc,
      ← braiding_naturality, cut_ι_assoc]
  cons {x _ _ _} c eq he := by
    change _ ≫ (s.ι _ ≫ (F.unit he).hom) ▷ s.obj x = _
    rw [← cancel_mono (𝟙 (𝟙_ DG.DGCat) ⊗ₘ s.ι x), assoc, whiskerRight_comp_tensorHom,
      comp_id, ← tensorHom_comp_whiskerRight, cut_ι_assoc, F.cons c eq he,
      id_tensorHom, leftUnitor_inv_naturality]
  coassoc {_ a b c _ _ _ _ _ _ _ _ _ _} d e f g e₁ e₂ e₃ := by
    rw [← cancel_mono (s.ι a ⊗ₘ (s.ι b ⊗ₘ s.ι c)), assoc, assoc,
      ← associator_naturality, whiskerRight_comp_tensorHom_assoc,
      cut_ι, ← tensorHom_comp_whiskerRight_assoc, cut_ι_assoc,
      F.coassoc d e f g e₁ e₂ e₃,
      assoc, whiskerLeft_comp_tensorHom, cut_ι,
      ← tensorHom_comp_whiskerLeft, cut_ι_assoc]

abbrev hom : s.raw ⟶ F where
  app := s.ι
  natural := s.map_ι
  split c := (s.cut_ι c).symm
  unit _ := rfl

end Subdiagram

abbrev ObjectwiseMono (f : F ⟶ G) := ∀ x, Mono (f.app x)

lemma ObjectwiseMono.mono {f : F ⟶ G} (m : ObjectwiseMono f) : Mono f where
  right_cancellation := by
    intro X g h e
    exact SplitDiagram.Hom.ext (funext fun x =>
      letI := m x
      (cancel_mono (f.app x)).mp (congrArg (fun v => v.app x) e))

lemma ObjectwiseMono.lift {f : F ⟶ G} (m : ObjectwiseMono f)
    (g : K ⟶ G) (h : ∀ x, ∃ k, k ≫ f.app x = g.app x) :
    ∃ k : K ⟶ F, k ≫ f = g := by
  choose k w using h
  refine ⟨⟨k, ?_, ?_, ?_⟩, SplitDiagram.Hom.ext (funext w)⟩
  · intro x y a ha
    have := m y
    rw [← cancel_mono (f.app y), assoc, w, g.natural,
      assoc, f.natural, ← assoc, w]
  · intro x hx
    rw [← f.unit, ← assoc, w, g.unit]
  · intro x y z p q c
    have := m y
    have := m z
    rw [← cancel_mono (f.app y ⊗ₘ f.app z), assoc, ← f.split, ← assoc, w, g.split,
      assoc, tensorHom_comp_tensorHom, w, w]

lemma Subdiagram.objectwiseMono (s : Subdiagram F) : ObjectwiseMono s.hom := s.mono

lemma ObjectwiseMono.mirrorExtension {R : J ⥤ J} (s : PreservesCuts R) {f : F ⟶ G}
    (m : ObjectwiseMono f) :
    ObjectwiseMono ((oppositePullback s).map f) := by
  intro x
  change Mono (opp.map (f.app (R.obj x)))
  have := m (R.obj x)
  infer_instance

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

variable {x y : TotalContext C}

lemma slotMap_preserves_strand (f : x ⟶ y) {i j} (w : slotMap f i = some j)
    (h : portShape y j = strand) :
    portShape x i = strand :=
  (forest_valid f j).pure h ((forest_slotMap ..).mpr w)

lemma StrandsOnly.pre (h : StrandsOnly y) {f : x ⟶ y} (a : Active f) : StrandsOnly x := by
  intro i
  obtain ⟨_, w⟩ := a i
  exact slotMap_preserves_strand f w (h _)

omit [StrandGrammar.FunctorialWiring C] in
lemma StrandsOnly.proj (h : StrandsOnly x) {f : x ⟶ y} (a : Projects f) : StrandsOnly y := by
  intro j
  obtain ⟨_, w, -⟩ := HasProjections.proj_inert a j
  exact (forest_proj a w).1.symm.trans (h _)

end

/-! Centrality of `ActsBy`. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open BigradedDG.Curved (includeLeft includeRight)

variable {A B : DG.DGCat} {x : A.Obj} {y : B.Obj}

abbrev mulClass (a b : EndClass A x) : EndClass A x :=
  (A.comp x x x).H.e a b

lemma MapsClass.mul {a b : EndClass A x} {c d : EndClass B y}
    {f : A ⟶ B} (h : MapsClass f a c) (k : MapsClass f b d) :
    MapsClass f (mulClass a b) (mulClass c d) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, rfl⟩ := k
  refine ⟨rfl, ?_⟩
  let g := f.map x x
  change mapH g (mulClass a b) = mulClass (mapH g a) (mapH g b)
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj a
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj b
  rw [mulClass, Pairing.H_cl, mapH_cl, mapH_cl, mapH_cl, mulClass, Pairing.H_cl]
  exact Cochain.cl_congr _ (f.map_comp ..)

lemma legs_commute {a : EndClass A x} {b : EndClass B y}
    {p q : Degree} (ha : Morita.Homogeneous p a) (hb : Morita.Homogeneous q b) (k : koszulSign q p =
        1) :
    mulClass (mapClass (includeLeft A y) rfl a) (mapClass (includeRight x B) rfl b) =
    mulClass (mapClass (includeRight x B) rfl b) (mapClass (includeLeft A y) rfl a) := by
  let f := (includeLeft A y).map x x
  let g := (includeRight x B).map y y
  change mulClass (mapH f a) (mapH g b) = mulClass (mapH g b) (mapH f a)
  obtain ⟨u, hu, _, rfl⟩ := (A.homComplex ..).surj_G ha
  obtain ⟨v, hv, _, rfl⟩ := (B.homComplex ..).surj_G hb
  rw [mapH_cl, mapH_cl, mulClass, mulClass, Pairing.H_cl, Pairing.H_cl]
  apply Cochain.cl_congr
  have e := BigradedDG.Curved.includeRight_includeLeft hv hu
  rw [k, one_smul] at e
  exact (BigradedDG.Curved.includeLeft_includeRight u v).trans e.symm

open OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar

variable {J : Type*} [Category* J] [HasProjections J] {F : SplitDiagram J DG.DGCat}
  {S : ActionDiagram J} {f : S.pair ⟶ S.site} {h : Active f}
  {a : (F.obj S.site).Obj} {b : EndClass _ (insertedUnit F S)} {c : EndClass _ a}

lemma ActsBy.comm (w : QuasiFullyFaithful (F.split S.cuts)) (e : S.fill ≫ f = 𝟙 _)
    (t : ActsBy F S h a b c) {d : EndClass _ a}
    {p q : Degree} (hd : Morita.Homogeneous p d) (hb : Morita.Homogeneous q b) (k : koszulSign q p =
        1) :
    mulClass d c = mulClass c d := by
  obtain ⟨r, s, l⟩ := t
  let v := mapClass (F.map S.active) rfl d
  have u : MapsClass _ d v := MapsClass.here (F.map S.active) d
  have p₁ := u.right (g := F.split S.cuts)
    (by rw [insertion_split]; exact MapsClass.here _ d : MapsClass _ _ (mapClass (includeLeft _ (insertedUnit F S)) rfl d))
  have p₂ : MapsClass (F.map h) v d :=
    u.right (by simp only [← F.map_comp, e, F.map_id]; exact MapsClass.id d)
  have g : mulClass v r = mulClass r v := by
    apply (MapsClass.bij w s.obj).1
    rw [(p₁.mul s).sends, (s.mul p₁).sends]
    exact legs_commute hd hb k
  exact MapsClass.unique (p₂.mul l) (by rw [g]; exact l.mul p₂)

end

end OAI.CategoryTheory.StrictBar
