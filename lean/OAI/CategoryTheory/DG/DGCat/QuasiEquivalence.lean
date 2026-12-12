import OAI.CategoryTheory.DG.DGCat.Limits
import OAI.CategoryTheory.DG.RelativeCategory

/-!
A quasi-equivalence induces quasi-isomorphisms on hom complexes and is essentially surjective on
degree-zero cohomology.
-/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
open scoped Morita

set_option backward.isDefEq.respectTransparency false

variable {A B C : DG.DGCat}

def QuasiFullyFaithful (f : A ⟶ B) : Prop :=
  ∀ x y, (f.map x y).QuasiIso

def EssSurjH₀ (f : A ⟶ B) : Prop :=
  ∀ y, ∃ x, B.bundled.Isomorphic (f.obj x) y

def DKEquivalence (f : A ⟶ B) : Prop :=
  QuasiFullyFaithful f ∧ EssSurjH₀ f

abbrev quasiFunctor (f : A ⟶ B) : A.bundled ⥤ₕ B.bundled :=
  Morita.BundledCategory.StrictFunctor.toQuasiFunctor f

lemma qff_iff_quasiFunctor (f : A ⟶ B) :
    QuasiFullyFaithful f ↔ (quasiFunctor f).underlying.FullyFaithful := by
  unfold QuasiFullyFaithful Morita.QuasiFunctor.FullyFaithful
  apply forall_congr' fun x => forall_congr' fun y => ?_
  have e : ∀ z, (quasiFunctor f).mapCohomology (x := x) (y := y) z = mapH (f.map x y) z :=
    Morita.toQuasiFunctor_cohomology (show A.bundled ⥤₀ B.bundled from f) x y
  rw [quasi_iff_total, ← funext e]

lemma QuasiFullyFaithful.on {f : A ⟶ B} (h : QuasiFullyFaithful f)
    {a b : A.Obj} {x y : B.Obj}
    (ha : f.obj a = x) (hb : f.obj b = y) :
    (DGCat.on f ha hb).QuasiIso := by cases ha; cases hb; exact h a b

/-! ## H-category -/

/-- Objects of degree-zero (`p=true`) or total (`p=false`) H-category. -/
structure HCategory (p : Bool) (A : DG.DGCat) where
  obj : A.Obj

namespace HCategory

instance (p : Bool) (A : DG.DGCat) : Category (HCategory p A) where
  Hom a b := {v : A.bundled.cohomology a.obj b.obj // p = true → Morita.Homogeneous 0 v}
  id a := ⟨_, fun _ => A.bundled.underlying.one_degree _⟩
  comp v w := ⟨w.1 ⋄ v.1, fun h => by
    simpa only [add_zero] using (w.property h).mul (v.property h)⟩
  id_comp v := Subtype.ext (Morita.cohomComp_id _)
  comp_id v := Subtype.ext (Morita.id_cohomComp _)
  assoc u v w := Subtype.ext (Morita.cohomComp_assoc ..).symm

def ofIso {p : Bool} {a b : HCategory p A}
    (i : A.bundled.Iso a.obj b.obj) : a ≅ b where
  hom := ⟨i.val, fun _ => i.degree⟩
  inv := ⟨i.inv, fun _ => i.inv_degree⟩
  hom_inv_id := Subtype.ext i.inverse_laws.2
  inv_hom_id := Subtype.ext i.inverse_laws.1

def toIso {a b : HCategory true A}
    (i : a ≅ b) : A.bundled.Iso a.obj b.obj :=
  ⟨i.hom.1, i.hom.property rfl, i.inv.1, i.inv.property rfl,
    congrArg Subtype.val i.inv_hom_id, congrArg Subtype.val i.hom_inv_id⟩

def map (p : Bool) (f : A ⟶ B) : HCategory p A ⥤ HCategory p B where
  obj a := ⟨f.obj a.obj⟩
  map v := ⟨(quasiFunctor f).mapCohomology v.1, fun h => (quasiFunctor f).mapCohomology.map_degree (v.property h)⟩
  map_id _ := Subtype.ext ((quasiFunctor f).underlying.mapCohomology_one _)
  map_comp v w := Subtype.ext ((quasiFunctor f).underlying.mapCohomology_mul w.1 v.1)

lemma map_map (p : Bool) (f : A ⟶ B) {a b : HCategory p A} (v : a ⟶ b) :
    ((map p f).map v).1 = mapH (f.map a.obj b.obj) v.1 :=
  Morita.toQuasiFunctor_cohomology (show A.bundled ⥤₀ B.bundled from f) _ _ v.1

lemma map_id (p : Bool) : map p (𝟙 A) = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y v
  apply heq_of_eq
  apply Subtype.ext
  rw [map_map]
  change mapH (A.homComplex _ _).id v.1 = v.1
  rw [mapH_id]
  rfl

lemma map_comp (p : Bool) (f : A ⟶ B) (g : B ⟶ C) :
    map p (f ≫ g) = map p f ⋙ map p g := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y v
  apply heq_of_eq
  apply Subtype.ext
  change _ = ((map p g).map ((map p f).map v)).1
  rw [map_map, map_map, map_map]
  change mapH ((g.map _ _).comp (f.map _ _)) v.1 = _
  rw [mapH_comp]
  rfl

lemma isEquivalence (p : Bool) {f : A ⟶ B} (h : DKEquivalence f) :
    (map p f).IsEquivalence := by
  have ff := (qff_iff_quasiFunctor f).mp h.1
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y u v e
    exact Subtype.ext ((ff x.obj y.obj).1 (congrArg Subtype.val e))
  · intro x y w
    obtain ⟨m, em⟩ := (ff x.obj y.obj).2 w.val
    refine ⟨⟨m, fun a => (quasiFunctor f).mapCohomology.reflects_degree (ff x.obj y.obj).1 ?_⟩,
        Subtype.ext em⟩
    exact em.symm ▸ w.property a
  · intro y
    obtain ⟨x, ⟨i⟩⟩ := h.2 y.obj
    exact ⟨⟨x⟩, ⟨ofIso i⟩⟩

private lemma bijective_of_subtype {X Y : Type} {p : X → Prop} {q : Y → Prop}
    (f : X → Y) (g : Subtype p → Subtype q)
    (hp : ∀ x, p x) (hq : ∀ y, q y) (h : ∀ x, f x.val = (g x).val)
    (hg : Function.Bijective g) : Function.Bijective f := by
  constructor
  · intro a b e
    let x : Subtype p := ⟨a, hp a⟩
    let y : Subtype p := ⟨b, hp b⟩
    have : x = y := hg.1 (Subtype.ext ((h x).symm.trans (e.trans (h y))))
    exact congrArg Subtype.val this
  · intro b
    obtain ⟨x, e⟩ := hg.2 ⟨b, hq b⟩
    exact ⟨x.val, (h x).trans (congrArg Subtype.val e)⟩

lemma isEquivalence_iff (f : A ⟶ B) :
    (∀ p, (map p f).IsEquivalence) ↔ DKEquivalence f := by
  refine ⟨?_, fun h p => isEquivalence p h⟩
  intro he
  constructor
  · rw [qff_iff_quasiFunctor]
    intro x y
    have := he false
    exact bijective_of_subtype _ ((map false f).map (X := ⟨x⟩) (Y := ⟨y⟩))
      (by intro _ h; cases h) (by intro _ h; cases h) (fun _ => rfl)
      ⟨(map false f).map_injective, (map false f).map_surjective⟩
  · intro y
    have := he true
    exact ⟨((map true f).objPreimage ⟨y⟩).obj,
      ⟨toIso ((map true f).objObjPreimageIso ⟨y⟩)⟩⟩

end HCategory

/-! ## Detection by isomorphism classes of functors -/

namespace EquivalenceTest

variable (X : Type) [SmallCategory X] {Y Z T : Type} [SmallCategory Y]
  [SmallCategory Z] [SmallCategory T]

abbrev FunctorIsoClasses (Y : Type) [SmallCategory Y] := Quotient (isIsomorphicSetoid (X ⥤ Y))

def map (F : Y ⥤ Z) : FunctorIsoClasses X Y → FunctorIsoClasses X Z :=
  Quotient.map (· ⋙ F) (by
    intro a b h
    obtain ⟨i⟩ := h
    exact ⟨Functor.isoWhiskerRight i F⟩)

lemma map_id : map X (𝟭 Y) = id := by
  funext q
  induction q using Quotient.inductionOn with
  | _ => rfl

lemma map_comp (F : Y ⥤ Z) (G : Z ⥤ T) :
    map X (F ⋙ G) = map X G ∘ map X F := by
  funext q
  induction q using Quotient.inductionOn with
  | _ => rfl

lemma map_iso {F G : Y ⥤ Z} (i : F ≅ G) : map X F = map X G := by
  funext q
  induction q using Quotient.inductionOn with
  | _ a => exact Quotient.sound ⟨Functor.isoWhiskerLeft a i⟩

lemma bij (F : Y ⥤ Z) [F.IsEquivalence] : Function.Bijective (map X F) := by
  let e := F.asEquivalence
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨map X e.inverse, ?_, ?_⟩
  · intro x
    exact congrFun (((map_comp X F e.inverse).symm.trans
      (map_iso X e.unitIso.symm)).trans (map_id X)) x
  · intro x
    exact congrFun (((map_comp X e.inverse F).symm.trans
      (map_iso X e.counitIso)).trans (map_id X)) x

lemma isEquivalence_of_bijective (F : Y ⥤ Z) (h : ∀ (X : Type) [SmallCategory X],
      Function.Bijective (map X F)) :
    F.IsEquivalence := by
  obtain ⟨q, hq⟩ := (h Z).2 ⟦𝟭 Z⟧
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  have e : IsIsomorphic (g ⋙ F) (𝟭 Z) :=
    Quotient.exact (s := isIsomorphicSetoid _) (a := g ⋙ F) (b := 𝟭 Z) hq
  obtain ⟨ε⟩ := e
  have e' : (⟦F ⋙ g⟧ : FunctorIsoClasses Y Y) = ⟦𝟭 Y⟧ :=
    (h Y).1 (Quotient.sound ⟨Functor.isoWhiskerLeft F ε⟩)
  have ee : IsIsomorphic (F ⋙ g) (𝟭 Y) := Quotient.exact e'
  obtain ⟨η⟩ := ee
  exact Functor.IsEquivalence.mk' g η.symm ε

def test (p : Bool) : DG.DGCat ⥤ Type where
  obj A := FunctorIsoClasses X (HCategory p A)
  map f := ↾(map X (HCategory.map p f))
  map_id A := by rw [HCategory.map_id,map_id]; rfl
  map_comp _ _ := by rw [HCategory.map_comp,map_comp]; rfl

lemma dk_iff (f : A ⟶ B) :
    DKEquivalence f ↔ ∀ (p : Bool) (X : Type) [SmallCategory X], IsIso ((test X p).map f) := by
  simp only [isIso_iff_bijective, ← HCategory.isEquivalence_iff]
  exact ⟨fun h p X _ => @bij X _ _ _ _ _ _ (h p), fun h p => isEquivalence_of_bijective _ (h p)⟩

end EquivalenceTest

open EquivalenceTest

@[implicit_reducible] def relativeDK : Relative DG.DGCat where
  weakEq _ _ f := DKEquivalence f
  iso f _ := (dk_iff _).mpr fun _ _ _ => by infer_instance
  three := {
    comp_mem := by
      intro _ _ _ f g hf hg
      apply (dk_iff _).mpr
      intro p X _
      rw [Functor.map_comp]
      have hf' := (dk_iff _).mp hf p X
      have hg' := (dk_iff _).mp hg p X
      infer_instance
    of_postcomp := by
      intro _ _ _ f g hg h
      apply (dk_iff _).mpr
      intro p X _
      have hg' := (dk_iff _).mp hg p X
      have := (dk_iff _).mp h p X
      rw [Functor.map_comp] at this
      exact IsIso.of_isIso_comp_right _ ((test X p).map g)
    of_precomp := by
      intro _ _ _ f g hf h
      apply (dk_iff _).mpr
      intro p X _
      have hf' := (dk_iff _).mp hf p X
      have := (dk_iff _).mp h p X
      rw [Functor.map_comp] at this
      exact IsIso.of_isIso_comp_left ((test X p).map f) _
  }

attribute [local instance] relativeDK

lemma weakEq_dk (f : A ⟶ B) : WeakEq f ↔ DKEquivalence f := .rfl

lemma dk_sat (f : A ⟶ B) [IsIso (ho f)] : DKEquivalence f := by
  apply (dk_iff _).mpr
  intro p X _
  have h : (equivs DG.DGCat).IsInvertedBy (test X p) :=
    fun _ _ _ hf => (dk_iff _).mp hf p X
  rw [←Ho.ext_map_ho _ h]
  infer_instance

end

end OAI.CategoryTheory.DG.DGCat
