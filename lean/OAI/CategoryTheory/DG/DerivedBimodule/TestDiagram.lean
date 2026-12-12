import OAI.CategoryTheory.DG.RelativeCategory

/-!
Test diagrams over a fixed category form a category with reindexing maps taken up to compatible
natural isomorphism.
-/

/-! Ordinary category from a lax slice of categories over a fixed T, up to compatible natural
iso. -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

universe v u v' u'

structure TestDiagram (T : Type u') [Category.{v'} T] where
  indexCat : Type u
  [cat : Category.{v} indexCat]
  diagram : indexCat ⥤ T

attribute [instance] TestDiagram.cat

variable {T : Type u'} [Category.{v'} T]

structure TestTransformation (U V : TestDiagram.{v, u} T) where
  pull : V.indexCat ⥤ U.indexCat
  comparison : pull ⋙ U.diagram ⟶ V.diagram

namespace TestTransformation

variable {U V W Z : TestDiagram.{v, u} T}

abbrev atObj (p : TestTransformation U V) (x : V.indexCat) :
    U.diagram.obj (p.pull.obj x) ⟶ V.diagram.obj x := p.comparison.app x

@[reassoc]
lemma natural (p : TestTransformation U V) {x y} (f : x ⟶ y) :
    U.diagram.map (p.pull.map f) ≫ p.atObj y = p.atObj x ≫ V.diagram.map f :=
  p.comparison.naturality f

def ident (U : TestDiagram.{v, u} T) : TestTransformation U U where
  pull := 𝟭 _
  comparison := 𝟙 U.diagram

def comp (p : TestTransformation U V) (q : TestTransformation V W) : TestTransformation U W where
  pull := q.pull ⋙ p.pull
  comparison := Functor.whiskerLeft q.pull p.comparison ≫ q.comparison

lemma ident_at (x : U.indexCat) : (ident U).atObj x = 𝟙 (U.diagram.obj x) := rfl

lemma comp_at (p : TestTransformation U V) (q : TestTransformation V W) (x : W.indexCat) :
    (p.comp q).atObj x = p.atObj (q.pull.obj x) ≫ q.atObj x := rfl

def Same (p q : TestTransformation U V) : Prop :=
  ∃ e : p.pull ≅ q.pull,
    ∀ x, U.diagram.map (e.hom.app x) ≫ q.atObj x = p.atObj x

lemma Same.refl (p : TestTransformation U V) : Same p p :=
  ⟨Iso.refl _, by simp⟩

lemma Same.symm {p q : TestTransformation U V} (h : Same p q) : Same q p := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, fun x => ?_⟩
  rw [Iso.symm_hom, ← h, ← assoc, ← U.diagram.map_comp]
  simp

lemma Same.trans {p q r : TestTransformation U V} (h : Same p q) (k : Same q r) : Same p r := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, k⟩ := k
  refine ⟨e ≪≫ f, fun x => ?_⟩
  rw [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, assoc, k, h]

lemma Same.comp {p p' : TestTransformation U V} {q q' : TestTransformation V W}
    (h : Same p p') (k : Same q q') :
    Same (p.comp q) (p'.comp q') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, k⟩ := k
  refine ⟨Functor.isoWhiskerLeft q.pull e ≪≫ Functor.isoWhiskerRight f p'.pull,
    fun x => ?_⟩
  change U.diagram.map (e.hom.app (q.pull.obj x) ≫ p'.pull.map (f.hom.app x)) ≫
    p'.atObj (q'.pull.obj x) ≫ q'.atObj x =
    p.atObj (q.pull.obj x) ≫ q.atObj x
  rw [Functor.map_comp, assoc, natural_assoc, k, ← assoc, h]

private instance rel (U V : TestDiagram.{v, u} T) : Setoid (TestTransformation U V) where
  r := Same
  iseqv := ⟨Same.refl, Same.symm, Same.trans⟩

instance : Category (TestDiagram.{v, u} T) where
  Hom U V := Quotient (rel U V)
  id U := Quotient.mk _ (ident U)
  comp := Quotient.map₂ comp fun _ _ h _ _ k => Same.comp h k
  id_comp := by
    intro U V f
    induction f using Quotient.inductionOn with | _ p =>
    apply Quotient.sound
    refine ⟨Iso.refl _, fun x => ?_⟩
    simp only [Iso.refl_hom, NatTrans.id_app, _root_.CategoryTheory.Functor.map_id, id_comp, comp_at, ident_at]
    exact (id_comp _).symm
  comp_id := by
    intro U V f
    induction f using Quotient.inductionOn with | _ p =>
    apply Quotient.sound
    refine ⟨Iso.refl _, fun x => ?_⟩
    simp only [Iso.refl_hom, NatTrans.id_app, _root_.CategoryTheory.Functor.map_id, id_comp, comp_at, ident_at]
    exact (comp_id _).symm

  assoc := by
    intro U V W Z f g h
    induction f using Quotient.inductionOn with | _ p =>
    induction g using Quotient.inductionOn with | _ q =>
    induction h using Quotient.inductionOn with | _ r =>
    apply Quotient.sound
    refine ⟨Iso.refl _, fun x => ?_⟩
    simp only [Iso.refl_hom, NatTrans.id_app, _root_.CategoryTheory.Functor.map_id, id_comp, comp_at]
    exact (assoc ..).symm

def arrow (p : TestTransformation U V) : U ⟶ V := Quotient.mk _ p

lemma arrow_eq (p q : TestTransformation U V) : p.arrow = q.arrow ↔ p.Same q :=
  ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩

lemma ident_arrow (U : TestDiagram.{v, u} T) : (ident U).arrow = 𝟙 U := rfl

lemma comp_arrow (p : TestTransformation U V) (q : TestTransformation V W) :
    (p.comp q).arrow = p.arrow ≫ q.arrow := rfl

def out (f : U ⟶ V) : TestTransformation U V := Quotient.out f

lemma out_arrow (f : U ⟶ V) : (out f).arrow = f := Quotient.out_eq _

def Reversible (p : TestTransformation U V) : Prop :=
  p.pull.IsEquivalence ∧ ∀ x, IsIso (p.atObj x)

private lemma split {p : TestTransformation U V} (h : Reversible p) :
    ∃ q : TestTransformation V U, Reversible q ∧ p.arrow ≫ q.arrow = 𝟙 _ := by
  have := h.1
  have : ∀ x, IsIso (p.comparison.app x) := h.2
  have := NatIso.isIso_of_isIso_app p.comparison
  let E := p.pull.asEquivalence
  let q : TestTransformation V U := {
    pull := E.inverse
    comparison :=
      Functor.whiskerLeft E.inverse (inv p.comparison) ≫
        Functor.whiskerRight E.counitIso.hom U.diagram }
  refine ⟨q, ⟨inferInstanceAs E.inverse.IsEquivalence, ?_⟩, ?_⟩
  · intro x
    change IsIso ((inv p.comparison).app _ ≫ U.diagram.map (E.counitIso.hom.app x))
    infer_instance
  · rw [← comp_arrow, ← ident_arrow, arrow_eq]
    refine ⟨E.counitIso, fun x => ?_⟩
    erw [ident_at, comp_id]
    change _ = p.comparison.app (E.inverse.obj x) ≫ (inv p.comparison).app _ ≫
      U.diagram.map (E.counitIso.hom.app x)
    simp

lemma Reversible.iso {p : TestTransformation U V} (h : Reversible p) : IsIso p.arrow := by
  obtain ⟨q, hq, e⟩ := split h
  obtain ⟨r, _, k⟩ := split hq
  have a : p.arrow = r.arrow := by
    rw [← comp_id p.arrow, ← k, ← assoc, e, id_comp]
  exact ⟨q.arrow, e, by rwa [a]⟩

private lemma composite_iso {p : TestTransformation U V} {q : TestTransformation V U}
    (e : p.arrow ≫ q.arrow = 𝟙 _) (x) :
    IsIso (p.atObj (q.pull.obj x) ≫ q.atObj x) := by
  rw [← comp_arrow, ← ident_arrow, arrow_eq] at e
  obtain ⟨i, h⟩ := e
  erw [← comp_at, ← h, ident_at, comp_id]
  infer_instance

private lemma iso_two_of_six_right {x y z w : T} (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ w)
    (h : IsIso (a ≫ b)) (k : IsIso (b ≫ c)) : IsIso c := by
  have e : (inv (a ≫ b) ≫ a) ≫ b = 𝟙 _ := by simp
  have f : b ≫ c ≫ inv (b ≫ c) = 𝟙 _ := by rw [← assoc,IsIso.hom_inv_id]
  have g : inv (a ≫ b) ≫ a = c ≫ inv (b ≫ c) := by
    rw [← comp_id (inv (a ≫ b) ≫ a), ← f, ← assoc, e, id_comp]
  have : IsIso b := ⟨_, f, by rwa [← g]⟩
  exact IsIso.of_isIso_comp_left b c

lemma reversible (p : TestTransformation U V) [IsIso p.arrow] : p.Reversible := by
  let q := out (inv p.arrow)
  have e : p.arrow ≫ q.arrow = 𝟙 _ := by simp [q,out_arrow]
  have k : q.arrow ≫ p.arrow = 𝟙 _ := by simp [q,out_arrow]
  constructor
  · rw [← comp_arrow, ← ident_arrow, arrow_eq] at e k
    obtain ⟨i, _⟩ := e
    obtain ⟨j, _⟩ := k
    let F := CategoryTheory.Equivalence.mk p.pull q.pull j.symm i
    exact inferInstanceAs F.functor.IsEquivalence
  · intro x
    exact iso_two_of_six_right _ _ _ (composite_iso e (p.pull.obj x)) (composite_iso k x)

end TestTransformation

end

end OAI.CategoryTheory.DG.DerivedBimodule
