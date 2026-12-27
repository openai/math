module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Recognizing a colimit of subobjects by its legs

For cube diagrams, componentwise suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Raw.Beacon

variable {I S A : Type*} [Category* I] [Category* S] [Category* A]

section

variable {X : I → A} {Y : A} (a : ∀ i, X i ⟶ Y)

/-- Colimit with monic legs, no transition data needed. -/
structure Reach : Prop where
  mono (i) : Mono (a i)
  climbs {i j} (_ : i ⟶ j) : ∃ u, u ≫ a j = a i
  ext {Z : A} {f g : Y ⟶ Z} : (∀ i, a i ≫ f = a i ≫ g) → f = g
  desc {Z : A} (f : ∀ i, X i ⟶ Z) :
    (∀ {i j}, (i ⟶ j) → ∀ u, u ≫ a j = a i → u ≫ f j = f i) →
    ∃ g : Y ⟶ Z, ∀ i, a i ≫ g = f i

namespace Reach

variable {a} (h : Reach a)

lemma of_isColimit {D : I ⥤ A} {c : Cocone D}
    (hc : IsColimit c) (m : ∀ i, Mono (c.ι.app i)) :
    Reach c.ι.app where
  mono := m
  climbs f := ⟨_,c.w f⟩
  ext := hc.hom_ext
  desc f e := by
    let d := Cocone.mk _ { app := f, naturality := fun _ _ g =>
      (e g _ (c.w g)).trans (Category.comp_id _).symm }
    exact ⟨_,hc.fac d⟩

abbrev up {i j : I} (f : i ⟶ j) := (h.climbs f).choose

lemma w {i j} (f : i ⟶ j) : h.up f ≫ a j = a i := (h.climbs f).choose_spec

abbrev diagram : I ⥤ A where
  obj := X
  map := h.up
  map_id i := by have := h.mono; rw [← cancel_mono (a i), h.w, Category.id_comp]
  map_comp {i j k} f g := by
    have := h.mono; rw [← cancel_mono (a k), Category.assoc, h.w, h.w, h.w]

abbrev cone : Cocone h.diagram :=
  Cocone.mk Y { app := a, naturality := fun _ _ f => (h.w f).trans (Category.comp_id _).symm }

def result : IsColimit h.cone := by
  have r (s : Cocone h.diagram) := h.desc s.ι.app (fun {i j} f u e => by
    have := h.mono
    rw [show u = h.up f from (cancel_mono (a j)).mp (e.trans (h.w f).symm)]
    exact s.w f)
  choose d w using r
  exact
    { desc := d
      fac := w
      uniq := fun s _ v => h.ext fun i => (v i).trans (w s i).symm }

lemma final (h : Reach a) (F : S ⥤ I) [F.Final] : Reach (fun s => a (F.obj s)) :=
  of_isColimit ((Functor.Final.isColimitWhiskerEquiv F h.cone).symm h.result) (fun _ => h.mono _)

end Reach
end

lemma Reach.of_app {X : I → S ⥤ A} {Y : S ⥤ A} {a : ∀ i, X i ⟶ Y}
    (h : ∀ s, Reach (fun i => (a i).app s)) : Reach a := by
  have m i s : Mono ((a i).app s) := (h s).mono i
  have w {i j : I} s (f : i ⟶ j) :
      (h s).up f ≫ (a j).app s = (a i).app s := (h s).w f
  let u {i j} (f : i ⟶ j) : X i ⟶ X j :=
    { app := fun s => (h s).up f
      naturality := fun s t g => by
        rw [← cancel_mono ((a j).app t), Category.assoc, Category.assoc, w,
          (a j).naturality, ← Category.assoc, w, (a i).naturality] }
  have v {i j} (f : i ⟶ j) : u f ≫ a j = a i := NatTrans.ext (funext fun s => w s f)
  refine
    { mono := fun i => ?_
      climbs := fun f => ⟨_,v f⟩
      ext := fun e => NatTrans.ext (funext fun s =>
        (h s).ext fun i => NatTrans.congr_app (e i) s)
      desc := ?_ }
  · exact ⟨fun _ _ e => NatTrans.ext (funext fun s =>
      (cancel_mono ((a i).app s)).mp (NatTrans.congr_app e s))⟩
  intro Z p e
  choose g fac using fun s => (h s).desc (fun i => (p i).app s) (fun {i j} f b t => by
    rw [show b = (h s).up f from (cancel_mono ((a j).app s)).mp (t.trans (w s f).symm)]
    exact NatTrans.congr_app (e f _ (v f)) s)
  refine ⟨⟨g, fun s t f => (h s).ext fun i => ?_⟩,
    fun i => NatTrans.ext (funext fun s => fac s i)⟩
  rw [← (a i).naturality_assoc, fac, ← Category.assoc, fac, (p i).naturality]

end BSD.P3.Raw.Beacon

end OAI.NumberTheory.BirchSwinnertonDyer
