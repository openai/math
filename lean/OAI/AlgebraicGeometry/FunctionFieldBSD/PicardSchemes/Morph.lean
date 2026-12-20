module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Eval

/-!
# Morphisms between Picard schemes
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
variable {A D : AGp (Sp k)} {D' : AGp (Sp K)} {P : Lines X (over D.alg)}

/-- Natural additive transformations on sections are represented by group morphisms. -/
lemma yoneda_sec (v : ∀ T : Over (Sp k), Sec A T.hom →+ Sec D T.hom)
    (hv : ∀ {T U} (f : T ⟶ U) (a : Sec A U.hom),
      Sec.pull _ (Over.w f) (v U a) = v T (Sec.pull _ (Over.w f) a)) :
    ∃ g : A ⟶ D, ∀ T a, Sec.map g a = v T a := by
  let s := v (over A.alg) (Sec.identity A)
  let φ : A.alg ⟶ D.alg := ⟨s.hom, s.over⟩
  have h (T : Over (Sp k)) (a : Sec A T.hom) : a.hom ≫ φ.hom = (v T a).hom := by
    have e : Sec.pull _ a.over s = v T (Sec.pull _ a.over (Sec.identity A)) :=
      hv (secOver A T a) _
    rw [Sec.pull_identity] at e
    exact congrArg Sec.hom e
  have hadd : IsAdditive A D φ := by
    intro R _ p a b
    have e (a : A.pt p) : act A D φ p a = Sec.toPt (v (Over.mk p.hom) (Sec.ofPt a)) := by
      ext
      rw [act_val]
      exact h (Over.mk p.hom) (Sec.ofPt a)
    simp_rw [e, map_add]
  let f : A ⟶ D := ofAlg _ _ φ hadd
  have hf : f.alg = φ := ofAlg_alg φ hadd
  refine ⟨f, fun T a => Sec.ext ?_⟩
  rw [Sec.map_hom, hf]
  exact h T a

namespace RepresentsZero

lemma hom_ext (r : RepresentsZero X x D P) {g g' : A ⟶ D}
    (h : specializeLine X (toOver g.alg) P = specializeLine X (toOver g'.alg) P) :
    g = g' := by
  apply alg_injective
  have v := r.universal _ (Neutral.specialize r.neutral (toOver g.alg))
    (r.based.specialize (toOver g.alg))
  exact SFT.Hom.ext (congrArg Over.Hom.left (v.unique rfl h.symm))

lemma exists_morphism (r : RepresentsZero X x D P)
    {Q : Lines X (over A.alg)} (hn : Neutral X Q) (hb : Based X x Q) (ha : IsPrimitive A Q) :
    ∃ g : A ⟶ D, specializeLine X (toOver g.alg) P = Q := by
  let v (T : Over (Sp k)) : Sec A T.hom →+ Lines X T :=
    .mk' _ (isPrimitive_iff.mp ha T)
  let u (T : Over (Sp k)) : Sec A T.hom →+ picZero X x T :=
    (v T).codRestrict _ fun a =>
      ⟨hn.specialize (secOver A T a), hb.specialize _⟩
  let w (T : Over (Sp k)) := (r.equiv T).symm.toAddMonoidHom.comp (u T)
  have hw (T) (a : Sec A T.hom) : r.evaluate T (w T a) = ev A Q T a :=
    congrArg Subtype.val ((r.equiv T).apply_symm_apply (u T a))
  obtain ⟨g,hg⟩ := yoneda_sec w fun {T U} f a => r.evaluate_injective T (by
    rw [← r.specialize_evaluate, hw, hw, specialize_ev])
  refine ⟨g, ?_⟩
  have e := hw (over A.alg) (Sec.identity A)
  rw [← hg, ev_identity] at e
  change ev D P _ _ = Q at e
  rwa [ev_map, ev_identity] at e

end RepresentsZero

/-- Morphism of Picard schemes induced by a pointed map, characterized by compatibility
of universal families. No representation hypothesis needed for the predicate. -/
def Compatible (f : Y ⟶ X) (g : D ⟶ A) (P : Lines X (over D.alg)) (Q : Lines Y (over A.alg)) :
    Prop :=
  specializeLine Y (toOver g.alg) Q = restrictLine f P

variable {f : Y ⟶ X} {y : star k ⟶ Y} {g : D ⟶ A} {Q : Lines Y (over A.alg)}

lemma Compatible.id (P : Lines X (over D.alg)) :
    Compatible (𝟙 X) (𝟙 D) P P := by
  rw [Compatible, id_alg, restrictLine_id]
  exact specializeLine_id _

lemma Compatible.comp {B : AGp (Sp k)} {W : SchFT k}
    {f' : W ⟶ Y} {g' : A ⟶ B} {R : Lines W (over B.alg)}
    (h : Compatible f g P Q) (h' : Compatible f' g' Q R) :
    Compatible (f' ≫ f) (g ≫ g') P R := by
  rw [Compatible, comp_alg]
  change specializeLine _ (toOver g.alg ≫ toOver g'.alg) _ = _
  rw [← specializeLine_specializeLine, h', specialize_restrict, h, restrictLine_restrictLine]

lemma RepresentsZero.exists_compatible (r : RepresentsZero X x D P)
    (s : RepresentsZero Y y A Q) (hf : y ≫ f = x) :
    ∃ g : D ⟶ A, Compatible f g P Q :=
  s.exists_morphism (Neutral.restrict r.neutral f) (r.based.restrict hf) (by
    rw [IsPrimitive, specialize_restrict, specialize_restrict, specialize_restrict,
      r.add, map_add])

lemma Compatible.evaluate (h : Compatible f g P Q) (r : RepresentsZero X x D P)
    (s : RepresentsZero Y y A Q) (T : Over (Sp k)) (a : Sec D T.hom) :
    s.evaluate T (Sec.map g a) = restrictLine f (r.evaluate T a) := by
  change ev A Q _ _ = _
  rw [ev_map, h]
  exact specialize_restrict ..

lemma Compatible.onField (h : Compatible f g P Q) (r : RepresentsZero X x D P)
    (s : RepresentsZero Y y A Q)
    {c : SFT.Cart i X' X} {d : SFT.Cart i Y' Y} {f' : Y' ⟶ X'} (hf : d.Comm c f' f)
    (a : Sec D i) :
    s.onField d (Sec.map g a) = f'.hom.picMap (r.onField c a) := by
  rw [s.onField_eq, r.onField_eq, ← fiber_restrict hf, ← h, fiber_specialize]
  rfl

lemma Compatible.isIso_id {Q : Lines X (over A.alg)}
    (h : Compatible (𝟙 X) g P Q) (r : RepresentsZero X x D P) (s : RepresentsZero X x A Q) :
    IsIso g := by
  obtain ⟨g',h'⟩ := s.exists_compatible r (Category.comp_id x)
  refine ⟨g', r.hom_ext ?_, s.hom_ext ?_⟩
  · rw [h.comp h', Category.id_comp, Compatible.id P]
  · rw [h'.comp h, Category.id_comp, Compatible.id Q]

lemma RepresentsZero.exists_iso {Q : Lines X (over A.alg)}
    (r : RepresentsZero X x D P) (s : RepresentsZero X x A Q) :
    ∃ e : D ≅ A, specializeLine X (toOver e.hom.alg) Q = P := by
  obtain ⟨g,h⟩ := r.exists_compatible s (Category.comp_id x)
  have := h.isIso_id r s
  exact ⟨asIso g, h.trans (restrictLine_id _)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
