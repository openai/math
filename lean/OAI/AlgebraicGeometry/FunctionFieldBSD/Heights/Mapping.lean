module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Definition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SecBase

/-! Reformulate the Néron mapping property via sections. -/

@[expose] public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods CategoryTheory Limits Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
namespace NeronMapping

variable {B S T U : Scheme.{0}} {A : AGp B} {i : S ⟶ B}

theorem bijective (h : NeronMapping i A.alg.π)
    {a : U ⟶ T} {b : U ⟶ S} {t : T ⟶ B} {u : U ⟶ B} [Smooth t]
    (sq : IsPullback a b t i) (e : a ≫ t = u) :
    Bijective (Sec.pull (E := A) a e) := by
  rw [bijective_iff_existsUnique]
  intro x
  obtain ⟨f, ⟨ho, hp⟩, huniq⟩ := h t (sq.isoPullback.inv ≫ x.hom)
    (by rw [Category.assoc, x.over, ← e, sq.isoPullback_inv_fst_assoc])
  refine ⟨⟨f, ho⟩, Sec.ext ?_, fun y hy => Sec.ext (huniq y.hom ⟨y.over, ?_⟩)⟩
  · change a ≫ f = _
    rw [← cancel_epi sq.isoPullback.inv, sq.isoPullback_inv_fst_assoc, hp]
  · rw [← hy, Sec.pull_hom, sq.isoPullback_inv_fst_assoc]

theorem of_bijective (h : ∀ {T : Scheme.{0}} (t : T ⟶ B) [Smooth t],
    Bijective (Sec.pull (E := A) (s := t) (pullback.fst t i) rfl)) :
    NeronMapping i A.alg.π := by
  intro T t _ g hg
  obtain ⟨x, hx⟩ := (h t).2 ⟨g, hg⟩
  refine ⟨x.hom, ⟨x.over, congrArg Sec.hom hx⟩, ?_⟩
  rintro f ⟨ho, hp⟩
  exact congrArg Sec.hom (show ⟨f, ho⟩ = x from
    (h t).1 ((Sec.ext hp).trans hx.symm))

lemma bijective_res (h : NeronMapping i A.alg.π) : Bijective (Sec.res (A := A) i) :=
  h.bijective (.of_vert_isIso_mono (snd := 𝟙 _) ⟨by simp⟩) _

lemma bijective_base (h : NeronMapping i A.alg.π)
    {C : AGp S} (a : AGp.Cart i C A) :
    Bijective (Sec.base a) :=
  (Sec.cart a (Category.id_comp _)).symm.bijective.comp h.bijective_res

/-- Smooth base change. -/
theorem base (h : NeronMapping i A.alg.π) {u : T ⟶ B} [Smooth u]
    {C : AGp T} (a : AGp.Cart u C A)
    {j : U ⟶ T} {k : U ⟶ S} (sq : IsPullback j k u i) :
    NeronMapping j C.alg.π := by
  apply of_bijective
  intro R t _
  let p := pullback.fst t j
  have hp := h.bijective ((IsPullback.of_hasPullback t j).paste_vert sq)
    (Category.assoc p t u).symm
  have e : ⇑(Sec.pull (E := C) (s := t) p rfl) =
      (Sec.cart a rfl).symm ∘ Sec.pull p (Category.assoc p t u).symm ∘ Sec.cart a rfl := by
    funext x
    exact (AddEquiv.eq_symm_apply _).mpr (Sec.pull_cart p rfl _ _ _ _).symm
  rw [e]
  exact (Sec.cart a rfl).symm.bijective.comp (hp.comp (Sec.cart a rfl).bijective)

lemma restrict (h : NeronMapping i A.alg.π) {u : T ⟶ B} [Smooth u] [Mono u]
    {C : AGp T} (a : AGp.Cart u C A) {j : S ⟶ T} (e : j ≫ u = i) :
    NeronMapping j C.alg.π :=
  h.base a (.of_vert_isIso_mono (snd := 𝟙 _) ⟨by rw [e, Category.id_comp]⟩)

end NeronMapping
end OAI.AlgebraicGeometry.FunctionFieldBSD
