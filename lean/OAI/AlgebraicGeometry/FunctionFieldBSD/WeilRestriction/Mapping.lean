module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Mapping
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Definition

/-! Restriction of scalars preserves Néron mapping. -/

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {i : X' ⟶ X} {j : Y' ⟶ Y} {f' : Y' ⟶ X'}
  {R : AGp X} {G : AGp Y}

public theorem mapping (r : WeilRes f R G)
    (sq : IsPullback j f' f i) (h : NeronMapping j G.alg.π) :
    NeronMapping i R.alg.π := by
  apply NeronMapping.of_bijective
  intro T t _
  let a := pullback.fst t i
  let b := pullback.snd t i
  let g := pullback.fst t f
  let u := pullback.snd t f
  let g' := pullback.fst a g
  let c := pullback.snd a g
  have v : IsPullback g u t f := .of_hasPullback ..
  have q : IsPullback g' c a g := .of_hasPullback ..
  have v' := q.paste_vert v
  have w : IsPullback c (g' ≫ b) (u ≫ f) i := by
    rw [← v.w]; exact q.flip.paste_vert (.of_hasPullback ..)
  have e : (c ≫ u) ≫ f = _ := (Category.assoc ..).trans w.w
  have k : IsPullback c (sq.lift _ _ e) u j :=
    IsPullback.of_bot (by rw [sq.lift_snd]; exact w) (sq.lift_fst ..).symm sq
  have H : (r.proj g' v'.w) ∘ Sec.pull (s := t) a rfl =
      Sec.pull c rfl ∘ r.proj g v.w :=
    funext (r.natural v.w v'.w rfl rfl q.w)
  change Bijective (Sec.pull (E := R) (s := t) a rfl)
  rw [← (r.bijective v').of_comp_iff', H]
  exact (h.bijective k rfl).comp (r.bijective v)

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes
