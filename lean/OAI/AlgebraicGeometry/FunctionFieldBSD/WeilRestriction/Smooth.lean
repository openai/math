module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.NilLift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Definition

/-! Smoothness via lifting. -/

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

variable {X Y : Scheme.{0}} {f : Y ⟶ X} {R : AGp X} {G : AGp Y}

public theorem nilLift (r : WeilRes f R G) [IsAffineHom f] (h : NilLift G.alg.π) :
    NilLift R.alg.π := by
  intro T T' _ i _ _ x t e
  let g := pullback.fst t f
  let u := pullback.snd t f
  have sq : IsPullback g u t f := .of_hasPullback ..
  have := isAffine_of_isAffineHom g
  let g' := pullback.fst i g
  let j := pullback.snd i g
  have sq' : IsPullback g' (j ≫ u) (i ≫ t) f := (IsPullback.of_hasPullback i g).paste_vert sq
  let s := r.proj g' sq'.w ⟨x,e⟩
  obtain ⟨z,hz,hz'⟩ := h j s.hom u s.over
  obtain ⟨a,ha⟩ := (r.bijective sq).surjective ⟨z,hz'⟩
  have : Sec.pull i rfl a = ⟨x,e⟩ := by
    apply (r.bijective sq').injective
    rw [r.natural sq.w sq'.w rfl rfl pullback.condition a, ha]
    exact Sec.ext hz
  exact ⟨a.hom, congrArg Sec.hom this, a.over⟩

public theorem smooth (r : WeilRes f R G)
    [LocallyOfFinitePresentation R.alg.π] [IsAffineHom f]
    [Smooth G.alg.π] [IsQuasiProjective G.alg.π] :
    Smooth R.alg.π :=
  (r.nilLift (Smooth.nilLift _)).smooth

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes
