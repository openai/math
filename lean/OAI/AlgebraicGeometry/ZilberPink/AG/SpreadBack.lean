module

public import OAI.AlgebraicGeometry.ZilberPink.Varieties
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import all OAI.NumberTheory.Transcendence.Geo.Limit.AlgebraicallyClosedDescent

/-!
# Projectivity across algebraically closed subfields

Direct application of `Geo.Limit.of_baseChange_algClosed` in
`OAI.NumberTheory.Transcendence.MixedTate.Jets.Global.Source`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X : Type} [Var X] [QForm X]

open CategoryTheory.Limits

private lemma qspread_iff (P : MorphismProperty Scheme.{0}) [Spread.Spreads P]
    [P.IsStableUnderBaseChange] : P (qmodel X).π ↔ P (model X).π := by
  constructor
  · exact MorphismProperty.of_isPullback (qcart X).pb
  · intro h
    have : LocallyOfFinitePresentation (qmodel X).π :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    have : IsFP (qmodel X).π := .mk
    apply Geo.Limit.of_baseChange_algClosed P ℂ
    have sq : IsPullback (pullback.fst (qmodel X).π (Sp.map (algebraMap qbar ℂ)))
        (pullback.snd (qmodel X).π (Sp.map (algebraMap qbar ℂ))) (qmodel X).π
        (𝟙 _ ≫ Sp.map (algebraMap qbar ℂ)) := by
      rw [Category.id_comp]; exact .of_hasPullback ..
    exact MorphismProperty.of_isPullback (sq.of_right' (qcart X).pb) h

lemma qprojective_iff : IsProjective (qmodel X).π ↔ IsProjective (model X).π :=
  qspread_iff _

lemma qquasiProjective_iff : IsQuasiProjective (qmodel X).π ↔ IsQuasiProjective (model X).π :=
  qspread_iff _

end OAI.AlgebraicGeometry.ZilberPink.AG
