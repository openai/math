module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.ComparisonAction
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.LatticeGerms

/-!
# Compatibility of tangent families with period data
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

open FlagInterpolation

structure Valid {H : Hall} {I : Type} [DecidableEq I] [Fintype I]
    (U : LogPanel H I) (j : EmbeddingReturn H) (t : Plot H) (P : TangentData I) : Prop where
  shot : P.shot = U.shot j
  quiet : U.N = 0
  weight (p) : (U.V.fiber j.y).W p = std (-P.weight) (-p)
  flag : (U.V.fiber j.y).F = push (U.V.P j.y).val (std P.grade)
  move : Velocity t U.V P.conn

section
variable {H : Hall} {I : Type} [DecidableEq I] [Fintype I]
    {U : LogPanel H I} {j : EmbeddingReturn H} {t : Plot H} {P : TangentData I}

lemma Valid.W (h : Valid U j t P) : U.weight j.y = std (-P.weight) :=
  funext fun p => (h.weight _).trans (by rw [neg_neg])

lemma Valid.panelFlag (h : Valid U j t P) : U.panelFlag j.y = std P.grade := by
  funext p
  rw [LogPanel.panelFlag, Panel.drape,h.flag, glSub_inv]
  rw [OrderIso.symm_apply_eq,glSub_eq_map]; rfl
end

section
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
variable (g : JumpContext S X) (t : Test S X)
variable {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]

abbrev panelData (P : TangentFamily S (ixOf I)) (b w : I → ℤ) (A : Coeff S.K I) :=
  FilteredComparison.grid (ComparisonFamily.fromPointComparison S.twist I P.shot) b w A

def Records (P : TangentFamily S (ixOf I)) (B : FilteredComparison S.diagram I) : Prop :=
  ∃ b w A, CompatibleData I P b w A ∧ B = panelData P b w A

structure CompatiblePanel (U : InternalLogPanel X I) (B : FilteredComparison S.diagram I) : Prop where
  acts : Acts g t U B
  full : Full g U B
  still : B.snap.Still

lemma Records.writes {P : TangentFamily S (ixOf I)} {B : FilteredComparison S.diagram I} (r : Records P B)
    {Ω : RealizationRules S.diagram} {l d} (h : Ω.PinnedRealization l d B) :
    RealizesData Ω l d I P := by
  obtain ⟨_,_,_,s,rfl⟩ := r
  exact ⟨_,_,_,s,h⟩
end

lemma records_compatiblePanel : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]
    {U : InternalLogPanel X I} {P : TangentFamily S (ixOf I)} {B : FilteredComparison S.diagram I} (_ : S.Pick),
    Records P B → (∀ p D, ☆(Valid U ⬡(g.j p) ⬡(t D) ⬡(P p D))) → CompatiblePanel g t U B := by
  eventually M =>
  rintro _ _ _ S _ X g t I _ _ _ U P B a ⟨b,w,A,s,rfl⟩ h
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · unfold panelData FilteredComparison.grid JumpContext.snap
    dsimp only
    congr 1
    funext p
    have v := h p 0
    transfer +merge [v]; exact v.shot
  · intro p
    have v := h p 0
    have l := ‡(asFlt_std ℂ) I b ✧((⬡(P p 0)).grade) (by
      ext r
      rw [(s.label p r).1]
      lin_transfer; rfl)
    refine Eq.trans (funext fun _ => vecSpan_std ..) (l.trans ?_)
    unfold JumpContext.panelFlag
    congr 1
    transfer +merge [v]; exact v.panelFlag.symm
  · intro D
    refine ⟨✧((⬡(P a D)).conn),?_,?_⟩
    · change (A D).map _ = _
      ext r i
      rw [Matrix.map_apply, Subfield.coe_subtype,s.conn a]
      lin_transfer; rfl
    · have v := h a D
      transfer +merge [v]; exact v.move
  · intro p
    have v := h p 0
    have l := ‡(asFlt_std ℂ) I (-w) ✧(-(⬡(P p 0)).weight) (by
      ext r
      rw [Pi.neg_apply,Int.cast_neg,(s.label p r).2]
      lin_transfer; rfl)
    refine Eq.trans (funext fun _ => vecSpan_std ..) (l.trans ?_)
    unfold JumpContext.weight
    congr 1
    transfer +merge [v]; exact v.W.symm
  · apply LocalComparison.still
    intro p
    have v := h p 0
    transfer +merge [v]
    rw [v.shot]; exact v.quiet

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
