module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.ComparisonAction
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Filtration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

/-!
# Maps of filtered comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

open Function

def Plains [M : World] [Arith M] (J I : Type) [FrameIx J] [FrameIx I] (b : iMat ℚ J I) : Prop :=
  ∀ (r : (ixOf J).E) (s : (ixOf I).E), Plain ☆(b r s)

def Models [M : World] [Arith M] {J I : Type} [FrameIx J] [FrameIx I]
    (b : iMat ℚ J I) (z : Matrix J I ℚ) : Prop :=
  asMat ℚ J I b = z.map (Rat.castHom (★ℚ))

lemma model : ∀ᵂ M, ∀ {J I : Type} [FrameIx J] [FrameIx I] {b},
    Plains J I b → ∃ z : Matrix J I ℚ, Models b z := by
  eventually M =>
  intro J I _ _ b plain
  unfold Plains Plain at plain
  choose z eq using plain
  refine ⟨of fun r s => z (toIx J r) (toIx I s),?_⟩
  unfold Models
  ext r s
  change asMat ℚ J I b r s = (z _ _ : ★ℚ)
  rw [eq]
  lin_transfer
  rfl

lemma model_base (K : Type) [Field K] [CharZero K] : ∀ᵂ M,
    ∀ [HasField M K] [HasAlgebra M ℚ K] [CharZero (★K)]
    {J I : Type} [FrameIx J] [FrameIx I] {b} {z : Matrix J I ℚ},
      Models b z → z.map (Rat.castHom (★K)) = asMat K J I ✧(b.map (algebraMap ℚ K)) := by
  eventually M =>
  intro _ _ _ J I _ _ b z m
  have e := ‡(asMat_algebraMap ℚ K) J I b
  unfold Models at m
  rw [← e,m]
  ext; simp

private lemma goodMap : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [FrameIx I] [FrameIx J]
    {U : InternalLogPanel X I} {Y : InternalLogPanel X J}
    {B : FilteredComparison S.diagram I} {C : FilteredComparison S.diagram J}
    [IndexWorld M] [LocalComparison S.twist]
    {b : iMat ℚ J I} {R : internalMatrix X J I}
    {f} {z : Matrix J I ℚ}, Acts g t U B → Acts g t Y C →
    ☆(U.LogPanelMap Y b R) → Models b z → RealizesMatrix g R f →
    B.snap.GoodMap C.snap f ∧ ∀ p, B.snap.rat C.snap f p = z := by
  eventually M =>
  intro _ _ S X g t I J _ _ _ _ _ _ U Y B C _ _ b R f z u y d m home
  rw [u.snap,y.snap]
  have r : (g.snap (I:=I) U).Realizes (g.snap (I:=J) Y) f (fun _ => z)
      (z.map (Rat.castHom (★ℚ_[2]))) := by
    refine LocalComparison.realizes I J _ _ f z b m (fun p => ⟨_,‡landing I J home p,?_⟩)
    transfer [d]
    exact d.agree _
  exact ⟨r.goodMap, fun p => congrFun r.rat.symm p⟩

lemma link_epi : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [FrameIx I] [FrameIx J]
    {U : InternalLogPanel X I} {Y : InternalLogPanel X J}
    {B : FilteredComparison S.diagram I} {C : FilteredComparison S.diagram J}
    [IndexWorld M] [LocalComparison S.twist]
    {b : iMat ℚ J I} {R : internalMatrix X J I}
    (_ : S.Pick), Through g.x t → Acts g t U B → Acts g t Y C →
    ☆(U.LogPanelMap Y b R ∧ Surjective b.mulVec) →
    Plains J I b → AcceptedMatrix (I:=I) (J:=J) g t R →
    ∃ f, RealizesMatrix g R f ∧ B.To C f ∧
      (Full g U B → Full g Y C → B.Out C f) := by
  eventually M =>
  intro _ _ S X g t I J _ _ _ _ _ _ U Y B C _ _ b R p through u y h pl app
  have d : ☆(U.LogPanelMap Y b R) := by transfer [h]; exact h.1
  obtain ⟨f,home⟩ := ‡approve_home I J app
  obtain ⟨z,m⟩ := ‡model pl
  obtain ⟨good,rat⟩ := ‡goodMap u y d m home
  refine ⟨f,home,?_⟩
  have proj : B.To C f := by
    refine ⟨good,‡horiz through u y app home ?_,(good.msurj p).mp ?_,?_⟩
    · transfer [d]; exact d.action
    · rw [rat,← surjective_mulVec_map_iff _ (Rat.castHom (★ℚ))]
      unfold Models at m
      rw [←m]
      lin_transfer [h]
      exact And.right
    · apply ModuleFlag.scale_injective (S.twist p)
      have land := ‡landing I J home p
      erw [ModuleFlag.scale_map,u.flag,y.flag,land]
      unfold JumpContext.panelFlag
      lin_simp
      congr 1; transfer [h]
      exact (h.1.epi h.2 _).1
  refine ⟨proj,fun wu wy => ⟨proj,fun q => ?_⟩⟩
  rw [rat]
  apply ModuleFlag.scale_injective (Rat.castHom (★ℂ))
  have mc := ‡(model_base ℂ) m
  rw [ModuleFlag.scale_map, wu p, wy p, mc]
  unfold JumpContext.weight
  lin_simp
  congr 1; transfer [h]
  exact (h.1.epi h.2 _).2

lemma link_mono : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [FrameIx I] [FrameIx J]
    {U : InternalLogPanel X I} {Y : InternalLogPanel X J}
    {B : FilteredComparison S.diagram I} {C : FilteredComparison S.diagram J}
    [IndexWorld M] [LocalComparison S.twist]
    {b : iMat ℚ J I} {R : internalMatrix X J I}
    (_ : S.Pick), Through g.x t → Acts g t U B → Acts g t Y C →
    Full g U B → Full g Y C →
    ☆(U.LogPanelMap Y b R ∧ Injective b.mulVec) →
    Plains J I b → AcceptedMatrix (I:=I) (J:=J) g t R →
    ∃ f, B.In C f := by
  eventually M =>
  intro _ _ S X g t I J _ _ _ _ _ _ U Y B C _ _ b R p through u y wu wy h pl app
  have d : ☆(U.LogPanelMap Y b R) := by transfer [h]; exact h.1
  obtain ⟨f,home⟩ := ‡approve_home I J app
  obtain ⟨z,m⟩ := ‡model pl
  obtain ⟨good,rat⟩ := ‡goodMap u y d m home
  refine ⟨f,good,‡horiz through u y app home ?_,(good.minj p).mp ?_,?_,fun q => ?_⟩
  · transfer [d]; exact d.action
  · rw [rat,← injective_mulVec_map_iff _ (Rat.castHom (★ℚ))]
    unfold Models at m
    rw [←m]
    lin_transfer [h]
    exact And.right
  · apply ModuleFlag.scale_injective (S.twist p)
    have land := ‡landing I J home p
    erw [ModuleFlag.scale_comap,u.flag,y.flag,land]
    unfold JumpContext.panelFlag
    lin_simp
    congr 1; transfer [h]
    exact (h.1.mono h.2 _).1
  · rw [rat]
    apply ModuleFlag.scale_injective (Rat.castHom (★ℂ))
    have mc := ‡(model_base ℂ) m
    rw [ModuleFlag.scale_comap, wu p, wy p, mc]
    unfold JumpContext.weight
    lin_simp
    congr 1; transfer [h]
    exact (h.1.mono h.2 _).2

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
