module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Comparison
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Generation
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSystem

/-!
# Realizations for a system and its endomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

namespace LogPanel

def raw (X : SystemData) : LogPanel X.X.H X.X.n := plain X.X.V
def dualPair (X : SystemData) : LogPanel X.X.H (X.X.n × X.X.n) :=
  plain (X.X.V.tensor X.X.V.dual)

lemma valid_raw {X : SystemData} (good : X.X.Good) (j : EmbeddingReturn X.X.H) (t : Plot X.X.H) :
    Valid (raw X) j t (atTangent X (t.pt 0) j (sight t ∘ X.X.coord)) :=
  ⟨rfl,rfl,good.W _,good.F _,Velocity.root good t⟩

lemma valid_pair {X : SystemData} (good : X.X.Good) (j : EmbeddingReturn X.X.H) (t : Plot X.X.H) :
    let P := atTangent X (t.pt 0) j (sight t ∘ X.X.coord)
    Valid (dualPair X) j t (P.tensor P.dual) := by
  let e := TensorExpr.x.tens TensorExpr.x.dual
  refine ⟨?_,rfl,good.pan_W e _,good.pan_F e _,Velocity.rootEnd good t⟩
  exact (j.shot_tensor X.X.V X.X.V.dual).symm

end LogPanel

section
variable [M : World] [Arith M]

abbrev basePanel (X : InternalSystem) : InternalLogPanel X X.rank.E := ✧(LogPanel.raw X)
abbrev endomorphismPanel [IndexWorld M] (X : InternalSystem) : InternalLogPanel X (X.rank.E × X.rank.E) := ✧(LogPanel.dualPair X)

end

private lemma records_end : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist]
    (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    {P : TangentFamily S (ixOf I)} {B : FilteredComparison S.diagram I}, Records P B →
    Records (P.tensor P.dual) (B.tensor B.dual) := by
  eventually M =>
  rintro _ _ _ S _ I _ _ _ P _ ⟨_,_,_,s,rfl⟩
  refine ⟨_,_,_,‡compatible_tensor I I s (‡compatible_dual I s),?_⟩
  unfold panelData
  rw [←FilteredComparison.grid_dual,←FilteredComparison.grid_tensor,←LocalComparison.dual,←LocalComparison.tensor]
  congr 2
  funext p; transfer +merge; rfl

private lemma records_root : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M]
    {S : Scale} {X : InternalSystem} [Finite X.rank.E] (g : JumpContext S X)
    {A}, ☆X.X.Good → LimitedSize X →
    BaseConnection S.K.subtype X (tplace X g.x) A →
    ∃ B : FilteredComparison S.diagram X.rank.E, Records g.root B := by
  eventually M =>
  intro _ _ S X _ g A good lim beat
  obtain ⟨k,hk⟩ := ‡LimitedSize.bud lim
  have marks (r : X.rank.E) :
      ∃ b w : ℤ, ☆(X.X.grade r) = (b : ★ℤ) ∧ ☆(X.X.weight r) = (w : ★ℤ) := by
    have h : |☆(X.X.grade r)| ≤ (k : ★ℤ) ∧ |☆(X.X.weight r)| ≤ (k : ★ℤ) := by
      rw [abs_le,abs_le]
      transfer [hk,good]
      rw [Nat.cast_id] at hk
      rw [hk]
      exact ⟨good.grade r,good.weight r⟩
    obtain ⟨b,hb⟩ := standard_int_of_abs_le h.1
    obtain ⟨w,hw⟩ := standard_int_of_abs_le h.2
    exact ⟨_,_,hb,hw⟩
  choose b w e using marks
  refine ⟨_, b, w, A, ⟨?_,?_⟩, rfl⟩
  · intro p r
    rw [← (e r).1, ← (e r).2]
    have i : toIx X.rank.E r = r := rfl
    transfer [i]
    rw [i]
    exact ⟨rfl,rfl⟩
  · intro p D r s
    change (A D).map S.K.subtype r s = _
    rw [beat D (g.v D) (g.tempo D)]
    lin_transfer +merge; rfl

lemma core : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem} [Finite X.rank.E] (g : JumpContext S X)
    (_ : S.Pick) {t : Test S X} {A},
    ☆X.X.Good → LimitedSize X → Through g.x t →
    BaseConnection S.K.subtype X (tplace X g.x) A →
    ∃ B : FilteredComparison S.diagram X.rank.E, Records g.root B ∧
      CompatiblePanel g t (basePanel X) B ∧ CompatiblePanel g t (endomorphismPanel X) (B.tensor B.dual) := by
  eventually M =>
  intro _ _ _ S _ X _ g p t A good lim through beat
  have through' (D) :
      ☆((⬡(t D)).pt 0 = ⬡(g.x) ∧ sight ⬡(t D) ∘ X.X.coord = ⬡(g.v D)) := by
    have h := (through D).1
    have v := ‡tempo_unique (through D).2 (g.tempo D)
    transfer +merge [h,v]
    exact ⟨h,v⟩
  obtain ⟨B,r⟩ := ‡records_root g good lim beat
  refine ⟨B,r,‡records_compatiblePanel p r ?_,‡records_compatiblePanel p (‡records_end _ r) ?_⟩
  · intro q D
    have h := through' D
    transfer +merge [good,h]
    rw [←h.1, ←h.2]
    exact LogPanel.valid_raw good ..
  · intro q D
    have h := through' D
    transfer +merge [good,h]
    rw [←h.1, ←h.2]
    exact LogPanel.valid_pair good ..

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
