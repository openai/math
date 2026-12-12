module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Logarithms
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.JumpData
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix

/-!
# Actions on periods and filtrations
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

section
variable [M : World] [Arith M]

abbrev internalMatrix (X : InternalSystem) (J I : Type) [FrameIx J] [FrameIx I] :=
  ★(Matrix (⬡(ixOf J)).α (⬡(ixOf I)).α X.X.H.A)

abbrev InternalLogPanel (X : InternalSystem) (I : Type) [FrameIx I] :=
  ★(LogPanel X.X.H (⬡(ixOf I)).α)

variable {S : Scale} {X : InternalSystem} (g : JumpContext S X) (t : Test S X)
variable {I J : Type} [FrameIx I] [FrameIx J]

def AcceptedMatrix (R : internalMatrix X J I) : Prop :=
  ∀ (r : (ixOf J).E) (s : (ixOf I).E), Accepted g.x t ✧(R r s)

def RealizesMatrix (R : internalMatrix X J I) (f : Matrix J I S.K) : Prop :=
  f.map S.K.subtype = asMat ℂ J I ✧(R.map (X.X.H.eval ⬡(g.x)))

variable [AutWorld M] [TwoAdic M]
variable [DecidableEq I] [Fintype I]

abbrev JumpContext.snap (U : InternalLogPanel X I) :=
  ComparisonFamily.fromPointComparison S.twist I (fun p => ✧(U.shot ⬡(g.j p)))

abbrev JumpContext.panelFlag (U : InternalLogPanel X I) (p : S.Pick) :=
  asFlt ℂ I ✧(U.panelFlag (⬡(g.j p)).y)

abbrev JumpContext.weight (U : InternalLogPanel X I) (p : S.Pick) :=
  asFlt ℂ I ✧(U.weight (⬡(g.j p)).y)

structure Acts (U : InternalLogPanel X I) (B : FilteredComparison S.diagram I) : Prop where
  snap : B.snap = g.snap (I := I) U
  flag (p : S.Pick) : B.F.vecScale (S.twist p) = g.panelFlag (I := I) U p
  velocity (D) :
    ∃ A : iMat ℂ I I, (B.conn D).map S.K.subtype = asMat ℂ I I A ∧
      ☆(Velocity ⬡(t D) U.V A)

def Full (U : InternalLogPanel X I) (B : FilteredComparison S.diagram I) : Prop :=
  ∀ p : S.Pick, B.W.vecScale (Rat.castHom (★ℂ)) = g.weight (I := I) U p

end

lemma approve_home : ∀ᵂ M, ∀ {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    (I J : Type) [FrameIx I] [FrameIx J]
    {R : internalMatrix X J I}, AcceptedMatrix (I := I) (J := J) g t R → ∃ f : Matrix J I S.K, RealizesMatrix g R f := by
  eventually M =>
  intro S X g t I J _ _ R h
  unfold AcceptedMatrix Accepted at h
  choose z hz using h
  refine ⟨.of fun r s => z (toIx J r) (toIx I s),?_⟩
  rw [RealizesMatrix]; ext r s
  rw [Matrix.map_apply,of_apply,Subfield.coe_subtype,← (hz _ _).1]
  lin_transfer
  rfl

lemma approve_sight : ∀ᵂ M, ∀ {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    (I J : Type) [FrameIx I] [FrameIx J]
    {R : internalMatrix X J I} {f : Matrix J I S.K}, AcceptedMatrix (I := I) (J := J) g t R →
    RealizesMatrix g R f →
    ∀ D : Turn S, ((f.map D).map S.K.subtype) = asMat ℂ J I ✧(R.map (sight ⬡(t D))) := by
  eventually M =>
  intro S X g t I J _ _ R f h e D
  ext r s
  obtain ⟨z,ez,d⟩ := h (toIx J r) (toIx I s)
  have v : f r s = z := by
    apply S.K.subtype.injective
    unfold RealizesMatrix at e
    change f.map S.K.subtype r s = _
    rw [e, Subfield.coe_subtype, ← ez]
    lin_transfer; rfl
  rw [Matrix.map_apply, Matrix.map_apply,v,Subfield.coe_subtype,←d]
  lin_transfer; rfl

lemma landing : ∀ᵂ M, ∀ [AutWorld M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X}
    (I J : Type) [FrameIx I] [FrameIx J]
    {R : internalMatrix X J I} {f : Matrix J I S.K}, RealizesMatrix g R f →
    ∀ p, f.map (S.twist p) = asMat ℂ J I ✧(R.map (X.X.H.eval (⬡(g.j p)).y)) := by
  eventually M =>
  intro _ S X g I J _ _ R f e p
  unfold RealizesMatrix at e
  ext r s
  rw [Matrix.map_apply]
  change autApp p.aut (f.map S.K.subtype r s) = _
  rw [e]
  have h := g.stage.jump p
  unfold RightJump at h
  lin_transfer +merge [h]
  intro h
  rw [Matrix.map_apply,Matrix.map_apply,← h.1,← EmbeddingReturn.via, RingHom.comp_apply,h.2.1]
  rfl

lemma horiz : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] [FrameIx I] [FrameIx J]
    {U : InternalLogPanel X I} {Y : InternalLogPanel X J}
    {B : FilteredComparison S.diagram I} {C : FilteredComparison S.diagram J}
    {R : internalMatrix X J I} {f},
    Through g.x t → Acts g t U B → Acts g t Y C →
    AcceptedMatrix (J := J) (I := I) g t R → RealizesMatrix g R f →
    ☆(∃ N, ∀ s, (Y.V.P s).val * R.map (X.X.H.eval s) = N * (U.V.P s).val) →
    Horizontal B.conn C.conn f := by
  eventually M =>
  intro _ _ S X g t I J _ _ _ _ _ _ U Y B C R f through u y app home comp D
  obtain ⟨A,ea,va⟩ := u.velocity D
  obtain ⟨V,ev,vv⟩ := y.velocity D
  have er := ‡approve_sight I J app home D
  have pt := (through D).1
  apply Matrix.map_injective S.K.subtype.injective
  dsimp only
  unfold RealizesMatrix at home
  erw [Matrix.map_add _ (_root_.map_add _),Matrix.map_mul,Matrix.map_mul,ea,ev,er,home]
  lin_transfer +merge [pt,va,vv,comp]
  rintro rfl a v ⟨N,c⟩
  exact a.action v R N c

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
