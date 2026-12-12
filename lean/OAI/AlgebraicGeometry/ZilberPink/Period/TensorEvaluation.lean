module

public import OAI.AlgebraicGeometry.ZilberPink.Period.ConnectionEvaluation
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorField
public import OAI.AlgebraicGeometry.ZilberPink.Period.AlgebraicCoefficients

/-!
# Expression readout
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard FormalFlags

lemma PlaceIn.tensorSystem : ∀ᵂ M, ∀ {K : Type} [Field K] {f : K →+* ★ ℂ}
    {X : InternalSystem} {x}, PlaceIn f X x →
      ∀ e : ★ TensorExpr, PlaceIn f (X.tensorSystem e) ✧x := by
  eventually M =>
  intro K _ f X x h e a
  apply ‡PlaceIn.range h
  transfer; exact ⟨a,rfl⟩

private lemma tensorSystem_atVec (X : SystemData) (e : TensorExpr) (x d : X.i → ℂ) :
    (X.tensorSystem e).X.ω.atVec x d = lieAction e (X.X.ω.atVec x d) :=
  Form.act_atVec ..

lemma tensorConnection_iff_baseConnection : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    (f : K →+* ★ ℂ) (X : InternalSystem) (e : ★ TensorExpr) (x : X.Place) A,
    TensorConnection f X e x A ↔ BaseConnection f (X.tensorSystem e) ✧x A := by
  eventually M =>
  intro K _ _ f X e x A
  constructor
  · intro h D d hd
    refine (h D ✧d ?_).trans (congrArg (asMat ℂ _ _) ?_)
    · intro a; apply ‡DirectionData.read hd; transfer; exact ⟨a,rfl,rfl⟩
    · transfer; exact (tensorSystem_atVec ..).symm
  · intro h D d hd
    refine (h D ✧d ?_).trans (congrArg (asMat ℂ _ _) ?_)
    · intro a; apply ‡DirectionData.read hd; transfer; exact ⟨a,rfl,rfl⟩
    · transfer; exact tensorSystem_atVec ..

lemma TensorConnection.unique : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ ℂ} {X : InternalSystem} [Finite X.index.E] {e : ★ TensorExpr}
    {x}, PlaceIn f X x →
      ∀ {A B}, TensorConnection f X e x A → TensorConnection f X e x B → A = B := by
  eventually M =>
  intro K _ _ f X _ e x hx A B h k
  funext D
  obtain ⟨d,hd⟩ := ‡exists_tempo hx D
  exact Matrix.map_injective f.injective ((h D d hd).trans (k D d hd).symm)

lemma exists_tensorConnection : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K] {f : K →+* ★ ℂ} {X : InternalSystem},
    LimitedSize X → ☆(X.X.Good) → FormIn f X → ∀ {x}, PlaceIn f X x →
      ∀ {e : ★ TensorExpr}, Standard ☆(stock e) →
        ∃ A, TensorConnection f X e x A := by
  eventually M =>
  intro K _ _ f X l g h x hx e he
  obtain ⟨A,k⟩ := ‡exists_baseConnection (‡limitedSize_voice l g e he)
    (‡FormIn.tensorSystem h he) (‡PlaceIn.tensorSystem hx e)
  exact ⟨A,(‡tensorConnection_iff_baseConnection f X e x A).mpr k⟩

lemma TensorConnection.balanced : ∀ᵂ M, ∀ {K : Type} [Field K] [CharZero K]
    {f : K →+* ★ ℂ} {X : InternalSystem}, LimitedSize X → ☆(X.X.Good) →
      ∀ {x}, PlaceIn f X x → ☆(x ∈ X.X.base) →
        ∀ {e : ★ TensorExpr} [Finite (X.track e).E], Standard ☆(stock e) →
          ∀ {A}, TensorConnection f X e x A → Balanced A := by
  eventually M =>
  intro K _ _ f X l g x hx b e _ he A h
  refine ‡BaseConnection.balanced (‡limitedSize_voice l g e he) ?_ (‡PlaceIn.tensorSystem hx e) ?_
    ((‡tensorConnection_iff_baseConnection f X e x A).mp h)
  · transfer [g]
    exact g.tensorSystem e
  · transfer [b]; exact b

end OAI.AlgebraicGeometry.ZilberPink.Period
