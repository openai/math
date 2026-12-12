module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Conclusion
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.OrbitEstimates
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightCondition
import OAI.AlgebraicGeometry.ZilberPink.Availability.GradedFlags

/-!
# Uniform resources per expression
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid
section

variable [M : World] [Arith M] [BandRules M] [AutWorld M]

structure Scope (X : InternalSystem) : Prop where
  good : ☆(X.X.Good)
  tate : ☆(X.X.HasTate)
  weightCondition : ☆(WeightCondition X.X)
  limited : LimitedSize X
  av : Available X

structure ExpressionBounds (X : InternalSystem) (e : ★TensorExpr) [Finite (X.track e).E] where
  scope : Scope X
  stock : Standard ☆(stock e)
  d : (X.track e).E → ℤ
  w : (X.track e).E → ℤ
  marks : MarkGrades X e d w
  m : ℕ
  v : ℕ
  N : ℕ → ℕ
  B : ℕ
  width : InScale B d
  price : m ≤ B
  response {I L k α b₀ b₁ K x j F} :
    Call X I L k α b₀ b₁ K x j → High X e K.subtype (tplace X x) d F →
    Nonempty (Answer X m v N I L k b₀ b₁ K j e d w F)

lemma ExpressionBounds.fits {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]
    (r : ExpressionBounds X e) (y) : Fits r.B (asleep X e r.d y) :=
  r.width.fits.push (Units.isUnit _)

end

lemma receiver : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {X : InternalSystem}, Scope X →
    ∀ {e : ★TensorExpr} [Finite (X.track e).E], Standard ☆(stock e) →
    Nonempty (ExpressionBounds X e) := by
  eventually M =>
  intro _ _ X h e _ s
  obtain ⟨d,w,g⟩ := ‡MarkGrades.exists h.good h.limited s
  obtain ⟨n, en⟩ : Standard ☆(cost e) := s.of_le (by transfer; exact cost_le_stock _)
  obtain ⟨c,v,N,a⟩ := h.av
  obtain ⟨l,u⟩ := (Set.finite_range (fun i => (d i).natAbs)).bddAbove
  refine ⟨h,s,d,w,g,c*n,v,N,l+c*n,?_,by omega, fun call high => a ⟨call,s,en,g,high⟩⟩
  intro i
  have : (d i).natAbs ≤ l := u ⟨i,rfl⟩
  omega

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
