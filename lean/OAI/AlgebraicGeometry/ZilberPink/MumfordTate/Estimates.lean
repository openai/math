module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.GroupBound
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Opposite
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.PolarExclusion
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.LocalGap
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.JetComparison

/-!
# Finish §M
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

private lemma twins : ∀ᵂ M, ∀ {X : InternalSystem} {s : ★(X.X.H.Mark)}
    {k : ★ℝ} {e : ★TensorExpr} {v : ★(e.idx X.X.n → ℤ)},
    Huge k → Standard ☆(stock e) → Subpower k ☆(‖v‖) →
    ☆(FixesTensor (X.X.V.fiber s).mt e v) →
    ∀ i, Twins X s k (ReturnEstimates.atIdx (i:=X.track e)
      ☆((e.eval (X.X.V.P s))⁻¹.val *ᵥ (Int.cast ∘ v)) i) := by
  eventually M =>
  intro X s k e v hk std small keeps i
  let f := ☆(e.plus .one)
  let z := ReturnEstimates.atIdx (i:=X.track e) ☆((e.eval (X.X.V.P s))⁻¹.val *ᵥ (Int.cast ∘ v)) i
  obtain ⟨a,b,n,t⟩ : ∃ a b : (X.track f).E, a ≠ b ∧ ∀ u : ★ℂ, u=z ∨ u= -z →
      ∃ w : IntegralColumns X f, ☆(TransverseCoordinate X.X s f a b u w) ∧ ☆(‖w‖) ≤ max ☆(‖v‖) 1 := by
    transfer +zeta [keeps]
    exact corks (i:=i) keeps rfl
  have one : Standard (1:★ℕ) := ⟨1, Nat.cast_one⟩
  refine ⟨f,((std.add one).add one).of_le ?_,a,b,n,?_⟩
  · transfer +zeta; rw [stock,stock]
  intro l
  obtain ⟨w,c,h⟩ := t (polarity z l) (by cases l; exact .inl rfl;exact .inr rfl)
  exact ⟨w,c,(small.max (Subpower.one hk)).of_le h⟩

theorem finish (opposite : ReturnEstimates.Opposite) : DegreeEstimates.MumfordTateBound := by
  unfold ReturnEstimates.Opposite at opposite
  unfold DegreeEstimates.MumfordTateBound
  eventually M =>
  intro _ _ X g t r size av
  have := ‡drops
  have sc : Scope X := ⟨g,t,r,size,av⟩
  constructor
  · intro _ _ _ _ _ _ hu std cheap i sand
    exact ‡orbitBounds sc std ⟨i,sand⟩ hu cheap
  · have := ‡ReturnEstimates.book
    intro s u e v hu std here pay small keeps i
    by_contra bad
    obtain ⟨k,η,r,hk,uk,lim,pos,rad,lo,hi,sup⟩ := ‡opposite hu bad
    exact ‡polar sc here hk (pay.step (ReturnEstimates.poly_low hk uk hu.nonneg))
      (‡twins hk std (small.trans_subpower uk hu.nonneg hk) keeps i)
      lim pos.1 (surf hk rad) lo hi sup
  intro _ _ _ _ std
  exact ‡gap sc std

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
