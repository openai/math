module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Waiting

/-!
# Balance
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid Filter

lemma quiet : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]
    {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}
    {v : IntegralColumns X e} {S : WeightSummand (X.track e)} [Finite S.deck.E] {d : ★ℕ}
    (R : ExpressionBounds X e) (p : ℤ), ∀ {D r k},
    DyadicStep (2*D) r k → Deep X e D → OrbitContext X f m C → Subpower k C →
    ☆(Wake (gammaOn X.X f e) v S d) → Subpower k (d : ★ℝ) →
    Subpower k ☆(‖v‖) → Cheap k S.posts → ☆(BelowThreshold ⬡(MarkedTensor X e p) v) →
    (∀ y, Within X f m C y → Steady R k S y ∧
      ☆(Rings S ⬡(MarkedTensor X e p) ⬡(TensorFlag X e y)) ∧ Leads X e k v y) →
    ¬ ☆(WeightStep (gammaOn X.X f e) v r) := by
  eventually M =>
  intro _ _ _ X e _ Z f m C v S _ d R p D r k pace deep bay low wake size small cheap submerged h
  obtain ⟨δ,N,l,c⟩ := manifest (J:=S.deck.E) pace R p
  refine ‡sounding (R:=R) (N:=N) pace deep bay low wake size l (fun y t => ?_)
  obtain ⟨a,b,g⟩ := h y t
  exact c (‡rigged pace.huge cheap small submerged a b g)

lemma hush : ∀ᵂ M, ∀ [BandRules M] [JetComparison M] [AutWorld M]
    {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]
    {Z : ★Hall} {f : ★(Pass Z X.X.H)} {m : ★(Z.Mark)} {C}
    {v : IntegralColumns X e} {S : WeightSummand (X.track e)} [Finite S.deck.E] {d : ★ℕ}
    (R : ExpressionBounds X e) (p : ℤ),
    OrbitContext X f m C → ☆(Wake (gammaOn X.X f e) v S d) → ☆(BelowThreshold ⬡(MarkedTensor X e p) v) →
    (∀ᶠ k in atTop, ∀ y, Within X f m C y → Steady R k S y ∧
      ☆(Rings S ⬡(MarkedTensor X e p) ⬡(TensorFlag X e y)) ∧ Leads X e k v y) →
    ☆(Whole (gammaOn X.X f e) v) := by
  eventually M =>
  intro _ _ _ X e _ Z f m C v S _ d R p bay wake submerged h
  have q : ∀ᶠ r : ★ℕ in atTop, ¬ ☆(WeightStep (gammaOn X.X f e) v r) := by
    obtain ⟨D,deep,pos⟩ := ‡deep X e
    have pos' : 0 < 2*D := by positivity
    have t : Tendsto (fun r => radix (M:=M) r ^ (2*D)) atTop atTop :=
      tendsto_atTop_mono' _ (((‡tick_tock).eventually dawn).mono
        (fun _ g => le_self_pow₀ g.one_le pos'.ne')) ‡tick_tock
    filter_upwards [(‡tick_tock).eventually dawn,t.eventually (late C),
      t.eventually (late (d : ★ℝ)),t.eventually (late ☆(‖v‖)),
      t.eventually (‡cheap_late S),t.eventually h] with r hr a b c cheap h
    exact ‡quiet R p (‡paced hr pos') deep bay a wake b c cheap submerged h
  transfer [eventually_atTop.mp q]
  by_contra ne
  obtain ⟨a,w⟩ := stirs_some ne
  rename_i h
  obtain ⟨b,q⟩ := h
  exact q _ (le_max_right a _) (w.mono (le_max_left ..))

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
