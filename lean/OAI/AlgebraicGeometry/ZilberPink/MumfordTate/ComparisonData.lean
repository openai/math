module

import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramBounds
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightEstimate
public import OAI.AlgebraicGeometry.ZilberPink.Availability.GradedSplitting
public import OAI.AlgebraicGeometry.ZilberPink.Availability.TargetProfile

/-!
# Mt adapter
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

lemma Still.frame {I : Type} [DecidableEq I] [Fintype I] {S : Summand I} {A : GL I ℂ} (h : Still S A.val) :
    ∃ g : GL S.s ℂ, post S ℂ * g.val = A.val * post S ℂ := by
  let X := read S ℂ * (A.val * post S ℂ)
  have e : post S ℂ * X = A.val * post S ℂ := by
    ext i j
    exact congrFun ((post_read S _).mpr (h (S.col_mem_over j))) i
  have r : (read S ℂ * A⁻¹.val * post S ℂ) * X = 1 := by
    rw [Matrix.mul_assoc,e,Matrix.mul_assoc,←Matrix.mul_assoc A⁻¹.val, Units.inv_mul,
      Matrix.one_mul, read_post]
  exact ⟨⟨X,_,mul_eq_one_comm.mp r,r⟩,e⟩

section
variable [M : World] [Arith M]
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

variable {f : Matrix I J (★ℤ)} {k : ★ℝ}
abbrev orbitalBound {I J : Type} (f : Matrix I J (★ℤ)) := (f.map zReal).map cxMap

lemma Cheap.cx (h : Cheap k f) : Inherit (Poly k) 1 1 (orbitalBound f) := by
  obtain ⟨a,b,r,c⟩ := h
  refine ⟨ComparisonGauge.unit.mpr ((ComparisonGauge.unit.mp a).cx.relax .poly), b.map cxMap, ?_,
    ComparisonGauge.unit.mpr ((ComparisonGauge.unit.mp c).cx.relax .poly)⟩
  rw [orbitalBound,← Matrix.map_mul,r,Matrix.map_one _ (map_zero _) (map_one _)]

lemma Cheap.up (h : Cheap k f) (hk : Huge k) {m} {X : GL J (★ℂ)} {Y : GL I (★ℂ)}
    (e : orbitalBound f * X.val = Y.val * orbitalBound f) (g : Casts Y m) (c : Both (Poly k) Y) :
    WeightLower k f (quiescent Y) := by
  have : Giant k := ⟨hk⟩
  obtain ⟨a,l,r⟩ := h.cx.2
  exact ⟨_,(g.of_inj e h.cx.inj).splitMono g (Both.of_sq e h.cx h.cx c) c e l (ComparisonGauge.unit.mp r)⟩
end

open Grid

def Steady [M : World] [Arith M] [BandRules M] [AutWorld M] {X : InternalSystem}
    {e : ★TensorExpr} [Finite (X.track e).E] (R : ExpressionBounds X e)
    (k : ★ℝ) (S : WeightSummand (X.track e)) [Finite S.deck.E] (y : Head X) :=
  Both (Poly k) (Availability.chroma X e y) → WeightLower k S.posts (asleep X e R.d y)

lemma steady : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E] (R : ExpressionBounds X e)
    {k} {S : WeightSummand (X.track e)} [Finite S.deck.E] {y : Head X},
    Huge k → Cheap k S.posts →
    ☆(∀ g ∈ (X.X.V.fiber y).mt, Still S (e.eval g).val) → Steady R k S y := by
  eventually M =>
  intro _ _ X e _ R k S _ y hk cheap still c
  obtain ⟨g,a⟩ := ‡casts_chroma R.scope.good R.marks y R.width
  rw [←a]
  have f : ∃ A : GL S.deck.E (★ℂ),
      orbitalBound S.posts * A.val = (Availability.chroma X e y).val * orbitalBound S.posts := by
    unfold orbitalBound WeightSummand.posts zReal cxMap Availability.chroma
    lin_transfer [still]
    intro still
    rw [pan_fiber,MHS.mu_apply,MHS.eval_action]
    exact (still _ (MHS.action_mem_mt _ _)).frame
  exact cheap.up hk f.choose_spec g c

section
variable [M : World] [Arith M]

abbrev MarkedTensor (X : InternalSystem) (e : ★TensorExpr) (m : ℤ) : iVec ℤ (X.track e).E :=
  ✧(fun i => wt e X.X.weight i - ⬡((m:★ℤ)))

abbrev TensorFlag (X : InternalSystem) (e : ★TensorExpr) (y : Head X) : iFlt ℂ (X.track e).E :=
  ✧(((X.X.V.fiber y).eval e).F)

structure Leads (X : InternalSystem) (e : ★TensorExpr)
    (k : ★ℝ) (v : IntegralColumns X e) (y : Head X) : Prop where
  near : ∃ u : iVec ℂ (X.track e).E, ☆(u ∈ ⬡(TensorFlag X e y) 0) ∧ Surf k ☆(dist (Int.cast ∘ v) u)

end

lemma leads : ∀ᵂ M, ∀ (X : InternalSystem) (e : ★TensorExpr)
    (k : ★ℝ) (v : IntegralColumns X e) (y : Head X),
    ☆(Int.cast ∘ v ∈ ⬡(TensorFlag X e y) 0) → Leads X e k v y := by
  eventually M =>
  intro X e k v y h
  refine ⟨✧(Int.cast ∘ v), ?_, Mist.zero.mono ?_⟩
  · transfer [h]; exact h
  · transfer; rw [dist_self]

lemma rigged : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E] {R : ExpressionBounds X e}
    {k} {v : IntegralColumns X e} {S : WeightSummand (X.track e)} [Finite S.deck.E] {m : ℤ} {y : Head X},
    Huge k → Cheap k S.posts → Subpower k ☆(‖v‖) →
    ☆(BelowThreshold ⬡(MarkedTensor X e m) v) → Steady R k S y →
    ☆(Rings S ⬡(MarkedTensor X e m) ⬡(TensorFlag X e y)) → Leads X e k v y →
    HeightControlled R k m S.posts (lone _ v) y := by
  eventually M =>
  intro _ _ X e _ R k v S _ m y hk cheap small submerged steady rings lead
  have wt : (fun i => ((R.w i - m:ℤ) : ★ℤ)) = asVec ℤ _ (MarkedTensor X e m) := by
    funext i
    rw [Int.cast_sub,show (R.w i : ★ℤ) = _ from congrFun R.marks.weight i]
    lin_transfer
    simp
  have asleep : asleep X e R.d y = asFlt ℂ _ (TensorFlag X e y) := by
    rw [‡asleep_eq R.scope.good R.marks]
    congr 1; transfer; rw [pan_fiber]
  refine ⟨cheap, steady, ?_, ?_, ‡lone_small _ _ (small.of_le (by transfer; exact le_rfl)),
     ‡lone_low _ _ wt (by transfer [submerged]; exact submerged)⟩
  · rw [asleep]
    have fits := R.fits y
    rw [asleep] at fits
    exact ‡rung S (by transfer; exact (MHS.opposed _).antiF) fits wt
      (by transfer [rings];exact rings)
  · obtain ⟨u,h,p⟩ := lead.near
    rw [asleep]
    exact ‡lone_leans _ _ _ u hk (by transfer [h];exact h) (p.mono (by transfer;exact le_rfl))

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
