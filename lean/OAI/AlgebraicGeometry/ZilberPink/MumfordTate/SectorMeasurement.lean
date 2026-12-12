module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ExpressionBounds
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.LocalSteps
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.HodgeQueries
import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseOps

/-!
# Measuring along the sectorLocus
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
variable {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]

def ExpressionBounds.target (r : ExpressionBounds X e) (k : ★ℝ) (y : Head X) : Case (X.track e).E :=
  ⟨asleep X e r.d y, asleep X e r.d y, weightGauge k r.w⟩

variable {I : Ix} {Z : ★Hall}

variable (X) in
abbrev arrival (f : ★(Pass Z X.X.H)) (b : PacketSteps Z I)
    {i} (p : CardAt (register b) i) : Head X := landing X (ride X f b i p)

variable (X e) in
abbrev returnMatrix (f : ★(Pass Z X.X.H)) (b : PacketSteps Z I)
    {i} (p : CardAt (register b) i) : GL (X.track e).E (★ℤ_[2]) :=
  asGL ℤ_[2] (X.track e).E ✧(gammaOn X.X f e (b.jump p))

structure PacketMeasurements (r : ExpressionBounds X e) (k : ★ℝ) (f : ★(Pass Z X.X.H)) (b : PacketSteps Z I) where
  U : SynchronizedLattices.{1} (sLog k) I.E
  β : U.Desk → ★ℝ
  meter (s : U.Spot) : Measure k (β s.1) r.v r.N (U.board s)
  pick (s : U.Spot) : CardAt (register b) s.2
  cost (s) : (r.target k (arrival X f b (pick s))).Costs k r.B
  chroma (s) : Both (Poly k) (Availability.chroma X e (arrival X f b (pick s)))
  marker {J} : Valid k J → U.Sync (fun s => (meter s).run J (Case.marker Unit))
  read {J} : Valid k J → U.Sync (fun s =>
    ValuedLattice.pull (J.pMap (returnMatrix X e f b (pick s)).val)
      ((meter s).run J (r.target k (arrival X f b (pick s)))))

end

lemma beacon_of_call : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {X : InternalSystem} {e : ★TensorExpr}
    [Finite (X.track e).E] (r : ExpressionBounds X e) {I : Ix} {Z : ★Hall}
    {f : ★(Pass Z X.X.H)} {b : PacketSteps Z I} {k α b₀ b₁ K x},
    Call X I (register b) k α b₀ b₁ K x (ride X f b) →
    (∀ i p, LowJump X k (ride X f b i p)) → Nonempty (PacketMeasurements r k f b) := by
  eventually M =>
  intro _ _ X e _ r I Z f b k α b₀ b₁ K x call low
  have := ‡finite_index r.scope.limited
  have g := r.scope.good
  obtain ⟨a⟩ := r.response call (‡high_std g r.marks call.place)
  refine ⟨a.U, a.β, a.meter, a.pick, ?_, a.chroma_bound, (fun h => a.marker Unit h), ?_⟩
  · intro s
    have c := a.cost s
    rw [a.exact_low s (low _ _)] at c
    exact ⟨r.fits _,r.fits _, c.relax (.cost (by exact_mod_cast r.price))⟩
  intro J h
  apply (a.read h).congr
  intro s
  have rq : ∀ i p, jumpMove X e (ride X f b i p) = returnMatrix X e f b p := by
    intro i p
    apply congrArg (asGL ℤ_[2] (X.track e).E)
    transfer [g]
    exact toHop_move g f e b p
  rw [rq, a.exact_low s (low _ _), display, awake_std]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
