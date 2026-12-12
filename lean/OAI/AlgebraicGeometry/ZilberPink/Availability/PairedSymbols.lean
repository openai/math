module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.BoundedSample
import OAI.AlgebraicGeometry.ZilberPink.Availability.SymbolOps
import OAI.AlgebraicGeometry.ZilberPink.Availability.DyadicSample

/-! Powered symbol of a pair of cues. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Transport HodgeMetric FlagGeneration.GeometricDetection
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

open Scale
variable [Rules]

lemma Cert.symbol (nearOrbit : DeligneBound) : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ {a W}, X.ArcInput S j a W →
    ∃ N, S.Symbol (X.snap S j) W.F (X.gauge S j) X.tone N ∧ S.SeedSection X.flower N := by
  eventually M =>
  intro _ _ n _ X S d x j c h a W w
  have service := ‡Cert.receipt c h w
  choose N r using service
  have b := ‡Cert.borne c h w r
  have move (v : S.Visitor) : (X.snap S j).move v.p v.phase.turn = sailMove (N v) := by
    rw [(‡shotEq X S j _).move]
    apply congrArg (asGL ℚ_[2] _)
    specialize r v
    transfer [r]; exact r.move
  have unit p m : Both Limited ((X.snap S j).move p m) := by
    obtain ⟨v,e,_,t⟩ := ‡Visitor.exists_turn p ⟨le_rfl,h.width⟩ m
    rw [← e, ← t,move]
    exact (‡sailMove_regular n.E _ (‡regular_borne c.rooted b v)).2

  have read := ‡Cert.reads c h w
  refine ⟨N,?_,b⟩
  refine {
    admissible := ⟨_,‡Cert.gauge_cost c h⟩
    sound := {
      casts := ⟨_,fun p => (‡Cert.casts c p).1⟩
      H := ‡(Cert.H nearOrbit) c h
      P := ‡Cert.P c h
      spin := ‡Cert.spin c h
      across := fun _ _ _ _ => (unit _ _).mul (unit _ _).inv
    }
    good := w.ready.good
    horizontal := w.horizontal
    reel p := (read p).reel
    painted p := (read p).painted
    bound := ⟨d,?_⟩
    gloss v := ‡Cert.gloss c h (r v)
    move := move
    blur v := ‡Cert.blur c h w (r v)
  }
  intro v
  specialize r v
  have k := c.good
  transfer [r,k]
  rw [r.bound]; exact k.L_le

lemma Cert.measured (nearOrbit : DeligneBound) : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ {a W b V}, X.ArcInput S j a W → X.ArcInput S j b V →
    (mill S).LReal ((X.snap S j).tensor (X.snap S j).dual)
      (W.F.tensor (FlagGeneration.dualF V.F)) (X.duo S j) := by
  eventually M =>
  intro _ _ n _ X S d x j c h a W b V w v
  have := ‡indexWorld
  obtain ⟨N,p,s⟩ := ‡(Cert.symbol nearOrbit) c h w
  obtain ⟨N',p',s'⟩ := ‡(Cert.symbol nearOrbit) c h v
  have e := ‡Symbol.tensor h p (‡Symbol.dual p')
  rw [add_neg_cancel] at e
  exact .fuel ⟨inferInstance,_,e,.atom c.rooted s s'⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
