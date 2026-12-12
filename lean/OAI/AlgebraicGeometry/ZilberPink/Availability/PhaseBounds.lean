module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonMaps
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Sector
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarShifts

/-! PhaseEstimate at a phase. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Transport HodgeMetric FlagGeneration.GeometricDetection
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

namespace HodgeEstimate

variable {n : Type} [Fintype n] [DecidableEq n]

structure PhaseEstimate (X : HodgeEstimate n) (p : EmbeddingReturn X.hall) (a : X.ι → ℂ) (t : ℝ) (s τ : ℂ) (m : ℤ)
    (N : Smooth n) : Prop where
  hit (a₀) : p.φ ∘ a₀ = a → X.V.vine.Hit (X.b.arc p.x a₀) p.φ s (τ + m) N
  bound : N.B.L = X.V.pairing.L
  move : (X.shot p).move m = N.m
  anti : N.B.Antipodal X.V.w N.F
  polar : both N.B.isUnit.unit ≤ X.K
  frame : ∃ g : GL n ℂ, (∃ e, OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame N.B N.F e g.val) ∧
    both ((GeneralLinearGroup.map (algebraMap ℝ ℂ) (X.gaugeAt p.y t))⁻¹ * g) ≤ X.K
  blur : ∃ g : GL n ℂ, ‖g.val - 1‖ ≤ Real.exp (-t/2) ∧
    N.F = push g.val (push ((X.shot p).spin τ).val (X.hodge (X.walk p.y a s)))

private lemma Good.receipt {X : HodgeEstimate n} {d : ℕ} {a : X.ι → ℂ} {u : ℝ}
    (h : X.Good d) {p : EmbeddingReturn X.hall} (r : X.Ready p.y u) (ha : ‖a‖ ≤ Real.exp u)
    {s : ℂ} (hs : ‖s‖ < Real.exp (-(X.K * u)))
    {t τ} (ht : X.K * u ≤ t) (hq : ‖Puiseux.q τ‖ = Real.exp (-t)) (hz : τ.re ∈ Set.Icc 0 1) (m : ℤ) :
    ∃ N, X.PhaseEstimate p a t s τ m N := by
  obtain ⟨hit,c,blur⟩ := h.note r ha hs ht hq (by rw [abs_of_nonneg hz.1]; exact hz.2) m
  let N := X.note p a s τ m
  have b : N.B.Antipodal X.V.w N.F := h.periodVariation.vine_anti _
  obtain ⟨_,_,g⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive b.1
  refine ⟨N,hit,rfl,rfl,b,?_,⟨g.isUnit.unit,⟨_,g⟩,c _ _ g⟩, blur⟩
  rw [both,GeneralLinearGroup.coe_inv]
  exact h.cuspEstimate.polar

end HodgeEstimate

namespace EstimateFamily

section
variable [M : World] [Arith M] {n : Ix} (X : EstimateFamily n) (S : Scale)

abbrev PhaseEstimate (j : S.Pick → X.Step) (a : X.Slope) (v : S.Visitor) (N : Scale.Sm n) :=
  ☆(X.PhaseEstimate (⬡(j v.p)) (⬡(X.direction S v.p a))
    (⬡(S.C*S.k)) (⬡(v.phase.s)) (⬡(v.phase.sector)) (⬡(v.phase.turn)) N)

end

lemma Cert.receipt : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ {a W}, X.ArcInput S j a W → ∀ v, ∃ N, X.PhaseEstimate S j a v N := by
  eventually M =>
  intro _ _ n _ X S d x j c h a W w v
  obtain ⟨u,r⟩ := ‡Cert.pitch c h v.p
  have ha := (‡ArcInput.slope w h v.p).trans r.breeze
  have hs := r.wet (v.wet h)
  have ht := r.le.trans h.le_Ck
  obtain ⟨hz,e,-⟩ := ‡Scale.Phase.normal h v.phase
  have q : cnorm ☆(Puiseux.q (⬡(v.phase.sector))) = S.rw := by rw [e]; exact v.phase.radius_q
  have k := c.good
  transfer [k,r.ready,ha,hs,ht,q,hz]
  exact k.receipt ‹_› ha hs ht q hz _

private abbrev fArc [M : World] {n : Ix} (f : Scale.Fl n) := ★(Arc f.B)

lemma Cert.borne : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ {a W}, X.ArcInput S j a W → ∀ {N : S.PhaseSection n}, (∀ v, X.PhaseEstimate S j a v (N v)) →
      S.SeedSection X.flower N := by
  eventually M =>
  intro _ _ n _ X S d x j c h a W w N t
  -- Keep flower expression explicit for transfer
  obtain ⟨r,e⟩ : ∃ r : fArc X.flower, ☆(r = X.b.arc x a) := by transfer; exact ⟨_,rfl⟩
  refine ⟨r,?_,?_⟩
  · intro z g
    have u : (∃ i, X.startPt x i = z) ∨ ∃ i, X.valAt a i = z := by
      transfer [e,g]
      rw [e] at g
      exact g
    rcases u with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact c.pin i
    · exact w.pin i
  · intro v
    specialize t v
    have k := (c.admits v.p).right
    have q := (‡Scale.Phase.normal h v.phase).eq
    transfer [e,t,k,q]
    rw [e, ← k.1, ← k.2, ← q]
    exact t.hit _ (by rw [k.2]; rfl)

end EstimateFamily
end OAI.AlgebraicGeometry.ZilberPink.Availability
