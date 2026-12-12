module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonMaps
import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.GradedFlag
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Constructions

/-! Comparing a woven cue with the picked analytic arc. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Transport HodgeMetric FlagGeneration.GeometricDetection
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

section
variable [M : World] [Arith M] {n : Ix} [Finite n.E] (X : EstimateFamily n)

abbrev travel (y : X.Mark) (a : X.Slope) (z : ★ℂ) :=
  asGL ℂ n.E ✧(X.travel y a z)

end

private lemma travel_moves : ∀ᵂ M, ∀ {n : Ix} [Finite n.E] {X : EstimateFamily n} {S : Scale} {y a u},
    S.Good → X.DepthBound S y u →
    Both S.Soft (X.P y) →
    (∀ ⦃z⦄, InSmallDisc S.Soft z → X.dance y a u z) →
    SmallDisc.Moves S.Soft (fun z => (X.travel y a z).val)
      (fun z => X.form (X.visit y a z) a) := by
  eventually M =>
  intro n _ X S y a u h r b q i j
  have := h.breeze_giant
  let f := ☆(fun z => (X.travel y a z).val i j)
  have e z : notate f z = (X.travel y a z).val i j := by
    unfold travel
    lin_transfer +zeta
    rfl
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro z w
    have d := q w
    transfer +zeta [d]
    exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp d.analytic _) _
  · intro z w
    have k : X.travel y a z = (X.P y)⁻¹ * X.P (X.visit y a z) := by
      unfold travel P
      lin_transfer
      rfl
    rw [e,k]
    exact (b.inv.mul (‡P_dance h r (q w))).val i j
  · intro z w
    refine ⟨e _,?_⟩
    unfold travel form
    lin_transfer +zeta [q w]
    intro d
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp d.deriv _) _).deriv

variable [Rules]

private lemma strings_view : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S : Scale} {y a u} {p W},
    S.Good → X.DepthBound S y u →
    Both S.Soft (X.P y) →
    (∀ ⦃z⦄, InSmallDisc S.Soft z → X.dance y a u z) →
    X.FormalSpecialization S p y a W → W.Ready →
    (fun r => (W.e r : ★ℤ)) = asVec ℤ n.E ✧X.e →
    ∀ (l : S.Pool p), l.d.DescendsToFractionField W.F ∧
      ∀ ⦃z⦄ (h : InSmallDisc S.Soft z), push (X.P y).val (l.view W.F h) = X.flag (X.visit y a z) := by
  eventually M =>
  intro _ _ n _ X S y a u p W h r b q v w labels l
  have straight ⦃z⦄ (t : InSmallDisc S.Soft z) : X.straight y a z := by
    have e := q t
    transfer [e]
    exact e.straight
  have ini : (X.travel y a 0).val = 1 := by
    unfold travel
    lin_transfer
    rw [HodgeEstimate.travel_zero]
    rfl
  obtain ⟨reel,view⟩ := l.weave w (g := fun z => X.frame (X.visit y a z))
    (S := {z | X.straight y a z}) straight v.form v.frame ini (‡travel_moves h r b q)
  refine ⟨reel, ?_⟩
  intro z t
  rw [view]
  change push _ (push _ (FlagInterpolation.std W.e)) = _
  rw [‡(asFlt_std ℂ) n.E _ _ labels]
  funext i
  unfold P travel frame flag
  lin_transfer [q t]
  intro d
  exact congrFun d.eq.symm _

lemma Cert.reads : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ {a W}, X.ArcInput S j a W → ∀ p, X.Reads S j p (X.direction S p a) W := by
  eventually M =>
  intro _ _ n _ X S d x j c h a W w p
  obtain ⟨_,r⟩ := ‡Cert.pitch c h p
  have b := ‡Cert.P c h p
  have e := (‡shotEq X S j p).P
  rw [e] at b
  have q := ‡dancing c.good r (‡ArcInput.slope w h p)
  have v := ‡strings_view h r b q (w.strings p) w.ready w.labels
  rw [← e] at v
  obtain ⟨l⟩ := ‡Scale.Good.pool h p
  have center := (v l).2 (wet_zero _)
  rw [SmallDisc.view_origin, ‡visit_zero] at center
  refine ⟨?_,center,fun m => (v m).1, ?_,?_,fun m _ t => (v m).2 t⟩
  · obtain ⟨casts,f⟩ := ‡Cert.casts c p
    exact ⟨⟨_,casts⟩,center.trans f.symm⟩
  · intro z t
    have u := q t
    transfer [u]; exact u.straight
  · intro z t
    have u := q t
    transfer [u]; exact u.cont

end OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
