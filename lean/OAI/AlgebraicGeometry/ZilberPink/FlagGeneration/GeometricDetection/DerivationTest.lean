module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.InternalDetector

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Testing coefficients with tangent plots
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

omit [Tangent.Current] in
lemma TangentPlots.mem [M : World] [Arith M] {X s K g} (l : TangentPlots X s K g)
    {k : ★ℕ} (hk : Standard k) (a : ★(X.X.H.A)) (ha : ☆(a ∈ coordinateStage X.X k))
    {z : ★ℂ} (e : ☆(X.X.H.eval s a) = z) : z ∈ K := by
  obtain ⟨x,hx,-⟩ := l.2 hk a ha
  rw [← e, ← hx]
  exact x.prop

namespace InternalDetector

lemma rooted : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ {S v g}, TangentStage S X s v g → S.Rooted Y.flower := by
  eventually M =>
  rintro X n Y w m d s ⟨k,hk,h⟩ S v g c
  refine ⟨?_, ⟨_, (standard_natCast d).max hk, ?_⟩, ?_⟩
  · have e := c.stage.overE
    unfold Scale.Over at *
    transfer [h,e]
    exact ⟨w.j.le.trans e.1, fun i p x => e.2 i p ⟨x, w.j.le x.prop⟩⟩
  · transfer [h]
    exact h.flower
  · intro z hz
    obtain ⟨a,ha,ea⟩ : ∃ a : ★(X.X.H.A), ☆(a ∈ coordinateStage X.X k) ∧ ☆(X.X.H.eval s a) = z := by
      transfer [h,hz]
      exact h.pins z hz
    exact c.listen.mem hk a ha ea

lemma pin : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ {S v g}, TangentStage S X s v g →
      ∀ i, Y.startPt (w.pass s) i ∈ S.K := by
  eventually M =>
  rintro X n Y w m d s ⟨k,-,h⟩ S v g c i
  refine c.listen.mem (standard_natCast d) ✧(w.j.ψ (Y.B.face.X i)) ?_ ?_
  · transfer [h]
    let := w.dec
    exact h.boundedDetector.coords i
  · transfer
    change _ = Y.hall.loc (w.j.lift _) (Y.B.face.X i)
    rw [w.j.loc_lift]
    rfl

section
variable [M : World] {n : Ix} (Y : EstimateFamily n)

/-- The coefficient at the center belongs to the chosen subfield. -/
structure Holds [Arith M] (K : Subfield (★ℂ)) (y : Y.Mark) : Prop where
  frame (r c : n.E) : ☆(Y.frame y r c) ∈ K
  pol (r c : n.E) : ☆(faceVal Y.B y (Y.V.J r c)) ∈ K
  form (i : Y.Axis) (r c : n.E) : ☆(faceVal Y.B y (Y.V.ω (some i) r c)) ∈ K

end

private abbrev read {X : SystemData} {n : FI} {Y : HodgeEstimate n.α} (w : DetectorData X Y)
    (a : Y.B.A) := w.j.ψ (Y.B.base.ψ a)

private lemma eval_read {X : SystemData} {n : FI} {Y : HodgeEstimate n.α} (w : DetectorData X Y)
    (s : X.X.H.Mark) (a : Y.B.A) :
    X.X.H.eval s (read w a) = faceVal Y.B (w.pass s) a := by
  change _ = Y.hall.loc (w.j.lift s) (Y.B.base.ψ a)
  rw [w.j.loc_lift]
  rfl

lemma holds : ∀ᵂ M,
    ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ {S v g}, TangentStage S X s v g → Holds Y S.K (w.pass s) := by
  eventually M =>
  rintro X n Y w m d s ⟨k,-,h⟩ S v g c
  have mem := c.listen.mem (standard_natCast d)
  constructor
  · intro r j
    refine mem ✧(read w (Y.g r j)) ?_ (by transfer; exact eval_read ..)
    transfer [h]
    exact (h.boundedGauge.programBounds r j).2
  · intro r j
    refine mem ✧(read w (Y.V.J r j)) ?_ (by transfer; exact eval_read ..)
    transfer [h]
    let := w.dec
    exact (h.boundedDetector.pol r j).2
  · intro i r j
    refine mem ✧(read w (Y.V.ω (some i) r j)) ?_ (by transfer; exact eval_read ..)
    transfer [h]
    let := w.dec
    exact (h.boundedDetector.form _ r j).2

lemma sharp : ∀ᵂ M, ∀ {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} {w : InternalDetector X Y} {d s},
    w.SatisfiesBounds 0 d s → Y.Sharp := by
  eventually M =>
  rintro X n Y w d s ⟨k,-,h⟩
  obtain ⟨b,le,p⟩ : ∃ b : ★ℕ, b ≤ d ∧ ☆(Y.Sharp b) := by
    transfer [h]
    let := w.dec
    unfold HodgeEstimate.Sharp
    rw [h.region_eq]
    exact h.boundedDetector.precise (by simp)
  exact ⟨b,(standard_natCast d).of_le le,p⟩
