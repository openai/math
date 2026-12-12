module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Certificate
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FrameExpansion

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Descent of flat frame identities
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

namespace InternalDetector

open FormalFlags

def FrameDescent [M : World] [Arith M] : Prop :=
  ∀ {n : Ix} [Finite n.E] (Y : EstimateFamily n) (e : n.E → ℤ) (d : ★ℕ),
    ☆(Y.Good d) → Labels Y e → ∀ z, RegularCenter Y z →
    FlatFrame e (Y.frame z) (frameGradient Y · z) (formAt Y · z)
      (fun i j => formGradient Y i j z)

omit [Tangent.Current] in
private lemma descend {n R : Type} [Field R] (K : Subfield R) (A : Sq n R) (h : ∀ r c, A r c ∈ K) :
    ∃ B : Sq n K, B.map K.subtype = A :=
  ⟨of fun r c => ⟨_, h r c⟩, rfl⟩

private lemma compatibleFrame_aux : ∀ᵂ M, CostCriterion → FrameDescent →
    ∀ [AutWorld M] {n : Ix} [Finite n.E] (Y : EstimateFamily n) [Finite (Ax Y)]
      {S : Scale} [IsAlgClosed S.K] {y d u}, Y.Cert S d y u →
      ☆(FrameDepth Y ⬡((d:★ℕ))) → Holds Y S.K y → RegularCenter Y y →
      ∀ e, Labels Y e → Nonempty (CompatibleFrame Y S y) := by
  eventually M =>
  intro cr leg _ n _ Y _ S _ y d u certY hc h hy e he
  have pin (i : Ax Y) : loc Y y i ∈ S.K := by
    obtain ⟨j,hj⟩ : ∃ j : Y.Axis, ☆(j=i) := by transfer; exact ⟨_,rfl⟩
    exact via_eq (certY.pin j) (by transfer [hj]; rw [hj])
  let ι : CenterCoordinates S Y y := ⟨fun i => ⟨_,pin i⟩, fun _ => rfl⟩
  have overS : S.Over ☆Y.E := by
    have o := certY.rooted.over
    unfold Scale.Over at *
    transfer [o]; exact o
  obtain ⟨cg,co⟩ := ‡expand_frame cr ι overS (standard_natCast d) hc
  have gk (r c) : Y.frame y r c ∈ S.K := by
    simp only [EstimateFamily.frame, asMat, of_apply, idIx]
    exact via_eq (h.frame r c) (by transfer; rfl)
  have fk (i r c) : formAt Y i y r c ∈ S.K := by
    obtain ⟨j,hj⟩ : ∃ j : Y.Axis, ☆(j=i) := by transfer; exact ⟨_,rfl⟩
    simp only [formAt, asMat, of_apply, idIx]
    exact via_eq (h.form j r c) (by transfer [hj]; rw [hj]; rfl)
  obtain ⟨g,hg⟩ := descend _ _ gk
  choose a ha using fun i => descend _ _ (fk i)
  exact ⟨ι,hy,e,he,g,a,hg,ha,cg,co,leg Y e d certY.good he⟩

lemma compatibleFrame : ∀ᵂ M, CostCriterion → FrameDescent → InverseClosed →
    ∀ [AutWorld M] {X : InternalSystem} {n : Ix} [Finite n.E] {Y : EstimateFamily n} [Finite (Ax Y)]
    {w : InternalDetector X Y} {m d s}, w.SatisfiesBounds m d s →
    ∀ {S v g}, TangentStage S X s v g → Nonempty (CompatibleFrame Y S (w.pass s)) := by
  eventually M =>
  intro cr leg sealedH _ X n _ Y _ w m d s h S v g c
  have := c.stage.closed
  obtain ⟨e,he⟩ := ‡labels h
  refine ‡compatibleFrame_aux cr leg Y (‡cert sealedH h c) ?_ (‡holds h c) (‡fresh h) e he
  obtain ⟨k,-,h⟩ := h
  transfer [h]
  let := w.dec
  exact ⟨fun r c => (h.boundedGauge.programBounds r c).1, fun i r c => (h.boundedDetector.form _ r c).1⟩
