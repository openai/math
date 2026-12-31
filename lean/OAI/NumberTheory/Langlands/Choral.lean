module

public import OAI.NumberTheory.Langlands.Encore
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PowerFC
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.BookDetective
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Retained
import OAI.NumberTheory.Langlands.Harmonic.TraceProof
import OAI.NumberTheory.Langlands.Harmonic.Bump

/-!
# Principal FC spine package for cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions TimeGroup CompactlySupported Schatten

attribute [local instance] InnerProductSpace.complexToReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (H : Harmonic K)

/-- Analytic facts for the powers theorem and alignment: trace-class property
on smooth profiles, scalar line, and the criterion and approximation they give. -/
structure PowerAnalytic : Prop where
  line : H.HasLine
  smooth (b : C_c(TimeGroup K, ℂ)) : CylSmooth b → IsTraceClass (graphOp H b)
  smooth_real (b : C_c(TimeGroup K, ℝ)) : CylSmooth b → IsTraceClass (graphOpR H b)
  criterion : H.TensorCriterion
  approx : H.Approximable

lemma powerAnalytic [T2Space K] (line : H.HasLine)
    (h : ∀ g : C_c(TimeGroup K, ℂ), CylTest g → IsTraceClass (graphOp H g)) :
    H.PowerAnalytic := by
  have := line.nontrivial
  exact {
    line := line
    smooth := fun b hb => h b ⟨hb,b.hasCompactSupport⟩
    smooth_real := fun b hb => trace_class_real h b ⟨hb,b.hasCompactSupport⟩
    criterion := H.tensorCriterion
    approx := approximable h
  }

end OAI.NumberTheory.Langlands.Harmonic

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing HeckeLFunctions

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CompactLaws] [Points B.k] {H : Harmonic L.ground.K}
  (m : Metering (L.kit H))

/-- Principal compatibility, alignment and cohomology results for FC. -/
structure Choral : Prop where
  analytic : H.PowerAnalytic
  power (o) : L.PowerFC m o
  aligned : m.AlignPowers L.divDeg
  encore : m.CurveEncore L.divDeg L.divDegC

variable {L m}

namespace Choral

variable (c : L.Choral m)
include c

/-- For the given enumeration, the P2 antecedent for cohomology.
In particular use the album `(c.book o).album`. -/
abbrev book (o) : CurveBook m o :=
  (c.power o).plays.curveBook

theorem reprise (o) : (c.book o).album.Encore L.divDeg L.divDegC :=
  (c.encore.all o).choose_spec

theorem lights (P) (t p) :
    m.Lights P t p ↔ wtT H.quat t = wtP H L.divDeg P p := by
  obtain ⟨o⟩ := c.encore.retained
  exact (c.book o).aligned_iff L.divDeg (c.reprise o).plays.toPowers c.aligned P t p

theorem natural :
    H.NaturalKernel L.ground L.divDegC :=
  c.encore.natural

end Choral

theorem choral_from [HaveOmega B.k]
    (analytic : H.PowerAnalytic)
    (power : ∀ o, L.PowerFC m o)
    (aligned : m.AlignPowers L.divDeg)
    (base : ∀ ctx, ((L.game.curve true).stage true ctx).Global) :
    L.Choral m := by
  refine ⟨analytic, power, aligned, ⟨⟨L.numbered⟩, fun o => ?_⟩⟩
  have s := power o
  have := s.divPull
  have b := s.plays.curveBook
  exact ⟨b,b.encore (b.powerDetective s.enforces) aligned analytic.approx analytic.line
    (fun _ => base _) (fun f => L.divDeg_complex (ccOfReal_apply f))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
