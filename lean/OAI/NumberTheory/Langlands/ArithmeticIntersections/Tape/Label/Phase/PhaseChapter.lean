module

public import OAI.NumberTheory.Langlands.Chapter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.Cosparse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.NeutralEmb
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.ActOver
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleCarries
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleTransition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization

/-!
# Chapters for phased interpolation

For the broader version of `fc:ht:realization`. Carrying cuts supplies
the hypothesis for LiftAcross and action compatibility. To preserve the
level data it's enough for the prime places and motions to match outside
a sparse set.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase

open FundamentalCurve

open Arith Filter

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {R : Arith} [R.Ambient] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {l : t.Label G} {m : PrimeMotion P G}
    [HaveTapeSource] [OptimizationAPI]

theorem chapter [ChapterAPI] (h : l.Phase m) : m.sample.D.Chapter :=
  let s := h.source_good.optimizerLaws
  ChapterAPI.chapter _ s.D_regular s.D_scales

variable {S : Arith} [S.Ambient] {Q : PrimePlaces S} {L' : ℝ} {t' : Tape Q L'}
    {l' : t'.Label G} {n : PrimeMotion Q G} {f : Map R S}

theorem carries_cosparse [TapeMap.CoreMapAPI]
    (h : l.Phase m) (h' : l'.Phase n) (hf : f.Strong)
    (he : ∀ᶠ p in cosparse, f.place (P.place p) = Q.place p ∧
      ∀ e, m.h p (f.eval _ _ e) = n.h p e) :
    hf.wireEmb.Carries m.sample.D n.sample.D := by
  apply h.source_good.optimizerLaws.toAction.carries
    h'.source_good.optimizerLaws.toAction hf
  intro A F hF
  have hm : m.retained ∈ cosparse := h.motion.sparse
  have hn : n.retained ∈ cosparse := h'.motion.sparse
  let r := { m with
    retained := {p | p ∈ m.retained ∧ p ∈ n.retained ∧
      f.place (P.place p) = Q.place p} }
  have hr : r.retained ∈ cosparse := by
    filter_upwards [he,hm,hn] with p hp a b using ⟨a,b,hp.1⟩
  let i := ContinuousMonoidHom.id G
  have t : m.Transition r (TimeGroup.map i) :=
    ⟨.map _, .of_forall fun _ _ => rfl⟩
  have u : (r.extend f Q).Transition n (TimeGroup.map i) :=
    ⟨.map _, he.mono (fun _ hp e => Prod.ext rfl (hp.2 e))⟩
  have fi : Function.Surjective i := fun g => ⟨g,rfl⟩
  have a : r.sample.IsCoreFamily A F :=
    ((t.projects fi hm hr).quotient.family _ _).mpr hF
  have hu : f.Matches P Q r.sample.uses := by
    rw [r.sample_uses]
    exact ⟨hf, h.motion.places.mono (fun _ hp => hp.1),
      h'.motion.places.mono (fun _ hp => hp.2.1), fun hp => hp.2.2⟩
  apply ((u.projects fi hr hn).quotient.family _ _).mpr
  rw [r.sample_extend]
  exact TapeMap.CoreMapAPI.family hu a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase
