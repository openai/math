module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing.FlatMix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Runner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.HilbRep.Attains

/-!
# Two-step return
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R T S : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {Q : PrimePlaces S} {t' : Tape Q L}

/-- Two-stage passage, with diagonal on the second stage and a compatible
flattening. The flattened passage has a runner, and the second stage
preserves scalar actions. We don't fix a prime motion on the middle term. -/
structure RunnerBoost (p : Passage U (fun _ => R) T)
    (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (sT : Scalar T)
    (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S) where
  q : Passage UFrame.omega (fun _ => T) S
  g : Map T S
  diag : Diagonal q g
  valid : sT.Valid
  scalar (a) : g.cT.mapUnit (sT a) = s' a
  scalar_mor (a) : q.unit.mor q.unit (fun _ => sT a) = s' a
  w : Passage (UFrame.omega.bind fun _ => U) (fun _ => R) S
  flat : FlatMixing (fun _ => p) q w
  k : Map R S
  runner : ScalarRunner w k l m s l' m' s'

/-- Existence of a two-stage run into a (possibly larger) EC target. -/
class BoostAPI : Prop where
  exists_boost
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I} [U.CI]
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.RunSetup m) (hs : s.Valid)
      {T W : Arith} [Full T] [Trimmed T]
      {j : Map T W} (a : ALim U (fun _ => R) j) {sT : Scalar T}
      (hT : ∀ b, a.pass.unit.mor a.pass.unit (fun _ => s b) = sT b) :
    ∃ (S : Arith) (Q : PrimePlaces S) (t' : Tape Q L) (l' : t'.Label G)
      (m' : PrimeMotion Q G) (s' : Scalar S),
      (∃ Λ, S.EC Λ) ∧ Nonempty (RunnerBoost a.pass l m s sT l' m' s')

/-- Attainment descends along scalar runners from an EC level. -/
class AttainDescentAPI [Division] : Prop where
  attains
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} [S.NeutralTensor] {Q : PrimePlaces S} {t' : Tape Q L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
      {p : Passage U (fun _ => R) S} {f : Map R S}
      (ec : ∃ Λ, R.EC Λ) (h : ScalarRunner p f l m s l' m' s')
      {b : TimeMode G} {d : ℝ} :
    (m'.heightRep s' false).Attains b d → (m.heightRep s false).Attains b d

end OAI.NumberTheory.Langlands.FundamentalCurve
