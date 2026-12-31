module

public import OAI.NumberTheory.Langlands.Fair
public import OAI.NumberTheory.Langlands.RunnerMorphOps

/-! # A broad runner: ambients suffice for target prices -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {I : Type} {U : UFrame I}

structure Ballot (p : Passage U (fun _ => R) S) (f : Map R S)
    (l : t.Label G) (m : PrimeMotion P G)
    (l' : t'.Label G) (m' : PrimeMotion Q G) : Prop
    extends PhaseMorph f l m l' m' where
  diag : Nonempty (Diagonal p f)
  source : R.Ambient
  ambient : S.Ambient

structure ScalarBallot (p : Passage U (fun _ => R) S) (f : Map R S)
    (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S) : Prop
    extends Ballot p f l m l' m', RunnerMorph f l m s l' m' s'

variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s : Scalar R} {s' : Scalar S}
variable {p : Passage U (fun _ => R) S} {f : Map R S}

theorem Ballot.fair (h : Ballot p f l m l' m') : Fair l' m' :=
  ⟨h.right,h.ambient⟩

variable [SetupPricesAPI]

theorem Ballot.fair_rates [RatesAPI] [EvalMPAPI] (h : Ballot p f l m l' m') :
    SameRates l l' :=
  RatesAPI.compare (Fair.prices ⟨h.left,h.source⟩) h.fair.prices h.retained h.toPhaseMorph.laws

theorem Runner.ballot (h : Runner p f l m l' m') : Ballot p f l m l' m' :=
  ⟨h.phaseMorph,h.diag,h.left.ambient,h.right.ambient⟩

theorem ScalarRunner.ballot (h : ScalarRunner p f l m s l' m' s') :
    ScalarBallot p f l m s l' m' s' :=
  ⟨h.toRunner.ballot,h.left_valid,h.right_valid,h.scalar⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
