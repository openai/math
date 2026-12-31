module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Vertical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Unison
public import OAI.NumberTheory.Langlands.HeightActionAPI

/-! # Lift from a definite unary family -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

open ED Garden Filter Topology

variable [Division]

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {close : Bool}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable [S.NeutralTensor]
variable {T : Arith}
variable {u : Power U (m.horiz close).R T} {v : Power U R S}

variable (m s close u v)

/-- Input hypothesis of `fc:ht:lift-sequence`. The vectors need only
belong to ambient limit height (not necessarily from the original space).
The existence of horizontal-limit realizations and actions is part
of `LimitMotions`. -/
structure Chord (A : Diagram Unit T.B)
    (a : TimeGroup G → (chime v s).H) : Prop where
  family : (tone m close s u).Horizontal A
  rank : brank (A 0) = 1
  neutral : (A 0 : T.Bundle).Neutral
  definite : Definite (tone m close s u) A
  continuous : Continuous a
  vectors {z : I → TimeGroup G} {y} (hz : Tendsto z U.f (𝓝 y))
      (hc : IsCompact (closure (Set.range z))) :
    ∃ g f, Swings m close u z y g ∧ Sends m close u v f ∧
      (chime v s).vec ((A.post g.bundleAF).post f.bundleAF) 1 = a y

/-- Lift conclusion in the ambient limit with the renewed phase. -/
structure ChordLift (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S)
    (a : TimeGroup G → s'.H) : Prop where
  terrain : Terrain l' m' s'
  genuine : (m'.scalar s' false).IsHeight
    { H := m'.height s' false, vec := m'.D.sub.hvec s' false }
  law : m'.D.HeightLaw s' false
  orbit : ∃ b : m'.height s' false, (b : s'.H) = a 1 ∧
    ∀ y, a y = (Real.sqrt y.scale : ℂ) •
      (show m'.height s' false from (m'.heightRep s' false).ρ y⁻¹ b).val

/-- At each renewed phase: the scalar for the ambient limit
is given by the termwise one; and every chord lifts. -/
structure Resolution (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S) : Prop where
  scalar : s' = chime v s
  lifts {A a} : Chord m s close u v A a → ChordLift l' m' (chime v s) a

end

/-- Paper 2, `fc:ht:lift-sequence`.
Renewal including existence of ballots: `Garden.VerticalRenewal`.
Horizontal-limit data: `LimitMotions`. -/
def LiftSequence : Prop :=
  ∀
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ} {I : Type} {U : UFrame I}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    [R.NeutralTensor]
    {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
    {close : Bool}
    {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
    [S.NeutralTensor]
    {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
    {T : Arith}
    {u : Power U (m.horiz close).R T} {v : Power U R S}
    {φ : Map R S} [U.CI],
    Fair l m →
    (close = true → R.FormComplete) →
    ScalarBallot v.pass φ l m s l' m' s' →
    Resolution m s close u v l' m' s'

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
