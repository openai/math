module

public import OAI.NumberTheory.BSD.C07.Spin.Visitor
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.C12.Test.Gen
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage MeasureTheory
open scoped Quaternion
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {E : Geo} {S T U : ArithSys}

/-- Mixed measurement on one branch. -/
def Mosaic.Value (X : Mosaic S.A.G) (P : Probes E S.A.G) (A : Gate) (L : ℍ) : Prop :=
  ∃ (M : LexMod (widthChart E {x,z}) S.A.G), ∃ f,
    (X.act A).toDuet.Score E S.k.G.toScalars x z X.p X.r M f ∧
    L = (P.H M 0).entry x z

namespace Visit

variable (V : Visit S T U)

/-- Mixed measurement on the full branch after applying a motion, using
a module over the intermediate (typically trimmed) system. -/
def OutValue (m : Motion V.g) (X : Mosaic S.A.G) (Q : Probes E T.A.G) (L : ℍ) : Prop :=
  ∃ (M : LexMod (widthChart E {x,z}) T.A.G), ∃ f,
    M.IsLinear T.k.G.toScalars ∧ M.HasGood ∧
    (m.first X.p (X.act .full)).toDuet.Score E U.k.G.toScalars x z X.p X.r
      (M.push V.inc.F.G) f ∧
    L = (Q.H M 0).entry x z

/-- Twirling an integral formula for a mixed coefficient difference. -/
def Calibrated (m : Motion V.g) (P : Probes E S.A.G) : Prop :=
  ∀ {Q : Probes E T.A.G}, P.Link V.ext.F.G Q →
  ∀ {X Y : Mosaic S.A.G}, X.Valid E S.k.G.toScalars → Y.Valid E S.k.G.toScalars →
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → UQuat} {g : Ω → ℍ},
    Measurable θ → Integrable g μ →
    (∀ A, ∃ L R, X.Value P A L ∧ Y.Value P A R ∧
      L - R = ∫ t in θ ⁻¹' A.val, g t ∂μ) →
    ∀ {L R}, V.OutValue m X Q L → V.OutValue m Y Q R →
      L - R = ∫ t, (θ t : ℍ) * g t ∂μ

structure Twirl (m : ℕ → Motion V.g) (P : Probes E S.A.G) : Prop where
  good (i) : V.Good E (m i)
  concurrent {i j} (h : i ≠ j) :
    (m i).Concurrent (m j) E S.k.G.toScalars U.k.G.toScalars
  calibrated (i) : V.Calibrated (m i) P

end Visit

class TwirlAPI : Prop where
  exists_twirl {E : Geo} {S : ArithSys} [S.A.Dense] [S.A.Trimmed]
    {P : Probes E S.A.N} (h : P.Good S.k.N) :
    ∃ (T U : ArithSys) (V : Visit S T U) (m : ℕ → Motion V.g),
      T.A.Dense ∧ T.A.Trimmed ∧ V.Twirl m P.gen

end OAI.NumberTheory.BSD.Spin
