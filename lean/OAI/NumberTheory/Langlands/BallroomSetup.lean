module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Ballroom
public import OAI.NumberTheory.Langlands.Floor
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.TranslateLaw.TranslateSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationMap

/-! # Installing the ballroom kit -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve ED

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable [R.NeutralTensor]

namespace FundamentalCurve.DanceFloor

variable (k : DanceFloor m)
include k

omit [MeasurableSpace G] [BorelSpace G] in
private theorem heightSetup (form : R.FormComplete) (hs : s.Valid) (c) : m.D.HeightSetup s c := by
  let := k.ambient
  have opt := k.optimizer
  exact {
    group := inferInstance
    scalar := hs
    coherent := inferInstance
    scales := opt.D_scales
    continuous := opt.toAction.D_continuous
    form := fun _ => form }

variable (h : l.UnitPhase m)
include h

private theorem weightsKit (c) (a : ℝ) (ha : 0 < a) :
    ∃ X : (m.horiz c).R.Bundle, X.Neutral ∧ X.rank = a := by
  let := k.ambient
  let := (k.horiz c).coherent
  have hn := h.tape.neutral ha.le
  let X := (m.horiz c).F.bundle hn.inN
  let F := (m.horiz c).realize
  let e : IsoA (F.bundle X).obj (t.T a).obj := F.ciso hn.inN
  have n : (F.bundle X).Neutral := hn.of_iso e
  refine ⟨X, X.neutral_iff_dAbs.mpr ?_, ?_⟩
  · exact ((k.horiz c).strong.dAbs _ _).symm.trans
      ((F.bundle X).neutral_iff_dAbs.mp n)
  · exact (F.rank_eq _).symm.trans
      ((R.rank_iso ((F.bundle X).mapIso (t.T a) e)).trans
        ((h.tape.rank ha.le).trans (by rw [h.mult, one_mul])))

theorem ballroom [Division] [HeightAPI] (form : R.FormComplete) (hs : s.Valid) (c) :
    Renewal.Ballroom m s c where
  valid := hs
  coherent :=
    letI := k.ambient
    inferInstance
  compatible := k.compatible c
  law := HeightAPI.law (k.heightSetup form hs c)
  strong := (k.horiz c).strong
  dAbs :=
    letI := (k.horiz c).coherent
    (k.translate c).dAbs
  weights := k.weightsKit h c

end FundamentalCurve.DanceFloor

namespace ArithmeticIntersections.Tape.Label.RunSetup

variable [DanceFloorAPI]
variable (h : l.RunSetup m)
include h

theorem heightSetup (hs : s.Valid) (c) : m.D.HeightSetup s c :=
  h.floor.heightSetup h.form hs c

theorem weights (c) (a : ℝ) (ha : 0 < a) :
    ∃ X : (m.horiz c).R.Bundle, X.Neutral ∧ X.rank = a :=
  h.floor.weightsKit h.toUnitPhase c a ha

theorem ballroom [Division] [HeightAPI] (hs : s.Valid) (c) :
    Renewal.Ballroom m s c :=
  h.floor.ballroom h.toUnitPhase h.form hs c

end ArithmeticIntersections.Tape.Label.RunSetup
end OAI.NumberTheory.Langlands
