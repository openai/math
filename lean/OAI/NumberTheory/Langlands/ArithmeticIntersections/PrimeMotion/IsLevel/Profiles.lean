module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic

/-! Profile formula as in fc:lev:profiles; existence of return germs. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel

open Filter Arith

variable {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}

omit [B.Valid] in
theorem exists_return (h : m.IsLevel) (u : Ultrafilter ℝ) (hu : u.toFilter ≤ atTop)
    (z : TimeGroup G) :
    ∃ γ : ReturnGerm B.P, γ.base = u ∧ γ.Selected m.sample ∧ γ.theta m.sample = z :=
  (h.horizon.isHorizon h.measurable_h).exists_return u hu z

theorem profiles [HaveTiltTrick] [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI] [HaveTapeSource] [KernelAPI]
    {b} {t : Tape B.P b} {l : t.Label G}
    (h : m.IsLevel) (hl : l.Phase m) {w : ℝ} (hw : 0 ≤ w) (f : Profile G) :
    0 < t.mult ∧
    rk (l.kernel w f) = t.mult * max (w - f.mass) 0 ∧
    ∃ hn : (t.T w).Neutral,
      let X : B.R.N := ⟨_, hn⟩
      m.D.sub.mem (X := X) (l.kernel w f) ∧
      ∀ z, m.D.eval z (X := X) (l.kernel w f) = l.kernel w (f.right z) := by
  have hr := hl.source_good.toRankLaws
  have hs := hl.source_good.sectionLaws
  refine ⟨hr.source.mult_pos, hr.rk_ker hw f, hr.source.neutral hw, ?_, ?_⟩
  · exact (h.sampleAction.D_mem _).mpr (hs.core_ker hw f)
  · intro z
    exact (h.sampleAction.D_eval _ _).trans (hs.act_ker hw f z)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
