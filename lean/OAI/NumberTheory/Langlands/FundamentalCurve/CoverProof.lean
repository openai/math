module

public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.BoxLabel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.FundamentalCurve.SameLevel
import OAI.NumberTheory.Langlands.ScalarQuotient
import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Cover of a Lie level

The scalar relation via straight transition. For the regular label, apply
profile laws at width `1 / mult`: thus the label has mass one. The whole
wire itself is a scalar interval, of course.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith TimeGroup

private theorem label
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {R : Arith} [R.Ambient] {P : PrimePlaces R} {s : Sample P G}
    {k : KernelSource R G} (ha : s.Action)
    (hr : k.RankLaws) (hs : k.SectionLaws s) :
    ∃ (X : R.N) (m : R.wires.Label X G),
      R.wires.mass X = 1 ∧ s.D.fiber.RegularLabel m := by
  let b := k.mult⁻¹
  have hb : 0 < b := inv_pos.mpr hr.source.mult_pos
  let X : R.N := ⟨k.T b, hr.source.neutral hb.le⟩
  have hx : R.wires.mass X = 1 :=
    (Sb.rk_top (k.T b).gen).trans ((hr.source.rank hb.le).trans
      (mul_inv_cancel₀ hr.source.mult_pos.ne'))
  obtain ⟨m, _, hm⟩ := s.D.fiber.regular_of_profiles hx (k.ker b) b hb
    (fun f => (hr.rk_ker hb.le f).trans (congrArg (· * _) (inv_inv _).symm))
    (hr.ker_sup hb.le)
    (fun f => (ha.D_mem (X := X) _).mpr (hs.core_ker hb.le f))
    (fun g f => (ha.D_eval (X := X) (1,g) _).trans (hs.act_ker hb.le f (1,g)))
  exact ⟨X, m, hx, hm⟩

public theorem levelCover_of_apis [SingleLevelActionAPI] [ScalarLevelAPI]
    [HaveTapeSource] [KernelAPI] [HaveTiltTrick] :
    LevelCoverAPI where
  cover := by
    intro B _ _ G _ _ _ _ _ m hm
    have hq : m.D.QuotientAction B.D scalar.toMonoidHom :=
      quotient_straight hm (ScalarLevelAPI.level B) 1
        (fun _ => ⟨1, Subsingleton.elim ..⟩)
        ⟨.map _, .of_forall (fun _ _ => Prod.ext rfl (Subsingleton.elim ..))⟩
    obtain ⟨_,_,_,hl⟩ := hm.exists_witness
    exact {
      complete := hm.sampleAction.D_complete
      continuous := hm.sampleAction.D_continuous
      fix := hq.fix_fiber
      extends_scalar := hq.comp_le
      scales := hm.optimizerLaws.D_scales
      dense := hm.optimizerLaws.D_dense
      regular := label hm.sampleAction hl.source_good.toRankLaws hl.source_good.sectionLaws
    }

end OAI.NumberTheory.Langlands.FundamentalCurve
