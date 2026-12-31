module

public import OAI.NumberTheory.Langlands.ScalarQuotient
public import OAI.NumberTheory.Langlands.ResolutionRegular
import OAI.NumberTheory.Langlands.RegularFix
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularQuotient

/-!
# Skew quotients of horizontal covers

Given a cover whose subsystem is also regular, any action quotient
by a time-preserving surjection is a cover.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections TimeGroup

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {f : TimeGroup G →ₜ* TimeGroup H}

namespace WireSys.SubRightAct

variable {R : Arith} [R.NeutralTensor]
    {D : R.wires.SubRightAct (TimeGroup G)}
    {E : R.wires.SubRightAct (TimeGroup H)}

theorem QuotientAction.scales (hq : D.QuotientAction E f.toMonoidHom)
    (hf : TimePreserving f) (h : D.ScalesDegree) : E.ScalesDegree := by
  intro z X p hp
  obtain ⟨z, rfl⟩ := hq.surjective z
  rw [← hq.eval z hp, h z (hq.sub_le hp)]
  have : scale (f z) = scale z := by rw [scale, hf.fst]; rfl
  rw [← this]; rfl

theorem QuotientAction.regular (hq : D.QuotientAction E f.toMonoidHom)
    (hf : TimePreserving f) (h : D.ScalesDegree) (hr : D.sub.Regular) :
    E.sub.Regular := by
  rw [← hq.fix_ker, ← D.fix_compactKer hf]
  exact h.regular_fix hr _

end WireSys.SubRightAct

namespace FundamentalCurve.IsCover

variable [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    [CompactSpace G] [T2Space H] [IsTopologicalGroup H]
    {B : Base} [B.R.NeutralTensor]
    {D : B.R.wires.SubRightAct (TimeGroup G)}
    {E : B.R.wires.SubRightAct (TimeGroup H)}

theorem quotient_regular (h : IsCover B D) (hr : D.sub.Regular)
    (hf : TimePreserving f) (hq : D.QuotientAction E f.toMonoidHom) :
    IsCover B E := by
  have hE := hq.regular hf h.scales hr
  have h₀ := (hq.scalar_iff hf _).mp h.quotient_scalar
  exact {
    complete := hE.complete
    continuous := by
      rw [hq.eq_desc]
      exact h.continuous.desc _ (hf.isQuotientMap hq.surjective)
    fix := h₀.fix_fiber
    extends_scalar := h₀.comp_le
    scales := hq.scales hf h.scales
    dense := hE.dense
    regular := by
      obtain ⟨X, m, hx, hm⟩ := h.regular
      exact ⟨X, _, hx, hm.onQuotient (hq.fiber hf) (map_continuous (compactPart f)).measurable⟩
  }

end FundamentalCurve.IsCover
end OAI.NumberTheory.Langlands
