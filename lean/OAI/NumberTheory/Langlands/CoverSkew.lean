module

public import OAI.NumberTheory.Langlands.LevelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.IsCover.CoverOrbit
import OAI.NumberTheory.Langlands.WireSys.RegularOrbitExt
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Skew transitions from inclusions of cuts

A priori mere inclusion, without any compatibility of actions. The
orbit-extension theorem for the smaller cover yields such compatibility.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.IsCover

open ArithmeticIntersections TimeGroup WireSys

variable {B : Base} [B.R.NeutralTensor]
  {G H : Type} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [MeasurableSpace G] [MeasurableSpace H]
  [BorelSpace H] [IsCompactLie H]
  {a : B.R.wires.SubRightAct (TimeGroup G)}
  {b : B.R.wires.SubRightAct (TimeGroup H)}

theorem skew [B.Valid]
    (ha : IsCover B a) (hb : IsCover B b) (hle : b.sub ≤ a.sub) :
    ∃ f : TimeGroup G →ₜ* TimeGroup H, TimePreserving f ∧ b.comp f.toMonoidHom ≤ a := by
  apply ha.skew_of_orbit hb hle
  have : b.fiber.sub.sys.Complete := hb.complete
  obtain ⟨_, _, _, hm⟩ := hb.regular
  obtain ⟨m, rfl⟩ := hm.hasLabel.exists_lift
  have hc : b.fiber.IsContinuous := hb.continuous.comp _ (continuous_const.prodMk continuous_id)
  exact ((SubRightAct.regularLabel_iff m).mp hm).hasOrbitExt hc

end OAI.NumberTheory.Langlands.FundamentalCurve.IsCover

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel

open FundamentalCurve

variable [LevelCoverAPI] [TransitionAPI]
  {B : Base} [B.Valid] [B.R.NeutralTensor]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
  {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [IsCompactLie H]
  {m : PrimeMotion B.P G} {n : PrimeMotion B.P H}

theorem exists_transition_iff (hm : m.IsLevel) (hn : n.IsLevel) :
    (∃ f, m.Transition n f) ↔ n.D.sub ≤ m.D.sub := by
  constructor
  · exact fun ⟨_, h⟩ => (h.quotient hm hn).sub_le
  · intro h
    obtain ⟨f,hf⟩ := hm.cover.skew hn.cover h
    exact ⟨f, (hm.transition_iff hn).mpr hf⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
