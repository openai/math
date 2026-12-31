module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Conclusions
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.CarrierKit.Theorem
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Event
import OAI.ArithmeticGeometry.Langlands.Viaduct.Descent
import OAI.ArithmeticGeometry.Langlands.Viaduct.DirectedClosure.Directed
import OAI.ArithmeticGeometry.Langlands.Viaduct.Ports
import OAI.NumberTheory.Langlands.WireSys.ActAverage
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SubFixAttained

/-!
# Specialization to arithmetic exhibits
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Launch

open NumberTheory.Langlands

open _root_.MeasureTheory FundamentalCurve

variable {B : Base} [B.Valid] [B.R.NeutralTensor]

theorem stage [TowerAPI] (T : Tower B) [T.Valid] : StageConclusion T where
  level_eq Q := Q.fix_kernel.symm
  straight_eq h hf := ((hf.quotient h).fiber (.map _)).fix_ker.symm
  directed s hs hd hst := by
    have _ : T.D.fiber.sub.sys.Complete := T.complete.complete
    have hc : T.D.fiber.IsContinuous :=
      T.complete.continuous.comp _ (continuous_const.prodMk continuous_id')
    refine (DirectedClosure.stage hc ?_ s hs hd hst).elim fun N ⟨hn, hN, h⟩ =>
      ⟨_, ⟨N, hn, hN, rfl⟩, h⟩
    intro X x ε he
    refine ⟨ε / 2, half_pos he, ?_⟩
    intro N hn hN h
    have hac : T.D.fiber.action.IsContinuous := hc
    obtain ⟨y, hy, dy⟩ := hac.exists_fixed_subgroup N hN.isCompact
      (x := x) (d := ε / 2) (fun g hg => dist_comm x _ ▸ h g hg)
    exact ⟨y, dy.trans_lt (half_lt_self he), hy⟩

variable [MixedKit] [Carrier.CarrierKit] [TierKit] {T : Tower B} [T.Valid] {c : Camera}

theorem twice (E : Exhibit T c) : TwiceConclusion E := by
  cases E.ready
  obtain ⟨hi, hj, si, sj⟩ := Carrier.CarrierKit.prices E
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨si.twice, sj.twice⟩, ?_⟩
  rintro _ ⟨N, hn, hN, rfl⟩
  have _ : T.D.fiber.sub.sys.Attained := (MixedKit.tower T).attained
  have _ := T.D.fiber.attained_fix N
  exact ⟨inferInstance, T.D.fiber.fix_le _,
    Descent.twice (a := T.D.fiber) ((MixedKit.tower T).pose E) hi hj si sj N hN⟩

theorem bridge [FiberKit] (E : Exhibit T c) : BridgeConclusion E := by
  cases E.ready
  obtain ⟨hi, hj, si, sj⟩ := Carrier.CarrierKit.prices E
  have mass : T.D.sub.sys.mass = B.R.wires.mass := funext T.D.sub.incl.mass_eq
  have rich : Room T.D.sub.sys := {
    countable := by rw [mass]; exact pack (MixedKit.base B).tails
    split := (MixedKit.tower T).split
    transverse := by rw [mass]; exact (MixedKit.base B).universal
  }
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    ((MixedKit.tower T).pose E).bridge rich Measure.support_eq_univ hi si sj⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Launch
