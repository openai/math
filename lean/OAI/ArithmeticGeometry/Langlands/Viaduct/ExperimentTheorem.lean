module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Authentic
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Pose
public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.Transverse.Tails

/-!
# Experiment theorem for Paper 5

`MixedKit`: existence of authentic exhibits, and
background properties for any exhibit.

-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open FundamentalCurve

structure BaseRich (B : Base) [B.R.NeutralTensor] : Prop where
  high_complete : B.R.wires.Complete
  high_independent : B.R.wires.Independent
  low_complete (c : Camera) (N : Negative B c.U) : N.L.Complete
  low_independent (c : Camera) (N : Negative B c.U) : N.L.Independent
  scalar_attained : B.D.sub.sys.Attained
  universal : UniversalTransverse B.R.wires.mass
  tails : Transverse.Tails B.R.wires.mass

structure TowerRich {B : Base} [B.R.NeutralTensor] (T : Tower B) : Prop where
  countableTopology : SecondCountableTopology T.K
  attained : T.D.sub.sys.Attained
  split : T.D.sub.sys.AllSplit
  continuous : T.D.fiber.action.IsContinuous
  pose {c : Camera} (E : Exhibit T c) :
    Pose E.J E.incl T.D.sub.incl E.low T.D.fiber.action E.g

class MixedKit : Prop extends BandKit where
  tensor (B : Base) [B.Valid] : B.R.NeutralTensor
  base (B : Base) [B.Valid] [B.R.NeutralTensor] : BaseRich B
  tower {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] : TowerRich T
  negative (B : Base) [B.R.NeutralTensor] (U : UFrame ℕ) :
    Nonempty (Negative B U)
  exhibit {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] (c : Camera)
      (N : Negative B c.U) (F : Film B c) :
    ∃ E : Exhibit T c, E.N = N ∧ Nonempty (E.Authentic F)

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {c : Camera} (E : Exhibit T c)

/-- Instance bundle, for destructuring with `cases E.ready`. -/
structure Exhibit.Ready : Prop where
  high : B.R.wires.Complete
  highInd : B.R.wires.Independent
  highTrans : B.R.wires.HasTransverse
  low : E.N.L.Complete
  lowInd : E.N.L.Independent
  lowTrans : E.N.L.HasTransverse
  scalar : B.D.sub.sys.Attained
  full : T.D.sub.sys.Attained
  countableTopology : SecondCountableTopology T.K

variable [MixedKit] [B.Valid] [T.Valid]

theorem Exhibit.ready : E.Ready := by
  have b := MixedKit.base B
  have t := MixedKit.tower T
  have := b.high_independent
  have := b.low_independent c E.N
  have mass : E.N.L.mass = B.R.wires.mass :=
    funext fun X => (E.clow.mass_eq X).symm.trans (B.D.sub.incl.mass_eq X)
  exact ⟨b.high_complete, b.high_independent, b.universal.hasTransverse _ rfl,
    b.low_complete c _, b.low_independent c _, b.universal.hasTransverse _ mass,
    b.scalar_attained, t.attained, t.countableTopology⟩

theorem Exhibit.agree : E.J.Agree B.D.sub.incl E.clow :=
  ((MixedKit.tower T).pose E).agree

end OAI.ArithmeticGeometry.Langlands.Viaduct
