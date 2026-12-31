module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.API
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Places
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Boost
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Seed
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ModelScale
import OAI.NumberTheory.Langlands.UFrame.BatteryStep
import OAI.NumberTheory.Langlands.SeedTransport
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.CategoryTheory.Langlands.ContraOp
import OAI.NumberTheory.Langlands.EquivExact

/-! Assembling the placement law and stock. -/

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

open ArithmeticIntersections FundamentalCurve Probability.Langlands.Amal Transverse

theorem tails_op [BaseTailsAPI] (B : Base) [B.Valid] [B.R.NeutralTensor] :
    BatterySequences B.R.N.op := by
  intro D mass
  obtain ⟨E,e,h⟩ := BaseTailsAPI.tails B (fun n => (D n).unop) mass
  exact ⟨fun n => (E n).op, e, fun n => (h n).map (fun i => i.symm.op)⟩

variable (seed : ∀ B : Base, ∀ [B.Valid] [B.R.NeutralTensor], HasSeed B.R.N)
include seed in
theorem stockedBase [Base.HaveDual] [BaseStrongOpAPI] [BaseTailsAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor]
    {S : WireSys B.R.N} [S.Complete] (k : S.op.Model)
    (s : k.retro.wire.Scales 1) :
    Stocked k := by
  refine stocked k ?_ (BaseStrongOpAPI.strong B) (tails_op B) (seed_op seed B)
  exact ⟨fun _ _ _ _ _ h =>
    ShortExactA.op_iff.mp (s.exact (ShortExactA.unop_iff.mpr h)),
    fun X => s.len_mul X.unop, zero_le_one⟩

local instance [TowerCompletionAPI] {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] : T.unary.Attained :=
  T.complete.attained

variable (splitOne : ∀ {B : Base} [B.Valid] [B.R.NeutralTensor]
    (T : Tower B) [T.Valid], T.unary.AllSplit)
  (splitMany : ∀ {B : Base} [B.Valid] [B.R.NeutralTensor]
    (T : Tower B) [T.Valid] (J : Type) [Finite J], (T.prod J).AllSplit)

include seed splitOne splitMany in
public theorem assemble [Base.HaveDual] [BaseStrongOpAPI] [BaseStrongAPI] [BaseTailsAPI]
    [TowerCompletionAPI] [ProductLawsAPI] [SecantAPI]
    [HasWireRealizations.{0}] [HasWireExtensions.{0}]
    [AmalgamationAPI] [SplitDescentAPI] [RC.FiniteLawAPI] :
    LawAPI where
  unary m :=
    stockedBase seed m (Tower.scales_unary m.retro)
  prod k :=
    stockedBase seed k (Tower.scales_prod k.retro)
  lockProd {B} _ _ {T} _ {L J} _ k := by
    obtain ⟨m⟩ : Nonempty (T.prod J).Model := inferInstance
    obtain ⟨w,_⟩ := k.retro.liftModel m (L.prodSub J).incl
    have : (L.prod J).Complete := by unfold Tower.Lock.prod Tower.Lock.prodSub; infer_instance
    exact stockedBase seed k ((w.scales_iff _).mpr (Tower.scales_prod m))
  splitUnary {B} _ _ {T} _ m :=
    split_retro m (Tower.scales_unary m.retro) (BaseStrongAPI.strong B) (splitOne T)
  splitProd {B} _ _ {T} _ {J} _ k :=
    split_retro k (Tower.scales_prod k.retro) (BaseStrongAPI.strong B) (splitMany T J)
  exists_placesV k m _ h := exists_placesV k m h
  external h _ p := external h p
  supply _ {B} _ _ {T} _ {I J} _ {U} _ {k _ _} h {s} p _ _ x hx := by
    have hs := stockedBase seed k (Tower.scales_prod k.retro)
    have sp := split_retro k (Tower.scales_prod k.retro) (BaseStrongAPI.strong B) (splitMany T J)
    have := hs.allLengths
    exact AmalgamationAPI.amalgamate hs.batteryRich (U.ranked_batterySequences _)
      hs.hasSeed s.emb s.scales (external h p) (SplitDescentAPI.of_split s.emb sp) x hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw
