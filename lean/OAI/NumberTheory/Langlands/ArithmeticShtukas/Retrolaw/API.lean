module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.FiniteLaw
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.Probability.Langlands.Amal.AmalgamationAPI.Amalgamation
public import OAI.NumberTheory.Langlands.ModelProperties
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.TransverseStable
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

/-! # Amalgamation law for opposite-model placements (StockSensor) -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

open ArithmeticIntersections FundamentalCurve Probability.Langlands.Amal

section

variable [Serre.Available.{0}] {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite J] {U : UFrame I}
    (k : (T.prod J).op.Model) (m : T.unary.op.Model)

/-- The opposite analogue of `RC.Places`. -/
def PlacesV (z : I → J → T.Z) (s : WireSquare k.wire (m.diagonal U)) : Prop :=
  ∀ (j : J) {X} (p : T.unary.pred X),
    s.cut (k.cut ((T.prod J).toOp _ (T.axis j p))) =
      (m.diagonalUL U).cls (fun i => T.unary.toOp _ (T.D.action.act (z i j) p))

end

structure Stocked {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [QLinear N]
    {S : WireSys N} (k : S.Model) : Prop where
  scales : k.wire.Scales 1
  complete : LengthComplete k.cat
  allLengths : AllLengths k.cat
  compresses : k.wire.Compresses (len N)
  cofinal : Filter.Tendsto k.wire (batteryFilter (len N)) (batteryFilter (len k.cat))
  batteryRich : BatteryRich k.cat
  hasSeed : HasSeed k.cat
  transverse : k.wire.wireSys.HasTransverse

class LawAPI : Prop where
  unary {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid]
      (m : T.unary.op.Model) :
    Stocked m
  prod {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid]
      {J : Type} [Finite J] (k : (T.prod J).op.Model) :
    Stocked k
  lockProd {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid]
      {L : T.Lock} {J : Type} [Finite J] (k : (L.prod J).op.Model) :
    Stocked k
  splitUnary {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid]
      (m : T.unary.op.Model) :
    (WireSys.ofCategory m.cat).AllSplit
  splitProd {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid]
      {J : Type} [Finite J] (k : (T.prod J).op.Model) :
    (WireSys.ofCategory k.cat).AllSplit
  exists_placesV [Serre.Available.{0}] {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid] {I J : Type} [Finite J] {U : UFrame I}
      (k : (T.prod J).op.Model) (m : T.unary.op.Model) {z : I → J → T.Z}
      (h : T.Escapes z U.f) :
    ∃ s : WireSquare k.wire (m.diagonal U), PlacesV k m z s
  external [Serre.Available.{0}] {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid] {I J : Type} [Finite J] {U : UFrame I}
      {k : (T.prod J).op.Model} {m : T.unary.op.Model} {z : I → J → T.Z}
      (h : T.Escapes z U.f)
      {s : WireSquare k.wire (m.diagonal U)} (p : PlacesV k m z s) :
    s.emb.External
  supply [Serre.Available.{0}] {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid]
      {I J : Type} [Finite J] {U : UFrame I} [U.CI]
      {k : (T.prod J).op.Model} {m : T.unary.op.Model} {z : I → J → T.Z}
      (h : T.Escapes z U.f)
      {s : WireSquare k.wire (m.diagonal U)} (p : PlacesV k m z s)
      {Λ : Type} [Countable Λ]
      (x : Tuple Λ (U.ranked (fun _ => m.cat)).cat)
      (hx : len _ x.obj = 1) :
    Supply s.emb x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw
