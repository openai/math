module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.API
import OAI.NumberTheory.Langlands.UFrame.Retro.OpStep
import OAI.NumberTheory.Langlands.OpExternal
import OAI.NumberTheory.Langlands.ChangeCoeff

/-! Placement law via transpose, without changing the arithmetic base. -/

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

open WireSys ArithmeticIntersections FundamentalCurve

variable {I : Type} {U : UFrame I}

section
variable {N : Ac.{0}} [Tensor N] {S : WireSys N} {R : WireSys N.op}

private def turn (q : UL U (fun _ => S.op) R) :
    UL U (fun _ => S) R.op where
  cls {X} p := q.cls (X := X.op) p
  surj _ := q.surj _
  tendsto_len {X} p :=
    ((q.tendsto_mass X.op).sub (q.tendsto_rk (fun i => S.toOp X (p i)))).congr fun i =>
      (show S.op.mass X.op - rk (S.toOp X (p i)) = rk (p i) by
        rw [mass_op, rk_toOp, sub_sub_cancel])
  cls_top := q.cls_bot
  cls_bot := q.cls_top
  cls_sup p r := q.cls_inf p r
  cls_inf p r := q.cls_sup p r
  cls_map f p := q.cls_pre f.op p
  cls_pre f p := q.cls_map f.op p
  cls_cyl Y _ p := q.cls_cyl Y.op p

private def turnEmb (e : S.Emb R.op) : S.op.Emb R :=
  (R.opOp.inv R.surjective_opOp).comp e.op

set_option backward.isDefEq.respectTransparency.types false in
private theorem turnEmb_cut (e : S.Emb R.op) {X} (p : S.pred X) (r : R.pred X.op)
    (h : e p = R.toOp _ r) : turnEmb e (S.toOp _ p) = r :=
  (congrArg (fun a => (R.opOp.inv R.surjective_opOp) (R.op.toOp _ a)) h).trans
    (R.opOp.inv_app R.surjective_opOp r)

end

variable [Serre.Available.{0}] {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J]
    (k : (T.prod J).op.Model) (m : T.unary.op.Model)
    {z : I → J → T.Z}

public theorem exists_placesV [T.SecantLaws] [HasWireExtensions.{0}]
    (h : T.Escapes z U.f) :
    ∃ s : WireSquare k.wire (m.diagonal U), PlacesV k m z s := by
  obtain ⟨e, he⟩ := (h.secant (turn (m.diagonalUL U))).exists
  obtain ⟨s, hs⟩ := k.lift (turnEmb e)
  refine ⟨s, fun j X p => ?_⟩
  change (s.cut.comp k.cut) _ = _
  rw [hs]
  exact turnEmb_cut e _ _ (he j p)

variable {k m} {s : WireSquare k.wire (m.diagonal U)}

private theorem places (ps : PlacesV k m z s) :
    RC.Places k.retro m.retro z
      (s.retro.seq (UFrame.Retro.square U m.cat m.wire)) := by
  intro j X p
  let a : Sb (k.wire X.op) := k.cut ((T.prod J).toOp _ (T.axis j p))
  let f := fun i => T.unary.toOp _ (T.D.action.act (z i j) p)
  let b : I → Sb (m.wire X.op) := fun i => m.cut (f i)
  have hp := ps j p
  let t := UFrame.Retro.square U m.cat m.wire
  refine (congrArg (fun e : k.wire.op.wireSys.Emb _ => e (X := X.op.op) a.op)
    (s.retro.seq_cut t)).trans ?_
  exact (congrArg (t.cut.app (X := X.op.op)) (s.retro_cut a)).trans
    ((congrArg (fun q : Sb ((m.diagonal U) X.op) => t.cut (X := X.op.op) q.op) hp).trans
      (UFrame.Retro.square_cut U _ _ b))

public theorem external [RC.FiniteLawAPI] [B.Valid] [T.Valid]
    (h : T.Escapes z U.f) (p : PlacesV k m z s) :
    s.emb.External := by
  apply TFun.External.of_retro
  exact TFun.External.of_seq (k := (UFrame.Retro.square U m.cat m.wire).emb)
    (RC.FiniteLawAPI.external h (places p)) (UFrame.Retro.square U m.cat m.wire).scales

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw
