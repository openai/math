module

public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.WireOp
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
import OAI.NumberTheory.Langlands.WireSys.OpBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]

/-- The passive wire ranks already test exactness on underlying objects. -/
@[expose] def Poise (S : WireSys K) : Prop :=
  ∀ {X Y : K} (f : Mor X Y), rk (S.map f ⊤) = (len K).rk f

namespace Poise

lemma along {S T : WireSys K} (e : S.Emb T) : Poise S ↔ Poise T := by
  unfold Poise
  refine forall_congr' fun X => forall_congr' fun Y => forall_congr' fun f => ?_
  rw [←e.rk_app, e.app_map,e.app_top]

lemma model {S : WireSys K} (p : Poise S) (m : S.Model) : m.wire.Scales 1 := by
  apply AF.scales_one_iff_rk.mpr
  intro X Y f
  have h := ((along m.cut).mp p) f
  change (len m.cat).sb ((m.wire.map f).push ⊤) = _ at h
  rw [Mor.push_top] at h
  exact h

lemma op [Abel K.op] {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    (F : TFun K A) (q : F.Scales 1) : Poise F.wireSys.op := by
  intro X Y f
  let g := f.unop
  change rk (F.wireSys.op.map g.op ⊤) = (len K.op).rk g.op
  rw [← F.wireSys.toOp_bot, ← F.wireSys.toOp_pre,
    F.wireSys.rk_toOp,len_rk_op,←q.rk_eq]
  change (len A).sb (⊤ : Sb (F Y.unop)) - (len A).sb ((F.map g).pull ⊥) = _
  rw [Length.sb_top,Mor.pull_bot,sub_eq_iff_eq_add',Length.ker_add_rk]

end Poise

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open ArithmeticIntersections FundamentalCurve

namespace Poise

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [Abel B.R.N.op]

lemma unary : Poise T.unary.op :=
  (along T.D.sub.incl.op).mpr
    (op B.R.nGenT (AF.scales_one_iff.mpr ⟨B.R.exact_nGen,fun _ => rfl⟩))

lemma product (J : Type) [Finite J] : Poise (T.prod J).op := by
  let f : J ↪ Option J := ⟨some,fun _ _ h => Option.some.inj h⟩
  intro X Y f'
  exact (along (T.reindex f).op).mpr ((along (T.axis none).op).mp (unary T)) f'

lemma level (J : Type) [Finite J] (L : T.Lock) : Poise (L.prod J).op :=
  (along (L.prodSub J).incl.op).mpr (product T J)

end Poise

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
