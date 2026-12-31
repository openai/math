module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Shuttle
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Opposite
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.PullGen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.OppositeUL
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.UL.ULPull
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.WireSys.PullAttained
import OAI.NumberTheory.Langlands.WireSys.RightAct.Blocks
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Shuttle — reversal correspondence on products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac

open ArithmeticIntersections Arith FundamentalCurve WireSys

namespace Shuttle

variable {B E : Base} [B.R.NeutralTensor] [E.R.NeutralTensor]
  {T : Tower B} {U : Tower E} {F : TFun B.R.N.op E.R.N}

section Constructors

variable [T.product.Valid] [U.product.Valid]
  {sync : T.Z → U.Z} {e : T.unary.op.Emb (U.unary.pull F)}
  {J : Type} [Finite J]

private lemma spawned :
    Spawns (fun j : J => T.axis j) :=
  spawns_of_attain (T.product.generated J)

private lemma op_act (z : J → T.Z) (j) {X} (p : T.unary.op.pred X) :
    (T.act z).op ((T.axis j).op p) = (T.axis j).op ((T.D.action.act (z j)).op p) :=
  T.product.act_axis z j p

private lemma pull_act (z : J → U.Z) (j) {X} (p : (U.unary.pull F).pred X) :
    (U.act z).pull F ((U.axis j).pull F p) =
      (U.axis j).pull F ((U.D.action.act (z j)).pull F p) :=
  U.product.act_axis z j p

private lemma finish (h : Shuttle sync e) (q : (T.prod J).op.Emb ((U.prod J).pull F))
    (surj : q.Surjective)
    (axis : ∀ j {X} (p : T.unary.op.pred X), q ((T.axis j).op p) = (U.axis j).pull F (e p)) :
    ∃! q : (T.prod J).op.Emb ((U.prod J).pull F), Match sync e q := by
  refine ⟨q, ⟨surj, axis, ?_⟩, ?_⟩
  · intro z
    have co : q.comp (T.act z).op = ((U.act (sync ∘ z)).pull F).comp q := by
      apply spawned.op.ext
      intro j X p
      rw [Emb.comp_app, Emb.comp_app, op_act, axis, axis, h.moves, pull_act]
      rfl
    intro X p
    exact congrArg (fun f => f p) co
  · exact fun q' hq => spawned.op.ext q' q (fun j _ p => (hq.axis j p).trans (axis j p).symm)

private lemma from_escape [T.SecantLaws] [U.SecantLaws] (h : Shuttle sync e)
    {I : Type} {u : UFrame I} {z : I → J → T.Z} (esc : T.Escapes z u.f) :
    ∃! q : (T.prod J).op.Emb ((U.prod J).pull F), Match sync e q := by
  obtain ⟨_, ⟨P⟩⟩ := (bdd_const u T.unary).exists_ul
  obtain ⟨_, ⟨Q⟩⟩ := (bdd_const u U.unary).exists_ul
  have esc' : U.Escapes (fun i => sync ∘ z i) u.f := by
    intro j k ne
    simpa only [Function.comp_apply, h.clock] using esc j k ne
  obtain ⟨f, hf⟩ := (esc.secant P).exists
  obtain ⟨g, hg⟩ := (esc'.secant Q).exists
  let R := (opUL P).mapEmb (Q.pull F) (fun _ => e)
  have := op_attained (T.prod J)
  obtain ⟨q, surj, axis⟩ := spawned.op.merge (spawned.pull ⟨h.full, h.ess⟩)
    (R.comp f.op) (g.pull F) e h.surj (by
      intro j X p
      have a : f.op ((T.axis j).op p) =
          (opUL P).cls fun i => (T.D.action.act (z i j)).op p :=
        hf j p
      rw [Emb.comp_app, a]
      unfold R
      rw [UL.mapEmb_cls]
      simp_rw [h.moves]
      exact (hg j (e p)).symm)
  exact finish h q surj axis

end Constructors

theorem extends_moves [B.Valid] [E.Valid] [T.Valid] [U.Valid]
    [ProductLawsAPI] [SecantAPI]
    {sync : T.Z → U.Z} {e : T.unary.op.Emb (U.unary.pull F)}
    (h : Shuttle sync e) : Extends sync e := by
  intro J _
  have c : RightAct.Clock (fun z : T.Z => z.1.toAdd) :=
    ⟨fun _ _ => rfl, fun r => ⟨(.ofAdd r, 1), rfl⟩⟩
  obtain ⟨z, _, escape⟩ := c.escapes J
  exact from_escape h (u := UFrame.omega) (z := z)
    (fun j k n => (escape j k n).mono_left UFrame.omega_le_atTop)

end Shuttle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
