module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat.Shed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Relative
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Light
public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.StepExternal
import OAI.NumberTheory.Langlands.LawReverse
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
import OAI.NumberTheory.Langlands.WireSys.Emb.EmbTopology

/-! From mild landing and power to relative room.
Negative-diverging translates land on the fee-zero subsystem. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat

open ArithmeticIntersections FundamentalCurve Arith Corner WireSys Law Filter
open scoped Topology

variable {B : Base} [B.R.NeutralTensor] [B.R.Coherent]
    {T : Tower B} {I : Type} {U : UFrame I}

private theorem shift
    (ds : T.D.ScalesDegree) (dense : T.D.sub.CodesDense)
    {S : WireSys B.R.N} (Q : UL U (fun _ => B.R.wires) S)
    {net : S.Sub} (cl : net.AttainClosed)
    (mild : ∀ {X} (y : I → B.R.wires.pred X),
      Tendsto (fun i => B.R.wireDeg (y i)) U.f (𝓝 0) → net.mem (Q.cls y))
    (z : I → T.Z) (hz : Tendsto (fun i => (z i).1.toAdd) U.f atBot)
    {X} (p : T.unary.pred X) :
    net.mem (Q.cls (fun i => T.D.sub.incl (T.D.action.act (z i) p))) := by
  let f : T.unary.Emb S := Q.lift (fun i => T.D.sub.incl.comp (T.D.action.act (z i)))
  have hc := (Sub.AttainClosed.metricClosed cl X).preimage f.continuous
  apply closure_minimal _ hc (dense X p)
  intro q hq
  change B.R.wireDeg (T.D.sub.incl q) ≠ ⊥ at hq
  apply mild
  let d := (B.R.wireDeg (T.D.sub.incl q)).toReal
  have hd : (d : EReal) = B.R.wireDeg (T.D.sub.incl q) :=
    EReal.coe_toReal (ne_top_of_le_ne_top (by simp) (B.R.wireDeg_nonpos' _ _)) hq
  have t : Tendsto (fun i => TimeGroup.scale (z i)) U.f (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hz
  have tl := EReal.tendsto_coe.mpr (t.mul_const d)
  rw [zero_mul, EReal.coe_zero] at tl
  refine tl.congr fun i => ?_
  change _ = B.R.wireDeg (T.D.sub.incl (T.D.action.act (z i) q))
  rw [← T.D.eval_incl, ds _ (T.D.sub.incl_mem q), EReal.coe_mul, hd]

variable [Serre.Available.{0}] {m : T.unary.Model} {g : OldSeat m}
    {S : Arith} [S.NeutralTensor] {E : Ac.{0}} [Tensor E] [Abel E]
    [Measured E] [TensorMeasured E]
    {a : Map B.R.based S} {ha : a.Strong} {w : TFun S.G E}

theorem room [PortCriterion] [HasWireExtensions.{0}]
    (ds : T.D.ScalesDegree) (dense : T.D.sub.CodesDense)
    (pr : B.R.Pricing)
    (ext : g.base.emb.External)
    {k : g.base.Landing ha w U} (mild : k.Mild)
    (live : (g.base.advance ha).Live)
    (co : S.nGenT.ArrowCofinal) :
    Nonempty (Room m U) := by
  obtain ⟨net, cl, hnet⟩ := pr.light (rotor k)
  have sc := g.base_scales
  let c := g.base.advance ha
  let st := c.top (g.base.advance_emb ha sc)
  refine ⟨{ A := S.N
            B := S.G
            E := E
            a := c.wire
            b := c.wireGen
            e := c.wireGen.seq w
            stage := st
            power := live.top _ co
            v := k.v
            u := k.u sc
            coherent := ?_
            externalA := k.neutral
            externalU := ?_
            net := net
            net_closed := cl
            net_le := ?_
            catches := ?_ }⟩
  · apply WireSys.Emb.ext; intro X p
    obtain ⟨p,rfl⟩ := m.surjective p
    exact (k.joint sc (m.cut p)).trans (by
      rw [WireSquare.seq_cut, Emb.comp_app, m.diagonalSquare_cut]; rfl)
  · exact (U.rankedFamily_external _ (fun _ => sc) (fun _ => ext)).seq
      (TFun.external_equiv k.viaGood k.via.scales)
  · intro X x hx
    obtain ⟨p,rfl,hp⟩ := (hnet _).mp hx
    exact k.catches sc (rotor_mild k mild p hp)
  · intro z hz X p
    rw [← rotor_cls k]
    exact shift ds dense _ cl (fun y h => (hnet _).mpr ⟨y,rfl,h⟩) z hz p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat
