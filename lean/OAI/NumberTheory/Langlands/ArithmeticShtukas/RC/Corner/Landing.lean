module
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.EquivExact

public import OAI.NumberTheory.Langlands.UFrame.RankedSquare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Advance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Live

/-! Terminate in ambient generic, along arithmetic move and then widening.
A second route to the same place should come from the stepped wire generic.
Cut compatibility then gives joint placement as required for a Room. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open ArithmeticIntersections Arith Law
open scoped Ac

variable {N M : Ac.{0}} [Tensor N]
    [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    {m : TFun N M} {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
    {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
    [Serre.Available.{0}] {I : Type}
    (c : Corner R m) {d : Map R S} (hd : d.Strong)
    (W : TFun S.G E)
    (U : UFrame I)

abbrev dest := (c.advance hd).wireGen.seq W

structure Landing where
  via : WireSquare (U.constant c.wireGen) (c.dest hd W)
  ambient : W.Scales 1
  neutral : (S.nGenT.seq W).External
  viaGood : via.emb.IsEquiv
  agrees {X} (p : Sb (c.wireGen X)) :
    via.cut ((U.rankedDiagWireUL c.wireGen).cls (fun _ => p)) =
      W.sub (d.g.sub p)

variable {U W hd c} (sc : c.emb.Scales 1) (l : Landing c hd W U)

namespace Landing

@[instance_reducible]
def u : WireSquare (U.constant m) (c.dest hd W) :=
  (U.rankedSquare (fun _ => (c.top sc).low)).seq l.via

@[instance_reducible]
def v : WireSquare (c.advance hd).wireGen (c.dest hd W) :=
  .post _ _ l.ambient

theorem u_cut {X} (p : I → Sb (m X)) :
    (l.u sc).cut ((U.rankedDiagWireUL m).cls p) =
      l.via.cut ((U.rankedDiagWireUL c.wireGen).cls (fun i => (c.top sc).low.cut (p i))) := by
  rw [u, WireSquare.seq_cut, WireSys.Emb.comp_app, U.rankedSquare_cut]

theorem joint {X} (p : Sb (m X)) :
    (((c.advance hd).top (c.advance_emb hd sc)).low.seq l.v).cut p =
      (l.u sc).cut ((U.rankedDiagWireUL m).cls (fun _ => p)) := by
  rw [l.u_cut, l.agrees, WireSquare.seq_cut, WireSys.Emb.comp_app, v,
    WireSquare.post_cut_apply]
  apply congrArg
  change ((c.advance hd).iso.app X).hom.push ((c.emb.seq d.gT).sub p) =
    d.g.sub ((c.iso.app X).hom.push (c.emb.sub p))
  erw [advance_iso, d.exactG.sub_push, sc.exact.seq_sub]
  rfl

def Caught {X} (p : Sb (c.dest hd W X)) : Prop :=
  ∃ q : Sb ((c.advance hd).wire X), W.sub (S.nGen.sub q) = p

omit [TensorMeasured M] in
theorem catches {X} {p : Sb (c.dest hd W X)} (h : Caught p) :
    ((((c.advance hd).top (c.advance_emb hd sc)).act.seq l.v).cut.range).mem p := by
  rw [WireSquare.seq_cut]
  obtain ⟨q,rfl⟩ := h
  refine ⟨q, ?_⟩
  rw [WireSys.Emb.comp_app, v, WireSquare.post_cut_apply]
  exact congrArg W.sub (WireSquare.post_cut_apply _ _ _)

open scoped Topology
open Filter in
def Mild : Prop :=
  ∀ {X} (p : I → Sb (c.wireGen X)),
    Tendsto (fun i => (R.ofN (c.wire X)).d (p i)) U.f (𝓝 0) →
      Caught (l.via.cut ((U.rankedDiagWireUL c.wireGen).cls p))

def ul : WireSys.UL U (fun _ => c.wireGen.wireSys) (c.dest hd W).wireSys where
  cls p := l.via.cut ((U.rankedDiagWireUL c.wireGen).cls p)
  surj {X} q := by
    obtain ⟨p,h⟩ := l.viaGood.sub_surjective ((l.via.iso.app X).hom.pull q)
    obtain ⟨r,hr⟩ := (U.rankedDiagWireUL c.wireGen).surj p
    refine ⟨r, ?_⟩
    dsimp only
    rw [hr, WireSquare.cut_apply, h, (l.via.iso.app X).hom_epic.push_pull]
  tendsto_len p := by
    change Filter.Tendsto _ _ (𝓝 (rk (l.via.cut ((U.rankedDiagWireUL c.wireGen).cls p))))
    rw [l.via.cut.rk_app]
    exact (U.rankedDiagWireUL c.wireGen).tendsto_rk _
  cls_top := by simp
  cls_bot := by simp
  cls_sup := by intros; simp
  cls_inf := by intros; simp
  cls_map := by intros; simp
  cls_pre := by intros; simp
  cls_cyl := by intros; simp

end Landing
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
