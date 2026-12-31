module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Landing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.SkewUnder
import OAI.NumberTheory.Langlands.LawReverse

/-! Arithmetic return lands mildly in unrestricted generic. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open ArithmeticIntersections Arith Law
open scoped Ac

variable {N M : Ac.{0}} [Tensor N] [Tensor M]
    {m : TFun N M} {R S T L : Arith} [R.NeutralTensor] [S.NeutralTensor]
    [Serre.Available.{0}] {I : Type} {U : UFrame I}
    (c : Corner R m) {a : Map R S} (ha : a.Strong) {b : Map S T} {s : Map T L}
    {l : ALim U (fun _ => R) s}
    (d : Diagonal l.pass (a.seq b))

local notation "w" => b.gT.seq s.gT

def slideTI : TI (c.wire.seq ((R.nGenT.seq (a.seq b).gT).seq s.gT)) (c.dest ha (w)) :=
  (((ha.neutralGenTI.symm.pre c.wire).post (w))).copyEnds
    (by change _ = c.wire.seq ((R.nGenT.seq (a.gT.seq b.gT)).seq s.gT); simp only [TFun.seq_assoc])
    (by change _ = ((c.wire.seq ha.neutral).seq S.nGenT).seq _; simp only [TFun.seq_assoc])

@[instance_reducible]
def slide : WireSquare (U.constant c.wireGen) (c.dest ha (w)) where
  emb := l.under
  scales := l.under_scales
  iso := ((d.skewTI.pre c.wire).copyEnds (by simp only [UFrame.constant, wireGen,
    TFun.seq_assoc]) rfl).trans (c.slideTI ha)

theorem slide_cut {X} (p : I → Sb (c.wireGen X)) :
    (c.slide ha d).cut ((U.rankedDiagWireUL c.wireGen).cls p) =
      (d.sideTI.app (R.ofN (c.wire X))).hom.push (l.gCut (d.bridge _).ui.gen p) := by
  rw [WireSquare.cut_apply]
  change ((d.skewTI.app (c.wire X)).hom ≫ₐ (w).map (aid _)).push
    (l.under.sub ((ALim.plan U (fun _ => R)).sub _ p)) = _
  erw [d.skewTI_app, AF.map_aid, Mor.seq_aid, l.under_sub]
  rfl

variable [T.NeutralTensor] [HasWireExtensions.{0}] [PortCriterion]

include d
theorem exists_mild (hb : b.Strong) (he : hb.neutral.IsEquiv)
    (ext : (T.nGenT.seq s.gT).External) :
    ∃ p : Landing c ha (w) U, p.Mild := by
  let p : Landing c ha (w) U := {
    via := c.slide ha d
    ambient := (advance_generic b).seq_one (advance_generic s)
    neutral := by
      have g := (TFun.external_equiv he (advance_neutral hb)).seq ext
      rw [← TFun.seq_assoc] at g
      rw [← TFun.seq_assoc]
      exact g.iso (hb.neutralGenTI.post s.gT).toAI
    viaGood := l.under_isEquiv
    agrees := by
      intro X p
      rw [slide_cut, d.side_const]
      change _ = (b.g.seq s.g).sub _
      rw [b.exactG.seq_sub]
      exact congrArg s.g.sub (a.exactG.seq_sub ..) }
  refine ⟨p, ?_⟩
  intro X q hq
  obtain ⟨Y,hY,k⟩ := d.skew (R.ofN (c.wire X)) q hq
  obtain ⟨Z,hZ⟩ := Diagonal.slide hb he (ha.neutral (c.wire X)) Y hY
  refine ⟨Z, ?_⟩
  change (b.g.seq s.g).sub _ = (c.slide ha d).cut _
  rw [slide_cut, k, b.exactG.seq_sub, hZ]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
