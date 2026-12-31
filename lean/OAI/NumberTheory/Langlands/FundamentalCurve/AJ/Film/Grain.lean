module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Film.Exposure

import OAI.NumberTheory.Langlands.FundamentalCurve.SceneWire
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ArcCov
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps
import OAI.NumberTheory.Langlands.WireSys.Estimates

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-!
# Reading the shutter interval on tape

`H⁰` preserves lengths and lattice operations there since the entire
interval is nonspecial. Use shutter width recovery on columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ
open _root_.MeasureTheory Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

namespace Film
variable {P : T.Port y i} {A : T.Atlas} [A.Valid]
    {V : Profile.Cell T.K} {s : ℝ} {w : NNReal} (F : Film P A V s w)

variable [StageCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveVertical] [A.Unit]

omit [StageCore] in
private theorem complete (X) :
    F.S.R.capacity w (F.Z X).obj = F.S.R.chi w (F.Z X).obj :=
  Shutter.complete (L := (Level.full : T.Level)) (side P) (V.layer s) F.good F.recv
    (A.verticalLaws i).toJetArc F.hw.le F.pos _

theorem cost {d : Sb (F.S.bundle X).obj} (hd : F.Z X ≤ d) :
    gap ⊤ (F.q w d) = F.S.R.deg d.quot := by
  let := F.good.coherent
  have wire : (T.prod J).mass (A.tapeWire w) = w :=
    ((A.ledgerOK i).mass w).trans (by rw [show (A.ledger i).mult = 1 from A.mult, one_mul])
  have dz : F.S.R.deg (F.S.bundle X).obj = 0 := (F.good.wire_flat X).deg
  have full : (F.S.bundle X).fiber (F.Z X) = ⊤ :=
    Bundle.fiber_dark _ (Shutter.nonpos _ _ F.good)
  have rd : F.S.R.rk d.obj = F.S.R.rk (F.S.bundle X).obj :=
    (Bundle.fiber_top_iff_rk _ _).mp (by rw [← sup_eq_right.mpr hd,
      Bundle.fiber_sup,full,top_sup_eq])
  have rz := rd.trans ((Bundle.fiber_top_iff_rk _ _).mp full).symm
  rw [F.S.R.deg_quot,dz,gap,top_inf_eq,F.recv.rank F.pos,
      Shutter.complete_of_le hd rz (F.complete X),chi,rd,
      ← WireSys.mass,(T.prod J).mass_tensor,wire,Shutter.mass (S := F.S)]
  ring

theorem join {d e : Sb (F.S.bundle X).obj} (hd : F.Z X ≤ d) (he : F.Z X ≤ e) :
    F.q w (d ⊔ e) = F.q w d ⊔ F.q w e := by
  refine (eq_of_le_of_rk_ge (sup_le (F.recv.mono F.pos _ le_sup_left)
    (F.recv.mono F.pos _ le_sup_right)) ?_).symm
  have a := F.cost hd
  have b := F.cost he
  have c := F.cost (le_inf hd he)
  have g := F.cost (le_sup_of_le_left (b := e) hd)
  rw [F.recv.meet F.pos] at c
  rw [gap,top_inf_eq,F.S.R.deg_quot] at a b c g
  linarith only [a,b,c,g,rk_sup_add_rk_inf (F.q w d) (F.q w e),
    F.S.R.deg_sup_add_deg_inf d e]

omit [StageCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveVertical] [A.Unit] in
theorem widen {f : Profile T.K} (h : f ≤ V.layer s) :
    F.Z X ≤ shade F.S (side P) f X := by
  apply Bundle.dark_mono _ _ (Shutter.nonpos _ _ F.good)
  rw [F.good.lines.le_iff]
  intro j
  by_cases e : j = side P
  · rw [e,Shutter.val,Shutter.val]
    exact Eventually.of_forall fun z => neg_le_neg (h z)
  · rw [Shutter.zero_val _ _ e, Shutter.zero_val _ _ e]

omit [StageCore] [A.Unit] in
theorem dark (f : Profile T.K) :
    F.q w (shade F.S (side P) f X) =
      (T.prod J).ten.lcyl X (A.kernel i w.property f) := by
  rw [Shutter.denominator _ _ F.recv (A.verticalLaws i).toJetArc F.pos,
      Arc.den,(A.verticalLaws i).kernel]
  rfl

variable {x : (F.S.bundle X).Cut} (hx : (F.S.bundle X).Rational x)
include hx

theorem axis {z : T.unary.pred X} (e : F.S.see x = T.axis y z) :
    F.q w (F.Z X ⊔ (F.S.bundle X).sat x) =
      A.jet i w (V.layer s) (T.axis i z) :=
  Shutter.window (L := (Level.full : T.Level)) (z := T.axis i z)
    (side P) (V.layer s) F.good F.recv (A.verticalLaws i).toJetArc hx
    (by rw [T.d_axis, ← T.d_axis y, ← e]; exact (F.good.rat_seen _).mp hx)
    (by rw [e, WireSys.Emb.rk_app, WireSys.Emb.rk_app])
    (fun v => by rw [e, ← A.axis_pair_sections y i,A.axis_sections_tape]) F.hw.le F.pos

theorem row (h : (T.const y).mem (F.S.see x)) :
    F.q w (F.Z X ⊔ (F.S.bundle X).sat x) =
      (T.prod J).ten.cyl _ (F.S.see x) := by
  let := F.good.coherent
  have incl := F.recv.mono F.pos X (le_sup_right (a := F.Z X) (b := (F.S.bundle X).sat x))
  have horiz : A.sections y w.property (F.S.see x) = (T.prod J).ten.cyl _ (F.S.see x) :=
    (A.ledgerOK y).clear w h
  rw [F.recv.sections F.pos hx,horiz] at incl
  have a : F.S.R.capacity w (F.Z X).obj = 0 := by
    rw [← F.recv.rank F.pos,Z, Shutter.denominator _ _ F.recv (A.verticalLaws i).toJetArc F.pos]
    change rk ((A.vertical i).den w (V.layer s) X) = _
    rw [((A.verticalLaws i).ready F.hw.le).rk_den, ← Profile.mass,F.hw,sub_self,mul_zero,zero_mul]
  have ma : (T.prod J).mass (A.tapeWire w) = w :=
    ((A.ledgerOK i).mass w).trans (by rw [show (A.ledger i).mult = 1 from A.mult, one_mul])
  unfold Z shade at a
  refine (eq_of_le_of_rk_ge incl (le_of_eq ?_)).symm
  rw [F.recv.rank F.pos,Z,shade,
      Shutter.sup_capacity (Shutter.nonpos _ _ F.good) _ hx (F.complete X),
      Shutter.degree _ _ F.good,F.hw,a,(T.prod J).rk_cyl,ma,F.S.rk_seen]
  ring

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
