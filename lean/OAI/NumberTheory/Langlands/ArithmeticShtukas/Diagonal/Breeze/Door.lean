module

public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.ScaleCloud
public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.ThroughTransverse
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Reversing a window and changing its units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open Filter
open scoped Ac Topology

variable [Wires.ExtensionKit.{0,0}]
variable (B : Cloud) {a d : ℝ} (ha : 0 < a)

section
open Wires.Running

variable {X : B.N}
local notation "R" => B.R.scale ha
local notation "W" => B.W.scale ha

theorem scale_cyl (Z : B.N) (p : Sb (B.W.eval (a*d) X)) :
    (R).cyl (d := d) (X := X) Z p = B.R.cyl Z p := by
  obtain ⟨f, rfl⟩ := B.W.column p
  rw [B.R.cyl_range, ← B.R.coeff_wr]
  change (R).cyl Z ((W).coeff (B.W.scaleMat ha f) d).range = _
  rw [cyl_range, ← coeff_wr, scale_wr]
  rfl

theorem scale_move (m : B.S.Move) (p : Sb (B.W.eval (a*d) X)) :
    (R).moveSb (d := d) (X := X) m p = B.R.moveSb m p := by
  obtain ⟨f, rfl⟩ := B.W.column p
  rw [B.R.moveSb_range, ← B.R.coeff_move]
  change (R).moveSb m ((W).coeff (B.W.scaleMat ha f) d).range = _
  rw [moveSb_range, ← coeff_move, B.R.scale_move]
  rfl

end

variable [B.Central] [Abel B.C.op]
local notation "C" => B.op.scale a ha

theorem door_move {X : B.N} (m : B.S.Move) (p : Sb (B.W.eval (a*d) X)) :
    (C).R.moveSb (d := d) (X := X.op) m p.op = (B.R.moveSb m p).op :=
  (scale_move B.op ha m p.op (X := X.op) (d := d)).trans (B.R.moveSb_op p m)


omit [Wires.ExtensionKit.{0,0}] in
theorem door_length {X : B.N} (p : Sb (B.W.eval (a*d) X)) :
    (len (C).C).sb (X := (C).W.eval d X.op) p.op =
      (len B.C (B.W.eval (a*d) X) - (len B.C).sb p) / a :=
  congrArg (· / a) ((len B.C).sb_op p)

theorem door_cyl {X Z : B.N} (p : Sb (B.W.eval (a*d) X)) :
    (C).R.cyl (d := d) (X := X.op) Z.op p.op = (B.R.cyl Z p).op :=
  (scale_cyl B.op ha Z.op p.op (X := X.op) (d := d)).trans (B.R.cyl_op p Z)

variable {K : Ac.{0}} [Tensor K] (F : TFun K B.N)

def door (hd : 0 < d) :
    ((B.R.port (mul_pos ha hd)).pull F).sys.op.Emb
      (((C).R.port hd).pull F.op).sys where
  app {X} p := Sb.op (X := B.W.eval _ (F X.unop)) p
  app_top {X} := Sb.op_bot _
  app_bot {X} := Sb.op_top _
  app_sup p q := Sb.op_inf p q
  app_inf p q := Sb.op_sup p q
  app_map f p := Sb.op_pull ((B.W.eval _).map (F.map f.unop)) p
  app_pre f p := Sb.op_push ((B.W.eval _).map (F.map f.unop)) p
  app_cyl Y X p := by
    let q : Sb (B.W.eval (a*d) (F X.unop)) := p
    let i := (B.W.eval (a*d)).iso (F.mul X.unop Y.unop)
    change (i.hom.push (B.R.cyl (F Y.unop) q)).op =
      i.inv.op.push ((C).R.cyl (X := (F X.unop).op) (d := d) (F Y.unop).op q.op)
    rw [door_cyl B ha, i.push_eq_pull, Sb.op_pull]
    rfl
  rk_app {X} p := by
    let q : Sb (B.W.eval (a*d) (F X.unop)) := p
    change (len (C).C).sb (X := (C).W.eval d (F X.unop).op) q.op / d =
      (len B.C).sb (⊤ : Sb (B.W.eval (a*d) (F X.unop))) / (a*d) - (len B.C).sb q / (a*d)
    rw [door_length B ha, Length.sb_top, div_div, sub_div]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
