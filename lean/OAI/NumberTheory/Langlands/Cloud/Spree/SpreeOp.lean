module

public import OAI.NumberTheory.Langlands.Cloud.Spree
public import OAI.NumberTheory.Langlands.ThroughOp
import OAI.NumberTheory.Langlands.ThroughTransverse
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows
import OAI.NumberTheory.Langlands.GraphSquare

/-!
Duality for specialization of through windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

open Wires
namespace Spree
variable {A B : Cloud} [A.Central] [B.Central] [Abel A.C.op] [Abel B.C.op]
variable {F : AF A.N B.N} {s : A.Spree B F}

/-- Opposite spree. Uses scalar compatibility for the up/down exchange. -/
def op (s : A.Spree B F) (hs : s.Scalar) : A.op.Spree B.op F.op where
  scale := s.scale
  pos := s.pos
  sp {d X} p := (s.sp (X := X.unop) (d := d) (Sb.unop p)).op
  sp_bot d X := by erw [Sb.unop_bot, s.sp_top, Sb.op_top]; rfl
  sp_top d X := by erw [Sb.unop_top, s.sp_bot, Sb.op_bot]; rfl
  inc {d X Y} u p q hp := by
    change A.N.op at X Y
    change Mor X Y at u
    change Sb (A.W.eval d X.unop).op at p
    change Sb (A.W.eval d Y.unop).op at q
    change ((B.W.eval d).map (F.map u.unop)).op.push (s.sp p.unop).op ≤ (s.sp q.unop).op
    erw [← Sb.op_pull, Sb.op_le_op, ← Mor.push_le_iff]
    apply s.inc
    erw [Mor.push_le_iff, ← Sb.unop_push (((A.op.W.eval d).map u)) p, Sb.unop_le_unop]
    exact hp
  len_sp {d X} p := by
    change A.N.op at X
    change Sb (A.W.eval d X.unop).op at p
    change (len B.C.op).sb (s.sp p.unop).op = _ * (len A.C.op).sb p
    erw [← p.op_unop, Sb.unop_op]
    erw [len_sb_op, len_sb_op, len_sp, s.len_eval_scaled, mul_sub]
    rfl
  sp_pull_down {c d X} h p := by
    change A.N.op at X
    erw [Sb.unop_pull, hs.sp_push_up h, Sb.op_push]
    rfl

variable (hs : s.Scalar)
variable {d : ℝ} {X Y : A.N}
variable {f : Mor (A.W.eval d X) (A.W.eval d Y)}
variable {g : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))}

@[simp] lemma op_scale : (s.op hs).scale = s.scale := rfl

lemma op_sp_op (p : Sb (A.W.eval d X)) :
    (s.op hs).sp (X := X.op) (d := d) p.op = (s.sp p).op := by
  change (s.sp p.op.unop).op = _
  erw [Sb.unop_op]

/-- Graph specialization is self-dual. -/
lemma Rel.op (h : s.Rel d f g) :
    (s.op hs).Rel (X := Y.op) (Y := X.op) d f.op g.op := by
  let u : Mor (bip Y.op X.op) Y.op := bip.fst
  let v : Mor (bip Y.op X.op) X.op := bip.snd
  have k := ((h.seq (s.rel_map d u.unop)).sub (s.rel_map d v.unop)).range_le
  apply rel_of_le
  erw [AF.graphSb_as_ker, AF.graphSb_as_ker]
  have l := Sb.op_le_op.mpr k
  erw [← op_sp_op hs, Sb.op_range, Sb.op_range] at l
  exact l

lemma op_rel_op_iff :
    (s.op hs).Rel (X := Y.op) (Y := X.op) d f.op g.op ↔ s.Rel d f g := by
  refine ⟨fun h => ?_, fun h => h.op hs⟩
  let u : Mor (bip X Y) X := bip.fst
  let v : Mor (bip X Y) Y := bip.snd
  have k := ((h.seq ((s.op hs).rel_map d u.op)).sub ((s.op hs).rel_map d v.op)).range_le
  apply rel_of_le
  rw [AF.graphSb_as_ker, AF.graphSb_as_ker, ← Sb.op_le_op]
  erw [← op_sp_op hs, Sb.op_ker, Sb.op_ker]
  exact k

lemma op_print_op_iff :
    (s.op hs).Print (X := Y.op) (Y := X.op) d f.op ↔ s.Print d f := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨Mor.unop g, (op_rel_op_iff hs).mp h⟩
  · rintro ⟨_,h⟩
    exact ⟨_,h.op hs⟩

lemma op_covers_op_iff :
    (s.op hs).Covers (X := Y.op) (Y := X.op) d f.op ↔ s.Covers d f := by
  by_cases h : s.Print d f
  · obtain ⟨g,h⟩ := h
    erw [(h.op hs).covers_iff_rk, h.covers_iff_rk, len_rk_op, len_rk_op, op_scale]
  · exact iff_of_false (fun k => h ((op_print_op_iff hs).mp k.print)) (fun k => h k.print)

lemma Scalar.op : (s.op hs).Scalar := by
  intro d r X
  change A.N.op at X
  exact (hs d r X.unop).op hs

variable [ExtensionKit.{0,0}]

lemma Move.op {a : A.S.Move} {b : B.S.Move} (h : s.Move a b) :
    (s.op hs).Move a b := by
  intro d X p
  change A.N.op at X
  change Sb (A.W.eval d X.unop).op at p
  erw [← p.op_unop, A.R.moveSb_op, op_sp_op, op_sp_op, B.R.moveSb_op, h]

lemma Whisk.op {Z : A.N} {T : B.N} {mul} (h : s.Whisk Z T mul) :
    (s.op hs).Whisk Z.op T.op (fun X => (mul (Ac.Obj.unop X)).symm.op) := by
  intro d X p
  change A.N.op at X
  change Sb (A.W.eval d X.unop).op at p
  erw [← p.op_unop, A.R.cyl_op, op_sp_op, op_sp_op, B.R.cyl_op, h,
    ((B.W.eval d).iso (mul X.unop)).push_eq_pull, Sb.op_pull]
  rfl

end Spree
end OAI.NumberTheory.Langlands.Cloud
