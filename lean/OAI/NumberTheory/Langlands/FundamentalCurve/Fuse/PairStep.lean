module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Product
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowOrthogonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Opposite cylinder flow
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} (v : R.Place) (a b : ℝ) (H : R.Bundle) (C D : R.Bundle)
variable {f : Mor C.obj D.obj}

local notation:max "W" => v.reduce a b

lemma rgt_epi (h : f.Epic) (U) :
    ((W).map (f ▷ₐ H.obj)).push (v.rgt a b C H U) =
      v.rgt a b D H U := by
  change ((W).map (f ▷ₐ H.obj)).push
    ((v.rgtComb a b C H).hom.push ((tLeft C.obj).sub U)) = _
  rw [← Mor.seq_push, ← v.rgtComb_natural, Mor.seq_push, ← Sb.top_tensor, Sb.push_tensor,
    Mor.push_top,h.range,Mor.aid_push,Sb.top_tensor]
  rfl

lemma lft_epi (h : f.Epic) (U) :
    ((W).map (H.obj ◁ₐ f)).push (v.lft a b H C U) =
      v.lft a b H D U := by
  change ((W).map (H.obj ◁ₐ f)).push
    ((v.lftComb a b H C).hom.push ((tRight C.obj).sub U)) = _
  rw [← Mor.seq_push, ← v.lftComb_natural, Mor.seq_push, ← Sb.tensor_top, Sb.push_tensor,
    Mor.push_top,h.range,Mor.aid_push,Sb.tensor_top]
  rfl


lemma rgt_move (h : ((W).map f).IsIso) (r : C.rank = D.rank) (U) :
    ((W).map (f ▷ₐ H.obj)).push (v.rgt a b C H U) =
      v.rgt a b D H U := by
  apply eq_of_le_of_rk_ge
  · simpa only [AF.map_aid,Mor.aid_push] using v.map_rgt_le a b C H D H f (aid _) U
  have g := (v.lftMap_iso C H D h).monic
  rw [v.lftMap_reduce] at g
  rw [rk_sb, rk_sb, R.deg_push_of_monic g, ← rk_sb, ← rk_sb, Place.rk_rgt, Place.rk_rgt,r]

lemma lft_move (h : ((W).map f).IsIso) (r : C.rank = D.rank) (U) :
    ((W).map (H.obj ◁ₐ f)).push (v.lft a b H C U) =
      v.lft a b H D U := by
  apply eq_of_le_of_rk_ge
  · simpa only [AF.map_aid,Mor.aid_push] using v.map_lft_le a b H C H D (aid _) f U
  have g := (v.rgtMap_iso H C D h).monic
  rw [v.rgtMap_reduce] at g
  rw [rk_sb, rk_sb, R.deg_push_of_monic g, ← rk_sb, ← rk_sb, Place.rk_lft, Place.rk_lft,r]

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
