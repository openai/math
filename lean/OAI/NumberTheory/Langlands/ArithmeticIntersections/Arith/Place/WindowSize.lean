module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.RankHom

/-! Length identities for window cylinders. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ)
variable (A B C : R.Bundle)

theorem rk_lft (X) : rk (v.lft a b A B X) = B.rank * rk X := by
  have hm : ((tRight B.obj).map X.incl).Monic :=
    (R.bundleAction_exact B.inB X.short).monic
  rw [rk_sb,rk_sb,lft,R.deg_push_of_monic (IsoA.hom_monic _),AF.sub,
    R.deg_range_of_monic hm]
  change R.deg (X.obj ⊗ₒ B.obj) = _
  rw [R.deg_tensor_right, IsTorsion.rk_eq X.obj,zero_mul,zero_add,
    show R.rk B.obj = B.rank from R.rank_iso B.iso,mul_comm]

theorem rk_rgt (Y) : rk (v.rgt a b A B Y) = A.rank * rk Y := by
  have mi := ((v.reduce a b).iso (tBraid B.obj A.obj)).hom_monic
  rw [←rk_lft, ← braid_lft]
  exact R.deg_push_of_monic mi _

theorem len_lft (X) : v.len (v.lft a b A B X).obj = B.rank * v.len X.obj := by
  rw [len,len,← rk_sb,← rk_sb,rk_lft,mul_div_assoc]

def lftHom : RankHom (Sb (v.reduce a b A.obj)) (Sb (v.reduce a b (A.tensor B).obj)) where
  toFun := v.lft a b A B
  map_sup' := v.lft_sup a b A B
  map_inf' := v.lft_inf a b A B
  map_top' := v.lft_top a b A B
  map_bot' := v.lft_bot a b A B
  scale := B.rank
  scale_nonneg := R.rank_nonneg _
  rk_apply' := v.rk_lft a b A B

theorem len_rgt (X) : v.len (v.rgt a b A B X).obj = A.rank * v.len X.obj := by
  rw [len,len,← rk_sb,← rk_sb,rk_rgt,mul_div_assoc]

def rgtHom : RankHom (Sb (v.reduce a b B.obj)) (Sb (v.reduce a b (A.tensor B).obj)) where
  toFun := v.rgt a b A B
  map_sup' := v.rgt_sup a b A B
  map_inf' := v.rgt_inf a b A B
  map_top' := v.rgt_top a b A B
  map_bot' := v.rgt_bot a b A B
  scale := A.rank
  scale_nonneg := R.rank_nonneg _
  rk_apply' := v.rk_rgt a b A B

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
