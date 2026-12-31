module

public import OAI.NumberTheory.Langlands.TFun.FunFlags
public import OAI.NumberTheory.Langlands.SbScalesScore

/-!
# Embedding of generic LMS along length-preserving functors
-/

@[expose] public section
noncomputable section

universe u
namespace OAI.NumberTheory.Langlands

namespace LMS

variable {C D : Ac.{u}}
  [Abel C] [Tensor C] [Rows C] [Measured C] [TensorMeasured C]
  [RowsLength C] [LengthComplete C]
  [Abel D] [Tensor D] [Rows D] [Measured D] [TensorMeasured D]
  [RowsLength D] [LengthComplete D]
  (F : RowFun C D) (s : F.toAF.Scales 1)

/-- Pushforward on flags is an embedding. -/
def flagsEmbedding : (flags C).Embedding ((flags D).pull F) where
  toFun {A} x := ⟨(s.rankHom A.obj).mapScore2 x.val⟩
  dist_map {A} x y := by
    let u (z : Flags.Pt A) : Flags.Pt (F.row A) :=
      ⟨(s.rankHom A.obj).mapScore2 z.val⟩
    change Flags.Pt A at x y
    change dist (u x) (u y) = dist x y
    rw [Weight.dist_eq, Weight.dist_eq x y]
    change √(F.row A).dim⁻¹ * dist ((s.rankHom _).mapScore2 x.val) _ =
      √A.dim⁻¹ * _
    rw [RankHom.dist_mapScore2, AF.Scales.scale_rankHom, Real.sqrt_one, one_mul, F.row_dim]
  map_zero A := Flags.ext (s.rankHom A.obj).mapScore_zero
  map_act e x := Flags.ext (s.score_iso x.val.toScore e.toIsoA)
  map_shift x t := Flags.ext ((s.rankHom _).mapScore_addConst x.val.toScore t)
  map_sum {A B} _ x y := Flags.ext (by
    let e := F.bipIso A.obj B.obj
    change s.score (x.val.toScore.prod y.val.toScore) =
      e.symm.score ((s.score x.val.toScore).prod (s.score y.val.toScore))
    rw [← s.score_prod]
    exact (e.symm_score_score _).symm)
  map_mul x y := Flags.ext (F.toTFun.score_tensor x.val.toScore y.val.toScore s)

theorem flagsEmbedding_toScore {A : Row C} (x : (flags C) A) :
    (flagsEmbedding F s x).val.toScore = s.score x.val.toScore := rfl

end LMS

namespace TFun

attribute [local instance] Measured.rows

variable {C D G H : Ac.{u}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  [Abel G] [Tensor G] [Measured G] [TensorMeasured G] [LengthComplete G]
  [Abel H] [Tensor H] [Measured H] [TensorMeasured H] [LengthComplete H]
  (F : TFun C G) (F' : TFun D H)
  (h : ∀ A : Row C, len G (F.obj A.obj) = A.dim)
  (h' : ∀ A : Row D, len H (F'.obj A.obj) = A.dim)
  (B : RowFun C D) (L : TFun G H) (s : L.toAF.Scales 1)
  (t : TI (F.seq L) (B.toTFun.seq F'))

/-- A commutative square up to tensor iso, with a length-preserving
exact functor on generic categories, induces an embedding. -/
def flagsEmbedding : (F.flags h).Embedding ((F'.flags h').pull B) :=
  let R := F.toMeasuredR h
  let R' := F'.toMeasuredR h'
  let J := L.toMeasuredR (fun A => s.len_eq A.obj)
  let S := LMS.flags H
  ((((LMS.flagsEmbedding J s).pull R).trans (S.pullSeq R J)).trans
    (S.pullBridge (R.seq J) (B.seq R') t rfl)).trans (S.seqPull B R')

theorem toFlag_flagsEmbedding {A : Row C} (x : F.flags h A) :
    (F'.toFlag h' (B.row A) (F.flagsEmbedding F' h h' B L s t x)).toScore =
      (t.app A.obj).score (s.score (F.toFlag h A x).toScore) := rfl

end TFun
end OAI.NumberTheory.Langlands
