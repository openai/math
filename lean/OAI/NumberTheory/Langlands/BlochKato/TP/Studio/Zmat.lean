module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpPow
import Mathlib.Algebra.Module.BigOperators

/-!
# Integer operators on replicated coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {I J : Type} [Fintype I] [Fintype J]

namespace Fabric.Spokes

variable {F G H : Fabric R D}
    (s : F.Spokes G I) (t : F.Spokes H J)

/-- Act by an integer matrix. -/
def zmat (K) (Z : Matrix I J ℤ) : H.Op G K 0 :=
  s.block t (Z.map fun n ↦ n • Op.id F K)

theorem entry_zmat (K) (Z : Matrix I J ℤ) (i j) :
    s.entry t (s.zmat t K Z) i j = (Z i j) • Op.id F K := by
  rw [zmat, entry_block]
  rfl

theorem zmat_one [DecidableEq I] (K) : s.zmat s K 1 = Op.id G K := by
  apply s.ext_entry s
  intro i j
  rw [entry_zmat, entry_id, Matrix.one_apply]
  split <;> simp

theorem cut_zmat {K L} (Z : Matrix I J ℤ) (h : K ⊆ L) :
    (s.zmat t K Z).cut h = s.zmat t L Z := by
  apply s.ext_entry t
  intro i j
  rw [entry_cut, entry_zmat, entry_zmat]
  rw [← Op.restrict_id (F.covers_subset h)]
  exact map_zsmul (Op.restrictAdd (F.covers_subset h)) _ _

theorem restrict_zmat {K L} (Z : Matrix I J ℤ) (h : G.Covers K L) :
    (s.zmat t K Z).restrict h = s.zmat t L Z := by
  rw [← s.cut_zmat t Z (Set.empty_subset K), ← s.cut_zmat t Z (Set.empty_subset L)]
  exact Op.restrict_restrict _ _ _

theorem slot_zmat (K d) (Z : Matrix I J ℤ) (x i) :
    (s.slot K d).f (((s.zmat t K Z).diag d).f x) i =
      ∑ j, Z i j • (t.slot K d).f x j := by
  rw [Op.diag, s.slot_map t]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [entry_zmat, Op.zsmul_map, ← Op.diag, Op.id_diag]
  rfl

theorem zmat_mul {U : Type} [Fintype U] {M : Fabric R D} (u : F.Spokes M U) (K)
    (A : Matrix I J ℤ) (B : Matrix J U ℤ) :
    s.zmat u K (A * B) = (s.zmat t K A).putL (t.zmat u K B) := by
  apply Op.ext_diag
  intro d
  rw [Op.putL_diag]
  ext x
  apply (s.slot_bij K d).injective
  funext i
  simp only [DC.Hom.comp_f, LinearMap.comp_apply, slot_zmat, Matrix.mul_apply,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

end Fabric.Spokes

namespace Warp.Spokes

open Fabric

private theorem scale_square {F G : Fabric R D} {K} (f : F.Op G K 0) (z : ℤ) :
    f.putL (z • Op.id F K) = (z • Op.id G K).putR f := by
  have hdiag (F : Fabric R D) d :
      (z • Op.id F K).diag d = z • DC.id _ := by
    rw [Op.diag, Op.zsmul_map, ← Op.diag, Op.id_diag]
  apply Op.ext_diag
  intro d
  rw [Op.putR_zeroFee, Op.putL_diag, Op.putL_diag, hdiag, hdiag]
  ext x
  exact map_zsmul (f.diag d).f z x

variable {X Y Z : Warp R D} (s : X.Spokes Y I) (t : X.Spokes Z J)

def zmat (K) (A : Matrix I J ℤ) : Z.CoOp Y K 0 where
  op m := (s.sp m).zmat (t.sp m) K A
  down h := s.down_of_entry t h fun i j ↦ by
    rw [Fabric.Spokes.entry_zmat, Fabric.Spokes.entry_zmat]
    exact scale_square _ _

theorem zmat_op (K) (A : Matrix I J ℤ) (m) :
    (s.zmat t K A).op m = (s.sp m).zmat (t.sp m) K A := rfl

end Warp.Spokes
end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP
