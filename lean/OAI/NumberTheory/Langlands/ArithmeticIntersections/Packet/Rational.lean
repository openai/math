module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.MatVec
public import Mathlib.Basic.Real.Basic
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.CutsModel

/-! # Ranked predicate systems on rational matrices really model rational identities -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Mat

/-- For any (strictly) ranked PP system on rational matrices, every model is in fact
rational, not just an additive subgroup model: cf. `ModelA.matVec_act` for the
identification in coordinates. -/
theorem model_rat_mem (S : RankPP Mat ℝ) (M : S.Model) {a : Mat} (p : S.pred a)
    (q : ℚ) (x : M.El a) (hx : M.mem p x) : M.mem p (q • x) := by
  have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have e : S.map (scalar a q.den) p = p := by
    refine S.strict.eq_of_le ?_ ?_
    · refine (M.le_iff ..).mpr fun z hz => ?_
      obtain ⟨y,hy,rfl⟩ := (M.mem_map ..).mp hz
      rw [ModelA.act_scalar, Nat.cast_smul_eq_nsmul]
      exact (M.subgroup p).nsmul_mem hy _
    · have := S.mono.map_le (scalar a (q.den : ℚ)⁻¹) (S.map (scalar a q.den) p)
      rwa [← S.map_seq, ← scalar_mul, inv_mul_cancel₀ hne, scalar_one, S.map_aid] at this
  rw [← e] at hx
  obtain ⟨y,hy,rfl⟩ := (M.mem_map ..).mp hx
  rw [ModelA.act_scalar, smul_smul, Rat.mul_den_eq_num, Int.cast_smul_eq_zsmul]
  exact (M.subgroup p).zsmul_mem hy _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
