module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.IntegralBasis
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Group

/-!
# Small level

If the matrix in the big group is at the quarter level so
is the induced action on the coin. Cf. Period.TransitionBound for similar
results via reduction for operations on rods.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Elementwise MatrixUltra

variable {n : Type} [Fintype n] [DecidableEq n]

lemma boat_quarter (a b : GL n ℚ_[2]) (ha : a ∈ quarter _) (hb : b ∈ quarter _) :
    boat (a,b) ∈ quarter _ := by
  rw [show (a,b) = (a,1) * (1,b) by simp,map_mul]
  have hinv := (quarter _).inv_mem hb
  apply (quarter _).mul_mem
  · rw [mem_quarter,Matrix.norm_le_iff (by norm_num)] at ha ⊢
    intro ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i = k
    · simpa [boat_val,kroneckerMap_apply,one_apply,h] using ha j l
    · simp [boat_val,kroneckerMap_apply,one_apply,h]
  · rw [mem_quarter,Matrix.norm_le_iff (by norm_num)] at hinv ⊢
    intro ⟨i,j⟩ ⟨k,l⟩
    by_cases h : j = l
    · simpa [boat_val,kroneckerMap_apply,one_apply,h,eq_comm] using hinv k i
    · simp [boat_val,kroneckerMap_apply,one_apply,h]

open Arith.Local Pink

local notation "iq" => Int.castRingHom ℚ_[2]

omit [DecidableEq n] in
lemma iq_norm {m : Type} [Fintype m] (A : Matrix m n ℤ) :
    ‖A.map iq‖ ≤ 1 :=
  (Matrix.norm_le_iff (by norm_num)).mpr fun _ _ => IsUltrametricDist.norm_intCast_le_one ..

omit [Fintype n] [DecidableEq n] in
lemma iq_cast {m : Type} (A : Matrix m n ℤ) :
    (A.map iq).map (stdEmb 2) = A.map (Int.castRingHom ℂ) := by
  ext; exact map_intCast (stdEmb 2) _

lemma IntegralCoordinates.small [HodgeRealization] {J S B : PointedDomain} {d : Score J S B}
    (c : IntegralCoordinates d)
    (x : J.P) (a : GL B.P.n ℚ_[2]) (ha : a ∈ quarter _) (ea : dmap a = d.I.rep x)
    (b : GL c.t ℚ_[2]) (eb : dmap b = c.T.rep x) :
    ‖b.val - 1‖ ≤ 1/4 := by
  have e : b.val = c.row.map iq * (boat (a,a)).val * c.column.map iq := by
    apply Matrix.map_injective (stdEmb 2).injective
    beta_reduce
    rw [Matrix.map_mul,Matrix.map_mul,iq_cast,iq_cast,c.price,c.cost]
    change (dmap b).val = c.β * (dmap (boat (a,a))).val * c.α
    rw [boat_map,ea,eb,c.formula,d.diag_eq]

  have f : c.row.map iq * (1 : Matrix (space B) (space B) ℚ_[2]) * c.column.map iq = 1 := by
    rw [Matrix.mul_one,← Matrix.map_mul,c.one,Matrix.map_one iq (map_zero iq) (map_one iq)]

  rw [e,← f, ← Matrix.sub_mul, ← Matrix.mul_sub]
  apply (MatrixUltra.mul_norm ..).trans
  apply le_trans (mul_le_mul_of_nonneg_left (iq_norm _) (norm_nonneg _))
  rw [mul_one]
  apply (MatrixUltra.mul_norm ..).trans
  apply le_trans (mul_le_mul_of_nonneg_right (iq_norm _) (norm_nonneg _))
  rw [one_mul]
  exact (mem_quarter _).mp (boat_quarter a a ha ha)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
