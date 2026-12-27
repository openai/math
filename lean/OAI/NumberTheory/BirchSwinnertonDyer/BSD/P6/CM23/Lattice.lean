module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Hypotenuse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pairing

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Common Matrix Module

abbrev GroupE := (E 34).pts ℚ
local notation "T" => Submodule.torsion ℤ GroupE
local notation "proj" => Submodule.mkQ T
local notation "φ" => EC.pairing (E 34)
abbrev PairE := Fin 2 → GroupE

def gram (v : PairE) : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => φ (v i) (v j)
def pq : PairE := ![P,Q]

def Generate : Prop :=
  ∀ x : GroupE, ∃ m n : ℤ, ∃ y, x - (m • P + n • Q + (y+y)) ∈ T

attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

private def mat {v : PairE} (h : IsMWBasis v) (u : PairE) :=
  h.basis.toMatrix (fun i => proj (u i))

variable {v : PairE} (h : IsMWBasis v)
include h

private theorem unit (u : PairE) (hu : IsUnit (mat h u).det) : IsMWBasis u := by
  obtain ⟨lin,span⟩ := h.basis.is_basis_iff_det (v := fun i => proj (u i)) |>.mpr hu
  exact ⟨Basis.mk lin span.ge, fun i => by simp⟩

private theorem reduce (n : ℤ) : IsMWBasis (![v 1 - n • v 0, v 0] : PairE) := by
  apply unit h
  simp [-Submodule.mkQ_apply, det_fin_two, mat, Basis.toMatrix_apply, ← h.basis_apply]

private theorem first : 7/3 < H (v 0) := by
  apply lower
  rw [← (T).ker_mkQ, LinearMap.mem_ker, ← h.basis_apply]
  exact h.basis.ne_zero _

private theorem odd_mat (gen : Generate) : (mat h pq).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  choose m n y eq using fun i => gen (v i)
  let c : Matrix (Fin 2) (Fin 2) (ZMod 2) := of fun i j => ![f (m j), f (n j)] i
  have id : f.mapMatrix (mat h pq) * c = 1 := by
    ext i j
    specialize eq j
    rw [← (T).ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero, ← h.basis_apply,
      map_add, map_add, map_add, map_zsmul, map_zsmul] at eq
    have e := congrArg (fun x => f (h.basis.repr x i)) eq
    simp only [Basis.repr_self, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul, map_mul] at e
    rw [show ∀ x : ZMod 2, x+x=0 from fun x => by rw [← two_mul, show (2:ZMod 2)=0 by decide, zero_mul],
        add_zero] at e
    simpa [Finsupp.single_apply, one_apply, mul_apply, Fin.sum_univ_two, c, mat, pq, Basis.toMatrix_apply,
      mul_comm,eq_comm] using e.symm
  intro hz
  apply zero_ne_one (α := ZMod 2)
  simpa only [det_mul, ← f.map_det,hz,map_zero,zero_mul,det_one] using congrArg Matrix.det id

private theorem coord (u : PairE) (x : GroupE) (j : Fin 2) :
    φ x (u j) = ∑ i, φ x (v i) * mat h u i j := by
  let w := ∑ i, mat h u i j • v i
  have e : u j - w ∈ T := by
    rw [← (T).ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [w, map_sum, map_zsmul, ← h.basis_apply, mat, Basis.toMatrix_apply]
    exact (h.basis.sum_repr _).symm
  have hz := congrArg (φ x) ((tors_iff sf34 _).mp e)
  rw [map_add,map_sub,map_zero] at hz
  rw [show φ x (u j) = φ x w by linarith]
  simp [w,zsmul_eq_mul,mul_comm]

private theorem gram_change (u : PairE) :
    (gram u).det = ((mat h u).det : ℝ)^2 * (gram v).det := by
  let f := Int.castRingHom ℝ
  let a := f.mapMatrix (mat h u)
  have id : gram u = aᵀ * gram v * a := by
    ext i j
    change φ (u i) (u j) = _
    rw [mul_apply, coord h u (u i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have s := (E 34).pairing_canonical.symm
    congr 1
    rw [s, coord h u, mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, s]
    rfl
  unfold a at id
  rw [id, det_mul, det_mul, det_transpose, ← f.map_det]
  simp [f]
  ring

omit h

private theorem area (v : PairE) :
    (gram v).det = H (v 0) * H (v 1) - φ (v 0) (v 1)^2 := by
  simp only [gram,det_fin_two,of_apply,H,sq]
  rw [(E 34).pairing_canonical.symm (v 1) (v 0)]

private theorem hermite (rank : (E 34).rank = 2) :
    ∃ w : PairE, IsMWBasis w ∧ 4 < (gram w).det := by
  -- approximate shortest possible first basis vector
  let S : Set ℝ := {x | ∃ v : PairE, IsMWBasis v ∧ H (v 0) = x}
  have b : BddBelow S := ⟨7/3, by rintro _ ⟨v,h,rfl⟩; exact (first h).le⟩
  have ns : S.Nonempty := by
    obtain ⟨v,h⟩ := (E 34).exists_isMWBasis_of_rank rank
    exact ⟨_,v,h,rfl⟩
  obtain ⟨_,⟨v,h,rfl⟩,close⟩ :=
    exists_lt_of_csInf_lt ns (show sInf S < sInf S + 0.01 by linarith)
  let a := H (v 0)
  let c := φ (v 1) (v 0)
  let n := round (c/a)
  let w : PairE := ![v 1 - n • v 0, v 0]
  have hw : IsMWBasis w := reduce h n
  have ha : 7/3 < a := first h
  have hw0 : sInf S ≤ H (w 0) := csInf_le b ⟨w,hw,rfl⟩
  have ap : 0 < a := by linarith
  have dot : φ (w 0) (w 1)^2 ≤ (a/2)^2 := by
    rw [sq_le_sq, abs_of_pos (half_pos ap)]
    have r := abs_sub_round (c/a)
    rw [div_sub' ap.ne', abs_div, abs_of_pos ap, div_le_iff₀ ap] at r
    change |c - a * n| ≤ 1/2 * a at r
    rw [mul_comm a, mul_comm (1/2), ← div_eq_mul_one_div] at r
    change |φ (v 1 - n • v 0) (v 0)| ≤ _
    rw [map_sub,map_zsmul,LinearMap.sub_apply,LinearMap.smul_apply,zsmul_eq_mul]
    exact r
  refine ⟨w,hw,?_⟩
  rw [area]
  change 4 < H (w 0) * a - _
  have : a - 0.01 ≤ H (w 0) := by linarith
  nlinarith only [ha,dot,mul_le_mul_of_nonneg_right this ap.le]

theorem lattice (rank : (E 34).rank = 2) (gen : Generate) :
    IsMWBasis pq ∧ 4 < (gram pq).det := by
  obtain ⟨v,h,lo⟩ := hermite rank
  have hi : (gram pq).det < 16 := by
    rw [area]
    have hp := (abs_P.bounds sf34).1
    have hp0 : 0 ≤ H P := le_trans (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) hp
    change H P * H Q - _ < 16
    nlinarith [test_bounds.1,test_bounds.2]
  rw [gram_change h] at hi ⊢
  have nz := odd_mat h gen
  have lt : (mat h pq).det^2 < 4 := by
    generalize (mat h pq).det = d at hi ⊢
    rify
    nlinarith
  have s : (mat h pq).det = 1 ∨ (mat h pq).det = -1 := by
    by_contra! hn
    rcases (show (mat h pq).det ≤ -2 ∨ 2 ≤ (mat h pq).det by omega) with l|l <;> nlinarith
  exact ⟨unit h _ (Int.isUnit_iff.mpr s), by rcases s with e|e <;> simpa [e]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
