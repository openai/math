module
public import Mathlib.LinearAlgebra.Matrix.Transvection

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Chart

/-!
# One hot-pair to cold-bit gate

We use a single transvection between basis states of three bits,
flipping all of them, and in particular **two** hot bits.
Thus in the exterior algebra this is even on the hot wire;
this variant avoids parity string bookkeeping between copies
of the gate. The transfer to a hot shear will use commutators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open MatU
open scoped _root_.Matrix

variable {G : Type} [Fintype G] [DecidableEq G] {i j k : G}

def tx (h : i ≠ j) (z : ℂ) : MatU G :=
  ofDet (Matrix.transvection i j z)
    (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

theorem mat_tx (h : i ≠ j) (z) :
    (tx h z).mat = 1 + Matrix.single i j z := rfl

@[simp] theorem det_tx (h : i ≠ j) (z) : (tx h z).det = 1 := by
  rw [det_eq]; exact Matrix.det_transvection_of_ne _ _ h _

theorem tx_zero (h : i ≠ j) : tx h 0 = 1 :=
  MatU.ext (by simp [mat_tx,mat_one])

theorem tx_mul (h : i ≠ j) (z w) : tx h z * tx h w = tx h (z+w) :=
  MatU.ext (by rw [mat_mul]; exact Matrix.transvection_mul_transvection_same _ _ h ..)

theorem tx_neg (h : i ≠ j) (z) : tx h (-z) = (tx h z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [tx_mul]; simp [tx_zero])

theorem tx_comm (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (z w) :
    tx ij z * tx jk w * (tx ij z)⁻¹ * (tx jk w)⁻¹ = tx ik (z*w) := by
  rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply MatU.ext
  simp [mat_mul,mat_tx,add_mul,mul_add,jk.symm,ik.symm]
  abel

theorem tx_conj (h : i ≠ j) (z) (u : G → ℂˣ) :
    diag u * tx h z * (diag u)⁻¹ =
      tx h ((u i : ℂ)*z/(u j : ℂ)) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply MatU.ext
  rw [mat_mul, mat_mul,mat_tx,mat_tx,mul_add,add_mul,mul_one,one_mul]
  rw [mat_diag]
  congr 1
  ext x y
  simp [Matrix.single_apply]
  split
  · next e => obtain ⟨rfl,rfl⟩ := e; simp
  · simp

theorem tx_perm {x y} (h : i ≠ j) (h' : x ≠ y) (z)
    (σ : Equiv.Perm G) (hx : σ i = x) (hy : σ j = y) :
    perm σ * tx h z * (perm σ)⁻¹ = tx h' z := by
  subst x y
  rw [conj_perm]
  apply MatU.ext
  ext r c
  obtain ⟨r,rfl⟩ := σ.surjective r
  obtain ⟨c,rfl⟩ := σ.surjective c
  simp [mat_tx,Matrix.one_apply,Matrix.single_apply]

private theorem op_tx (h : i ≠ j) (z) :
    (tx h z).mat.opNorm ≤ Real.exp ‖z‖ := by
  rw [mat_tx]
  apply (Matrix.opNorm_add_le ..).trans
  apply le_trans _ (Real.add_one_le_exp _)
  have : Nonempty G := ⟨i⟩
  rw [Matrix.opNorm_one,add_comm]
  gcongr
  rw [Matrix.opNorm_le_iff _ (norm_nonneg _)]
  intro x
  rw [Matrix.single_mulVec]
  change l2 (Pi.single i (z*x j)) ≤ _
  rw [l2_single,norm_mul]
  exact mul_le_mul_of_nonneg_left (l2_apply_le ..) (norm_nonneg _)

theorem bound_tx (h : i ≠ j) (z) : (tx h z).Bound ‖z‖ :=
  ⟨op_tx .., by rw [← tx_neg]; simpa using op_tx h (-z)⟩

theorem tx_both (h : i ≠ j) (z) :
    tx (show (i,(0:Bit)) ≠ (j,0) by simp [h]) z *
      tx (show (i,(1:Bit)) ≠ (j,1) by simp [h]) z =
      (tx h z).kron (1 : MatU Bit) := by
  apply MatU.ext
  rw [mat_mul,mat_tx,mat_tx,add_mul,one_mul,mul_add,mul_one]
  rw [Matrix.single_mul_single_of_ne _ _ _ _ (by simp), add_zero]
  ext a b
  obtain ⟨x,p⟩ := a
  obtain ⟨y,q⟩ := b
  fin_cases p <;> fin_cases q <;>
    simp [mat_tx,mat_one,Matrix.one_apply,Matrix.single_apply]

theorem tx_high (z) :
    tx (show (0:Bit) ≠ 1 by decide) z = high z :=
  MatU.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat_tx])

abbrev Hot := Bit × Bit
abbrev Triple := Hot × Bit

/-- Special three-bit shear. Hot pair moves 00 → 11; cold bit 1 → 0. -/
def flash (z : ℂ) : MatU Triple :=
  tx (show ((1,1),0) ≠ ((0,0),1) by decide) z

theorem flash_bound (z) : (flash z).Bound ‖z‖ := bound_tx ..

theorem flash_spin (u : ℂˣ) (z : ℂ) :
    (1 : MatU Hot).kron (spin u) * flash z * ((1 : MatU Hot).kron (spin u))⁻¹ =
      flash ((u:ℂ)^2*z) := by
  unfold spin flash
  rw [one_kron_diag, tx_conj]
  congr 1
  simp [pow_two]
  ring

theorem flash_sub (z w) :
    flash z * (flash w)⁻¹ = flash (z-w) := by
  rw [flash,flash,← tx_neg,tx_mul]; rfl

private theorem move {G : Type} {i j x y : G} (h : i ≠ j) (h' : x ≠ y) :
    ∃ σ : Equiv.Perm G, σ i = x ∧ σ j = y := by
  classical
  let u := Equiv.swap i x
  have e : u i = x := Equiv.swap_apply_left ..
  have k : x ≠ u j := fun b => h (u.injective (e.trans b))
  exact ⟨u.trans (Equiv.swap (u j) y),by simp [e,Equiv.swap_apply_of_ne_of_ne k h'],by simp⟩

theorem flash_move {x y : Hot} {u v : Bit} (xy : x ≠ y) (uv : u ≠ v) :
    ∃ (σ : Equiv.Perm Hot) (ρ : Equiv.Perm Bit), ∀ z,
      (perm σ).kron (perm ρ) * flash z * ((perm σ).kron (perm ρ))⁻¹ =
        tx (show (x,u) ≠ (y,v) by simp [xy]) z := by
  obtain ⟨σ,k,l⟩ := move (by decide : ((1,1) : Hot) ≠ (0,0)) xy
  obtain ⟨ρ,m,n⟩ := move (by decide : (0:Bit) ≠ 1) uv
  refine ⟨σ,ρ,fun z => ?_⟩
  rw [perm_kron_perm]
  exact tx_perm _ _ _ _ (by simp [k,m]) (by simp [l,n])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
