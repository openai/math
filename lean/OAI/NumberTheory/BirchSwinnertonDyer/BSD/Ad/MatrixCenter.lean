module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU.MatrixBlock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Avg

/-! Centering by log determinant; finite tensor products. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Info

namespace MatU

variable {X G H : Type*} [Finite X] [Finite G] [Finite H]
variable (u v : MatU G)

/-- Mean log dilation, log absolute determinant over dimension. -/
@[expose] def dilation : ℝ := Real.log ‖u.det‖ / Nat.card G

@[simp] theorem dilation_one : (1 : MatU G).dilation = 0 := by simp [dilation]

@[simp] theorem dilation_mul : (u*v).dilation = u.dilation + v.dilation := by
  simp [dilation, Real.log_mul, add_div]

@[simp] theorem dilation_inv : u⁻¹.dilation = -u.dilation := by
  simp [dilation, neg_div]

theorem Unitary.dilation {u : MatU G} (hu : u.Unitary) : u.dilation = 0 := by
  simp [MatU.dilation, hu.norm_det]

theorem Bound.abs_dilation [Nonempty G] {u : MatU G} {a : ℝ} (hu : u.Bound a) :
    |u.dilation| ≤ a := by
  have hp : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [dilation, abs_div, abs_of_pos hp, div_le_iff₀' hp]
  exact hu.log_norm_det

theorem dilation_eq_zero [Nonempty G] : u.dilation = 0 ↔ ‖u.det‖ = 1 := by
  have hp : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [dilation, div_eq_zero_iff, or_iff_left hp.ne']
  rw [← Real.exp_eq_exp, Real.exp_log (norm_pos_iff.mpr u.det_ne), Real.exp_zero]

@[simp] theorem dilation_reindex (e : G ≃ H) :
    (u.reindex e).dilation = u.dilation := by simp [dilation, Nat.card_congr e]

theorem SVD.dilation {u : MatU G} (s : SVD u) :
    u.dilation = avg (fun i => Real.log ‖(s.d i : ℂ)‖) := by
  let := Fintype.ofFinite G
  rw [MatU.dilation, avg, tsum_fintype, s.log_norm_det]

theorem dilation_diag (d : G → ℂˣ) :
    (diag d).dilation = avg (fun i => Real.log ‖(d i : ℂ)‖) :=
  (SVD.ofDiag d).dilation

@[simp] theorem dilation_scalar [Nonempty G] (z : ℂˣ) :
    (scalar G z).dilation = Real.log ‖(z : ℂ)‖ := by
  simp [scalar, dilation_diag]

theorem dilation_block (f : X → MatU G) :
    (block f).dilation = avg (fun i => (f i).dilation) := by
  rw [(SVD.ofBlock fun i => (f i).svd).dilation, avg_prod]
  exact avg_congr fun i => (f i).svd.dilation.symm

@[simp] theorem dilation_kron [Nonempty G] [Nonempty H] (w : MatU H) :
    (u.kron w).dilation = u.dilation + w.dilation := by
  have hg : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have hh : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  simp [dilation, Real.log_mul, Real.log_pow, Nat.card_prod]
  field_simp

@[fun_prop] theorem continuous_dilation : Continuous (dilation (G := G)) :=
  (continuous_det.norm.log (by simp)).div_const _

end MatU

section

/-- Exponential as complex unit. -/
@[expose] def expU (z : ℂ) : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero z)

variable (z w : ℂ)

@[simp] theorem val_expU : (expU z : ℂ) = Complex.exp z := rfl

@[simp] theorem expU_zero : expU 0 = 1 := Units.ext (by simp)

theorem expU_add : expU (z+w) = expU z * expU w :=
  Units.ext (by simp [Complex.exp_add])

theorem expU_neg : expU (-z) = (expU z)⁻¹ :=
  Units.ext (by simp [Complex.exp_neg])

theorem expU_sub : expU (z-w) = expU z / expU w :=
  by rw [sub_eq_add_neg, expU_add, expU_neg, div_eq_mul_inv]

theorem expU_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    expU (∑ i ∈ s, f i) = ∏ i ∈ s, expU (f i) := by
  classical induction s using Finset.induction_on <;> simp [*, expU_add]

theorem expU_nat_mul (n : ℕ) : expU (n*z) = expU z ^ n :=
  Units.ext (by simp [Complex.exp_nat_mul])

theorem expU_int_mul (n : ℤ) : expU (n*z) = expU z ^ n :=
  Units.ext (by simp [Complex.exp_int_mul])

theorem log_norm_expU : Real.log ‖(expU z : ℂ)‖ = z.re := by simp [Complex.norm_exp]

@[fun_prop] theorem continuous_expU : Continuous expU :=
  Units.isEmbedding_val₀.continuous_iff.mpr Complex.continuous_exp
end

namespace MatU

variable {G H : Type*} [Finite G] [Finite H] (u v : MatU G)

/-- Centering, by a positive scalar factor. -/
@[expose] def center := scalar G (expU (-u.dilation)) * u

theorem center_of_zero (h : u.dilation = 0) : u.center = u := by simp [center, h]

@[simp] theorem center_one : (1 : MatU G).center = 1 := center_of_zero _ dilation_one

theorem Unitary.center {u : MatU G} (hu : u.Unitary) : u.center = u :=
  center_of_zero u hu.dilation

theorem center_mul : (u*v).center = u.center * v.center := by
  simp only [center, dilation_mul, Complex.ofReal_add, neg_add, expU_add, scalar_mul, mul_assoc]
  rw [(scalar_comm u _).left_comm]

theorem center_inv : u⁻¹.center = u.center⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← center_mul])

theorem center_reindex (e : G ≃ H) : (u.reindex e).center = u.center.reindex e := by
  simp [center, reindex_mul]

@[fun_prop] theorem continuous_center : Continuous (center (G := G)) := by
  unfold center
  fun_prop

variable [Nonempty G]

@[simp] theorem dilation_center : u.center.dilation = 0 := by
  rw [center, dilation_mul, dilation_scalar, log_norm_expU]
  simp

@[simp] theorem norm_det_center : ‖u.center.det‖ = 1 :=
  (dilation_eq_zero _).mp u.dilation_center

@[simp] theorem center_center : u.center.center = u.center :=
  center_of_zero _ u.dilation_center

theorem Bound.center {u : MatU G} {a : ℝ} (hu : u.Bound a) : u.center.Bound (a+a) :=
  (Bound.scalar (by simpa only [log_norm_expU, Complex.neg_re, Complex.ofReal_re, abs_neg]
    using hu.abs_dilation)).mul hu

theorem center_kron [Nonempty H] (w : MatU H) :
    (u.kron w).center = u.center.kron w.center := by
  rw [center, dilation_kron, Complex.ofReal_add, neg_add, expU_add,
    ← scalar_kron_scalar, center, center, mul_kron_mul]

theorem center_scalar (z : ℂˣ) :
    (scalar G z).center = scalar G (expU (-Real.log ‖(z : ℂ)‖) * z) := by
  simp [center, scalar_mul]

theorem Unitary.center_scalar (z : ℂˣ) : (MatU.scalar G z).center.Unitary := by
  rw [MatU.center_scalar]
  refine .scalar ?_
  simp [Complex.norm_exp, Real.exp_neg, Real.exp_log, norm_pos_iff]

end MatU

namespace MatU

variable {I G H : Type*} [Finite I] [Finite G] [Finite H]

section
omit [Finite I]
variable [Fintype I]

private def tmat (u : I → MatU G) : Matrix (I → G) (I → G) ℂ :=
  Matrix.of fun i j => ∏ k, (u k).mat (i k) (j k)

omit [Finite G] in
private theorem prod_gate [DecidableEq G] [DecidableEq (I → G)]
    (i j : I → G) (x : I → ℂ) :
    (∏ k, if i k = j k then x k else 0) = if i = j then ∏ k, x k else 0 := by
  split
  · subst j; simp
  · rename_i h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (_root_.ite_eq_right hk)

private theorem tmat_mul [Fintype G] [DecidableEq I] (u v : I → MatU G) :
    tmat (fun k => u k * v k) = tmat u * tmat v := by
  ext
  simp [Matrix.mul_apply, tmat, mat_mul, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem tmat_one [DecidableEq G] [DecidableEq (I → G)] :
    tmat (fun _ : I => (1 : MatU G)) = 1 := by
  ext; simp [tmat, mat_one, Matrix.one_apply, prod_gate]

end

variable (u v : I → MatU G)

/-- Homogeneous tensor product with finite index. -/
def pack : MatU (I → G) := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite G
  refine ofDet (tmat u) (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse
    (B := tmat (fun i => (u i)⁻¹)) ?_))
  simp [← tmat_mul, tmat_one]

theorem pack_apply [F : Fintype I] (i j) :
    (pack u).mat i j = ∏ k, (u k).mat (i k) (j k) := by
  rw [Subsingleton.elim F (Fintype.ofFinite I)]
  rfl

theorem pack_mul : pack (fun i => u i * v i) = pack u * pack v := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite G
  apply MatU.ext
  rw [mat_mul]
  exact tmat_mul u v

@[simp] theorem pack_one : pack (fun _ : I => (1 : MatU G)) = 1 := by
  classical
  let := Fintype.ofFinite I
  apply MatU.ext
  rw [mat_one]
  exact tmat_one

theorem pack_inv : pack (fun i => (u i)⁻¹) = (pack u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← pack_mul])

theorem Unitary.pack {u : I → MatU G} (h : ∀ i, (u i).Unitary) :
    (pack u).Unitary := by
  let := Fintype.ofFinite I
  rw [Unitary, ← pack_inv]
  ext
  simp [pack_apply, fun i => (h i).mat_inv]

theorem pack_diag [Fintype I] (d : I → G → ℂˣ) :
    pack (fun i => diag (d i)) = diag (fun a => ∏ i, d i (a i)) := by
  classical
  ext
  simp [pack_apply, diag_apply, prod_gate]

theorem pack_scalar [Fintype I] (z : I → ℂˣ) :
    pack (fun i => scalar G (z i)) = scalar _ (∏ i, z i) :=
  pack_diag (fun i _ => z i)

theorem pack_perm (σ : I → G ≃ G) :
    pack (fun i => perm (σ i)) = perm (Equiv.piCongrRight σ) := by
  classical
  let := Fintype.ofFinite I
  ext i j
  simp [pack_apply, perm_apply]
  simpa using prod_gate i (Equiv.piCongrRight σ j) (fun _ => 1)

theorem pack_reindex (e : I → G ≃ H) :
    pack (fun i => (u i).reindex (e i)) =
      (pack u).reindex (Equiv.piCongrRight e) := by
  let := Fintype.ofFinite I
  ext; simp [pack_apply]

theorem pack_comp {J : Type*} [Finite J] (e : J ≃ I) :
    pack (fun j => u (e j)) = (pack u).reindex (e.symm.arrowCongr (Equiv.refl G)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  ext
  simp [pack_apply]
  rw [← Equiv.prod_comp e]
  simp

theorem pack_kron (w : I → MatU H) :
    (pack (fun i => (u i).kron (w i))).reindex (Equiv.arrowProdEquivProdArrow ..) =
      (pack u).kron (pack w) := by
  let := Fintype.ofFinite I
  ext
  simp [pack_apply, Finset.prod_mul_distrib]

theorem pack_block (f : I → H → MatU G) :
    (pack (fun i => block (f i))).reindex (Equiv.arrowProdEquivProdArrow ..) =
      block (fun x => pack (fun i => f i (x i))) := by
  classical
  let := Fintype.ofFinite I
  ext
  simp [pack_apply, block_apply, prod_gate]

@[fun_prop] theorem continuous_pack : Continuous (pack (I := I) (G := G)) := by
  let := Fintype.ofFinite I
  refine continuous_iff.mpr (continuous_matrix fun i j => ?_)
  simp only [pack_apply]
  fun_prop

variable [Fintype I]

namespace SVD
variable {u} (s : ∀ i, SVD (u i))

@[expose] def ofPack : SVD (pack u) where
  left := pack (fun i => (s i).left)
  d a := ∏ i, (s i).d (a i)
  right := pack (fun i => (s i).right)
  unitary_left := .pack (fun i => (s i).unitary_left)
  unitary_right := .pack (fun i => (s i).unitary_right)
  eq := by
    rw [← pack_diag (fun i => (s i).d), ← pack_mul, ← pack_mul]
    exact congrArg pack (funext fun i => (s i).eq)

theorem log_norm_ofPack (a : I → G) :
    Real.log ‖((ofPack s).d a : ℂ)‖ = ∑ i, Real.log ‖((s i).d (a i) : ℂ)‖ := by
  simp [ofPack, Real.log_prod]

end SVD

theorem Bound.pack {u : I → MatU G} {a : I → ℝ} (h : ∀ i, (u i).Bound (a i)) :
    (pack u).Bound (∑ i, a i) := by
  let s i := (u i).svd
  refine ((SVD.ofPack s).bound_iff _).mpr fun x => ?_
  rw [SVD.log_norm_ofPack]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((s i).bound_iff _).mp (h i) _

theorem dilation_pack [Nonempty G] : (pack u).dilation = ∑ i, (u i).dilation := by
  classical
  let s i := (u i).svd
  rw [(SVD.ofPack s).dilation]
  simp_rw [SVD.log_norm_ofPack]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(s i).dilation]
  exact (avg_relabel (Equiv.piSplitAt i (fun _ => G))
    (fun x => Real.log ‖((s i).d x.1 : ℂ)‖)).trans (avg_fst (fun x => Real.log ‖((s i).d x : ℂ)‖))

omit [Fintype I] in
theorem center_pack [Nonempty G] :
    (pack u).center = pack (fun i => (u i).center) := by
  let := Fintype.ofFinite I
  simp [center, dilation_pack, pack_mul, pack_scalar, ← expU_sum]

end MatU
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
