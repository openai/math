module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Conormal

/-!
# Geometry of the conormal vector fields
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open scoped Matrix _root_.ContDiff

private def crossLeft (v : V 3) : V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap (crossProduct v)

private def inj : V 3 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V 3))

private def rot (i : Fin 3) : V 4 →L[ℝ] V 4 :=
  inj.comp ((crossLeft (Pi.single i 1)).comp (spCLM 3))

variable {z : V 4} {k : ℕ∞ω}

theorem Axis.cd_vec (a : Axis) (hz : x z < 2) : ContDiffAt ℝ k a.vec z := by
  cases a with
  | time => exact contDiffAt_const (c := tx 1 0)
  | radial =>
    exact contDiffAt_const.tx ((contDiffAt_x hz).neg.smul (contDiffAt_ang hz))
  | ang i => exact (rot i).contDiff.contDiffAt

theorem Axis.diff_vec (a : Axis) (hz : x z < 2) : DifferentiableAt ℝ a.vec z :=
  (a.cd_vec hz).differentiableAt one_ne_zero

theorem Axis.time_vec (z : V 4) : Axis.time.vec z = Pi.single 0 1 :=
  tx_single_zero 1

theorem Z_time {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : V 4 → E) : Z .time f = pd 0 f := by
  funext z; rw [Z, Axis.time_vec]; rfl

theorem Z_coord (a : Axis) (i : Fin 4) (z : V 4) :
    Z a (fun z => z i) z = a.vec z i := by
  rw [Z, fderiv_apply, fderiv_fun_id]
  · rfl
  · exact differentiableAt_id

variable (i : Fin 3)

theorem sp_ang_vec :
    ∀ z : V 4, sp ((Axis.ang i).vec z) =
      (2 - x z) • (Pi.single i 1 ⨯₃ ang z) := by
  intro z
  rw [Axis.vec, sp_tx, ← map_smul, sub_x_smul_ang]

theorem Z_time_x (hz : x z < 2) : Z .time x z = 0 := by
  rw [Z_time, pd_zero_x hz]

theorem Z_radial_x (hz : x z < 2) : Z .radial x z = x z := by
  rw [Z, fderiv_x hz, Axis.vec, sp_tx, dotProduct_smul, ang_dot hz, smul_eq_mul, mul_one, neg_neg]

theorem Z_ang_x (hz : x z < 2) : Z (.ang i) x z = 0 := by
  rw [Z, fderiv_x hz, sp_ang_vec, dotProduct_smul, dot_cross_self, smul_zero, neg_zero]

theorem Z_time_ang (hz : x z < 2) : Z .time ang z = 0 := by
  rw [Z_time, pd_zero_ang hz]

theorem Z_radial_ang (hz : x z < 2) : Z .radial ang z = 0 := by
  rw [Z, fderiv_ang hz, Axis.vec, sp_tx, dotProduct_smul, ang_dot hz,
    smul_eq_mul, mul_one, sub_self, smul_zero]

theorem Z_ang_ang (hz : x z < 2) :
    Z (.ang i) ang z = Pi.single i 1 ⨯₃ ang z := by
  rw [Z, fderiv_ang hz, sp_ang_vec, dotProduct_smul, dot_cross_self,
    smul_zero, zero_smul, sub_zero, inv_smul_smul₀ (sub_pos.mpr hz).ne']

theorem fderiv_time_vec (z v : V 4) :
    fderiv ℝ Axis.time.vec z v = 0 := by
  change fderiv ℝ (fun _ : V 4 => tx (n := 3) 1 0) z v = 0
  rw [fderiv_const_apply]; rfl

theorem fderiv_ang_vec (z v : V 4) :
    fderiv ℝ (Axis.ang i).vec z v = (Axis.ang i).vec v :=
  DFunLike.congr_fun (rot i).fderiv v

theorem fderiv_radial_vec (hz : x z < 2) (v : V 4) :
    fderiv ℝ Axis.radial.vec z v =
      tx 0 ((-x z) • fderiv ℝ ang z v + (-fderiv ℝ x z v) • ang z) := by
  have h := (inj.hasFDerivAt.comp z
    ((differentiableAt_x hz).hasFDerivAt.neg.smul (differentiableAt_ang hz).hasFDerivAt)).fderiv
  exact DFunLike.congr_fun h v

theorem vec_bracket_time (hz : x z < 2) (a : Axis) :
    Z a Axis.time.vec z = Z .time a.vec z := by
  cases a with
  | time => rfl
  | radial =>
    rw [Z, Z, fderiv_time_vec, fderiv_radial_vec hz, ← Z, ← Z,
      Z_time_ang hz, Z_time_x hz, smul_zero, neg_zero, zero_smul, add_zero, tx_zero_zero]
  | ang =>
    rw [Z, Z, fderiv_time_vec, fderiv_ang_vec]
    simp only [Axis.vec, sp_tx, map_zero, tx_zero_zero]

theorem vec_bracket_radial (hz : x z < 2) (a : Axis) :
    Z a Axis.radial.vec z = Z .radial a.vec z := by
  cases a with
  | time => exact (vec_bracket_time hz _).symm
  | radial => rfl
  | ang j =>
    rw [Z, Z, fderiv_ang_vec, fderiv_radial_vec hz, ← Z, ← Z,
      Z_ang_ang _ hz, Z_ang_x _ hz, neg_zero, zero_smul, add_zero]
    rw [Axis.vec, Axis.vec, sp_tx, map_smul]

theorem sum_vec_ang (z : V 4) (v : V 3) :
    (∑ i, v i • (Axis.ang i).vec z) = tx 0 (v ⨯₃ sp z) := by
  let L : V 3 →L[ℝ] V 4 :=
    inj.comp (LinearMap.toContinuousLinearMap (crossProduct.flip (sp z)))
  change (∑ i, v i • L (Pi.single i 1)) = L v
  simp_rw [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

theorem vec_bracket_ang (j : Fin 3) (z : V 4) :
    Z (.ang i) (Axis.ang j).vec z - Z (.ang j) (Axis.ang i).vec z =
      -(∑ k, ((Pi.single i 1 : V 3) ⨯₃ Pi.single j 1) k • (Axis.ang k).vec z) := by
  rw [Z, Z, fderiv_ang_vec, fderiv_ang_vec, sum_vec_ang, cross_cross]
  simp only [Axis.vec, sp_tx, ← tx_neg, neg_zero, neg_sub, ← tx_sub, sub_self]

theorem vec_decompose_polar (hz : x z < 2) (w : V 3) :
    (∑ i, (ang z ⨯₃ w) i • (Axis.ang i).vec z) =
      tx 0 ((2 - x z) • (w - (ang z ⬝ᵥ w) • ang z)) := by
  rw [sum_vec_ang, ← sub_x_smul_ang z, map_smul, cross_cross_eq_smul_sub_smul,
    ang_dot hz, one_smul, dotProduct_comm w]

theorem vec_decompose (hz : x z < 2) (hx : x z ≠ 0) (v : V 4) :
    v 0 • Axis.time.vec z +
    (-(ang z ⬝ᵥ sp v) / x z) • Axis.radial.vec z +
    (2 - x z)⁻¹ • (∑ i, (ang z ⨯₃ sp v) i • (Axis.ang i).vec z) = v := by
  rw [vec_decompose_polar hz, Axis.vec, Axis.vec]
  simp only [← tx_smul, ← tx_add, mul_one, mul_zero, add_zero, smul_zero, zero_add]
  rw [smul_smul, mul_neg, div_mul_cancel₀ _ hx, neg_neg,
    inv_smul_smul₀ (sub_pos.mpr hz).ne', add_sub_cancel, tx_sp]

/-! ## Divergences for the coordinate measure -/

theorem div_time_vec (z : V 4) : (∑ i, pd i Axis.time.vec z i) = 0 := by
  simp only [pd, fderiv_time_vec, Pi.zero_apply, Finset.sum_const_zero]

theorem div_ang_vec (z : V 4) : (∑ j, pd j (Axis.ang i).vec z j) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [pd, fderiv_ang_vec, Axis.vec]
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [sp_single_succ]
    have h := dot_cross_self (Pi.single i 1 : V 3) (Pi.single j 1)
    rw [single_dotProduct, one_mul] at h
    exact h

theorem div_radial_vec (hz : x z < 2) :
    (∑ i, pd i Axis.radial.vec z i) = 1 - 2 * x z / (2 - x z) := by
  rw [Fin.sum_univ_succ]
  simp only [pd, fderiv_radial_vec hz, tx_zero, zero_add, tx_succ,
    fderiv_x hz, fderiv_ang hz, sp_single_succ, dotProduct_single, mul_one, neg_neg,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
  have h : (∑ i : Fin 3, ang z i * ang z i) = 1 := ang_dot hz
  rw [Finset.sum_add_distrib, h, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Smoothness and equality -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V 4 → E}

theorem Extensions.ContDiffAt.kerrZ (hf : ContDiffAt ℝ (k + 1) f z)
    (hz : x z < 2) (a : Axis) : ContDiffAt ℝ k (Z a f) z :=
  hf.fderiv_right_succ.clm_apply (a.cd_vec hz)

open Extensions

theorem cdAt_Zs (hf : ContDiffAt ℝ ∞ f z) (hz : x z < 2) (w : Word) :
    ContDiffAt ℝ ∞ (Zs w f) z := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact ih.kerrZ hz a

open _root_.Filter Topology

theorem Extensions.Filter.EventuallyEq.kerrZ (h : f =ᶠ[𝓝 z] g) (a : Axis) :
    Z a f =ᶠ[𝓝 z] Z a g :=
  h.fderiv (𝕜 := ℝ) |>.mono fun _ e => DFunLike.congr_fun e _

theorem Extensions.Filter.EventuallyEq.kerrZs (h : f =ᶠ[𝓝 z] g) (w : Word) :
    Zs w f =ᶠ[𝓝 z] Zs w g := by
  induction w with
  | nil => exact h
  | cons a _ ih => exact ih.kerrZ a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
