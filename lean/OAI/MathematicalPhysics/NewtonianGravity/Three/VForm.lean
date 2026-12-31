module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Charts
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Density
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.Fiber
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton

/-!
# Virtual two-form: formula, closedness and density

The change from virtual to canonical pairs is triangular over the base,
so the density only sees the constant (at fixed base) scalar dilation.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open ContinuousLinearMap Module Symp MeasureTheory

open scoped FastNormed FastBox FastVolume
set_option maxSynthPendingDepth 3

theorem density_pairsForm (d : ℕ) : density (pairsForm d) = 1 := by
  let f : Pairs d ℝ →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
    (pi fun i => proj (Sum.inl i)).prod (pi fun i => proj (Sum.inr i))
  have hj : jac f = 1 := jac_eq_one_of_map_volume
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Axis d => ℝ)).bijective
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Axis d => ℝ)).map_eq
  have hp : Preserves (pairsForm d)
      (ofPairing (piForm (fun _ : Fin d => (innerSL ℝ : Bil ℝ)))) f := by
    intro x y
    rw [ofPairing_apply, piForm_apply, piForm_apply]
    rfl
  rw [hp.density_eq (jac_finrank (hj.symm ▸ zero_lt_one)), hj,
    mul_one, density_ofPairing, density_piForm]
  simp only [density_inner, Finset.prod_const_one, one_pow]

namespace Dim

section

variable {D : Dim} {S : D.Base → ℝ} {x : D.Box}

lemma contDiffAt_std {n} (hp : 0 < S x.1) (hs : ContDiffAt ℝ n S x.1) :
    ContDiffAt ℝ n (D.std S) x :=
  contDiffAt_fst.prodMk (((hs.sqrt hp.ne').comp x contDiffAt_fst).smul contDiffAt_snd)

lemma differentiableAt_std (hp : 0 < S x.1) (hs : DifferentiableAt ℝ S x.1) :
    DifferentiableAt ℝ (D.std S) x :=
  differentiableAt_fst.prodMk
    (((hs.sqrt hp.ne').comp x differentiableAt_fst).smul differentiableAt_snd)

lemma fderiv_std_apply (hp : 0 < S x.1) (hs : DifferentiableAt ℝ S x.1) (v : D.Box) :
    fderiv ℝ (D.std S) x v =
    (v.1, √(S x.1) • v.2 + (1 / (2 * √(S x.1)) * fderiv ℝ S x.1 v.1) • x.2) :=
  DFunLike.congr_fun (hasFDerivAt_fst.prodMk
    (((hs.hasFDerivAt.sqrt hp.ne').comp x hasFDerivAt_fst).smul hasFDerivAt_snd)).fderiv v

lemma vform_apply (lam : ℝ) (hp : 0 < S x.1) (hs : DifferentiableAt ℝ S x.1)
    (u v : D.Box) :
    D.vform lam S x u v = D.baseForm lam u.1 v.1 + S x.1 * pairsForm D.d u.2 v.2 +
      pairsForm D.d u.2 x.2 / 2 * fderiv ℝ S x.1 v.1 +
      pairsForm D.d x.2 v.2 / 2 * fderiv ℝ S x.1 u.1 := by
  rw [vform, pull2_apply, boxForm, prodForm_apply, fderiv_std_apply hp hs,
    fderiv_std_apply hp hs]
  simp only [map_add, map_smul, add_apply, smul_apply, (pairsForm_isSymp _).skew.self,
    smul_eq_mul]
  generalize S x.1 = y at *
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ y = a ^ 2 :=
    ⟨_, Real.sqrt_pos.mpr hp, (Real.sq_sqrt hp.le).symm⟩
  rw [Real.sqrt_sq ha.le]
  field_simp
  ring

end

variable (D : Dim)

theorem finrank_stick : finrank ℝ D.Stick = (D.d * D.p) * 2 := by
  unfold Stick Y SiteRow Ext
  rw [finrank_pi_fintype, finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_two, mul_assoc]

theorem finrank_Z : finrank ℝ D.Z = 2 * D.d := by
  unfold Z Pairs Axis
  rw [finrank_pi, Fintype.card_sum, Fintype.card_fin, two_mul]

theorem finrank_box : finrank ℝ D.Box = 2 * D.d * (D.N - 1) - 2 := by
  unfold Box Base Spinor V
  rw [finrank_prod, finrank_prod, finrank_stick, finrank_prod, finrank_euclideanSpace,
    Fintype.card_fin, finrank_Z]
  rw [D.size, show D.p + 3 - 1 = D.p + 2 from rfl, mul_add, mul_assoc 2 D.d D.p]
  have := D.two_le
  omega

theorem density_baseForm {lam : ℝ} (hl : 0 < lam) :
    density (D.baseForm lam) = lam⁻¹ ^ (D.d * D.p) := by
  have h : density (Y.omega D.Ext D.d) = 1 := by
    rw [Y.omega, density_piForm]
    exact Finset.prod_eq_one fun _ _ => density_canon _
  rw [baseForm, density_prodForm, density_smul _ D.finrank_stick,
    abs_of_pos (inv_pos.mpr hl), h, density_canon, mul_one, mul_one]

theorem density_boxForm {lam : ℝ} (hl : 0 < lam) :
    density (D.boxForm lam) = lam⁻¹ ^ (D.d * D.p) := by
  rw [boxForm, density_prodForm, density_pairsForm, density_baseForm D hl, mul_one]

variable {S : D.Base → ℝ} {x : D.Box}

theorem jac_fderiv_std (hp : 0 < S x.1) (hd : DifferentiableAt ℝ S x.1) :
    jac (fderiv ℝ (D.std S) x) = S x.1 ^ D.d := by
  refine (jac_fderiv_fst_prod (differentiableAt_std (x := x) hp hd).snd).trans ?_
  change jac (fderiv ℝ (Real.sqrt (S x.1) • .id ℝ D.Z : D.Z →L[ℝ] D.Z) x.2) = _
  rw [ContinuousLinearMap.fderiv, jac_smul, jac_id, mul_one,
    abs_of_nonneg (Real.sqrt_nonneg _), D.finrank_Z, pow_mul, Real.sq_sqrt hp.le]

theorem isSymp_vform {lam} (hl : lam ≠ 0) (hp : 0 < S x.1)
    (hd : DifferentiableAt ℝ S x.1) :
    IsSymp (D.vform lam S x) := by
  refine (D.boxForm_isSymp hl).pull (jac_pos.mp ?_)
  rw [D.jac_fderiv_std hp hd]
  exact pow_pos hp _

theorem isClosedAt_vform (lam) (hp : 0 < S x.1) (hd : ContDiffAt ℝ 2 S x.1) :
    IsClosedAt (D.vform lam S) x :=
  (isClosedAt_const ((D.baseForm_skew lam).prodForm (pairsForm_isSymp _).skew) _).pull2
    (contDiffAt_std hp hd)

theorem density_vform {lam} (hl : 0 < lam) (hp : 0 < S x.1)
    (hd : DifferentiableAt ℝ S x.1) :
    density (D.vform lam S x) = lam⁻¹ ^ (D.d * D.p) * S x.1 ^ D.d := by
  rw [vform, pull2, density_pull rfl, D.jac_fderiv_std hp hd, D.density_boxForm hl]

end Dim
end OAI.MathematicalPhysics.NewtonianGravity.Three
