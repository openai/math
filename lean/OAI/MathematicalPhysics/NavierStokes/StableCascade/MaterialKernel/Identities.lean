module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.VariationWithRelabeling
public import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.HomogeneousDifferentialOperators
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Piola
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Aperture kernel calculus (IV, CO)

* `Frozen`: formulae for the principal kernel `K₀`. Euclidean Hessian
  (via a radial field), Piola, solenoidality in families.
* `Controls`: the kernel in a motion. Regularity, symmetry, solenoidality.
  Exact desingularization via smooth secants, for both kernel and variation.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set Filter
open scoped FastNormed FastCol FastMatrix Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

namespace Frozen

variable {X : AsymptoticVector3}

/-! ## Hessian off zero via the inverse-square kernel -/

private lemma jac_force (hx : X ≠ 0) :
    jacobianWithin univ (fun x => -colForce x) X = colHessian X :=
  Matrix.ext_of_mulVec_single fun i => by
    rw [jacobianWithin_mulVec, (HasRegularDerivAlongAt.id.colForce hx).neg.eqn, neg_neg]

private lemma div_force (hx : X ≠ 0) :
    cdiv univ (fun x => -colForce x) X = 0 := by
  rw [← trace_jacobianWithin, jac_force hx, trace_colHessian]

lemma reg_hessian : RegularOn colHessian {X | X ≠ 0} :=
  ((reg_colForce RegularOn.id (fun _ h => h)).neg.jacobianWithin_univ isOpen_ne).congr
    fun _ hx => (jac_force hx).symm

lemma jet_hessian (hx : X ≠ 0) :
    JetBound {v | ‖v‖ ≤ ‖X‖} colHessian X (‖X‖ ^ 3)⁻¹ := by
  have j : JetBound {v | ‖v‖ ≤ ‖X‖} (fun x => x) X ‖X‖ := .id le_rfl fun _ h => h
  have h := (jetNorm_colForce j hx le_rfl).neg.cjac
    (norm_pos_iff.mpr hx) (by simp [Metric.closedBall])
  exact (h.congr ((eventually_ne_nhds hx).mono fun _ hz => (jac_force hz).symm)).mono
    (by rw [div_eq_mul_inv, ← mul_inv, ← pow_succ])

private lemma div_hessian (hx : X ≠ 0) (v : AsymptoticVector3) :
    cdiv univ (fun z => colHessian z *ᵥ v) X = 0 := by
  let F x := -colForce x
  have hr : RegularAt F X := (HasRegularDerivAlongAt.id (v := v) |>.colForce hx).reg.neg
  have h₁ : (fun z => colHessian z *ᵥ v) =ᶠ[𝓝 X] dirDerivWithin univ v F :=
    (eventually_ne_nhds hx).mono fun _ hz => by
      dsimp only
      rw [← jac_force hz, jacobianWithin_mulVec]
  rw [cdiv_congr h₁, ← hr.dirDerivWithin_cdiv]
  exact cds_zero_near ((eventually_ne_nhds hx).mono fun _ hz => div_force hz) [v]

lemma even_hessian (X : AsymptoticVector3) : colHessian (-X) = colHessian X := by
  simp [colHessian]

/-! ## Principal kernel -/

lemma symm_K₀ (A X) : (K₀ A X)ᵀ = K₀ A X := by
  simp [K₀, Matrix.transpose_vecMulVec]

lemma hom_K₀ (A) {c : 𝓡} (hc : 0 < c) (X) :
    K₀ A (c • X) = (c ^ 3)⁻¹ • K₀ A X := by
  have hc' := hc.ne'
  simp only [K₀, Matrix.mulVec_smul, clen_smul, abs_of_pos hc,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_sub, smul_smul, mul_pow,
    div_eq_mul_inv, mul_inv]
  congr 2
  · field_simp
  · ring

private lemma K₀_one (X) : K₀ 1 X = colHessian X := by
  simp [K₀, colHessian]

lemma hom_hessian {c : 𝓡} (hc : 0 < c) (X) :
    colHessian (c • X) = (c ^ 3)⁻¹ • colHessian X := by
  simpa only [K₀_one] using hom_K₀ 1 hc X

variable {A : AsymptoticMatrix3}

private lemma mulVec_ne (h : A.det ≠ 0) (hx : X ≠ 0) : A *ᵥ X ≠ 0 :=
  mt (Matrix.eq_zero_of_mulVec_eq_zero h) hx

lemma K₀_eq (h : A.det ≠ 0) (X) :
    K₀ A X = A⁻¹ * colHessian (A *ᵥ X) * (A⁻¹)ᵀ := by
  rw [colHessian, mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_vecMulVec,
    Matrix.smul_mul, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    inv_mulVec A (isUnit_iff_ne_zero.mpr h), Matrix.mul_smul,
    Matrix.smul_mul, mul_one]
  rfl

lemma mul_col (A B : AsymptoticMatrix3) (i) : (A * B).col i = A *ᵥ B.col i := rfl

private def region : Set (AsymptoticMatrix3 × AsymptoticVector3) := {p | p.1.det ≠ 0 ∧ p.2 ≠ 0}

lemma reg_K₀ : RegularOn (fun p : AsymptoticMatrix3 × AsymptoticVector3 => K₀ p.1 p.2)
    {p | p.1.det ≠ 0 ∧ p.2 ≠ 0} := by
  have ha : RegularOn (fun p => p.1⁻¹) region := RegularOn.id.fst.matInv fun _ hp => hp.1
  exact ((ha.matMul (reg_hessian.comp (RegularOn.id.fst.mulVec RegularOn.id.snd)
    (fun _ hp => mulVec_ne hp.1 hp.2))).matMul ha.transpose).congr fun _ hp => K₀_eq hp.1 _

private lemma open_invertible : IsOpen {A : AsymptoticMatrix3 | A.det ≠ 0} :=
  isOpen_ne.preimage continuous_id.matrix_det

private lemma open_region : IsOpen region := open_invertible.prod isOpen_ne

private lemma regularAt_K₀ (h : A.det ≠ 0) (hx : X ≠ 0) :
    RegularAt (fun p => K₀ p.1 p.2) (A, X) :=
  reg_K₀.regAt (open_region.mem_nhds ⟨h, hx⟩)

lemma reg_left_K₀ (h : A.det ≠ 0) (hx : X ≠ 0) :
    RegularAt (fun B => K₀ B X) A :=
  (regularAt_K₀ h hx).comp (f := fun B => (B, X)) (RegularAt.id.prod (.const _))

private lemma reg_right_K₀ (h : A.det ≠ 0) (hx : X ≠ 0) :
    RegularAt (K₀ A) X :=
  (regularAt_K₀ h hx).comp ((RegularAt.const _).prod .id)

-- Abstract over the function here to speed up definitional equality.
private lemma vary {f : AsymptoticMatrix3 → AsymptoticVector3 → AsymptoticMatrix3}
    (hr : RegularOn (Function.uncurry f) region) :
    RegularOn (fun p : AsymptoticMatrix3 × AsymptoticMatrix3 ×
      AsymptoticVector3 => dirDerivWithin univ p.2.1 (fun B => f B p.2.2) p.1)
      {p | p.1.det ≠ 0 ∧ p.2.2 ≠ 0} := by
  let S : Set (AsymptoticMatrix3 × AsymptoticMatrix3 × AsymptoticVector3) :=
    {p | p.1.det ≠ 0 ∧ p.2.2 ≠ 0}
  have g : RegularOn (fun p => f p.1 p.2.2) S :=
    hr.comp (RegularOn.id.fst.prod RegularOn.id.snd.snd) fun _ hp => hp
  exact g.sliceDir_left RegularOn.id.snd.fst
    (fun _ hp => (open_invertible.eventually_mem hp.1).mono fun _ h => ⟨h, hp.2⟩)

lemma reg_dK₀ : RegularOn (fun p : AsymptoticMatrix3 ×
    AsymptoticMatrix3 × AsymptoticVector3 => dK₀ p.1 p.2.1 p.2.2)
    {p | p.1.det ≠ 0 ∧ p.2.2 ≠ 0} :=
  vary (f := K₀) reg_K₀

lemma symm_dK₀ (h : A.det ≠ 0) (D) (hx : X ≠ 0) :
    (dK₀ A D X)ᵀ = dK₀ A D X := by
  simpa only [symm_K₀, dK₀] using ((reg_left_K₀ h hx).cdr.dirDerivWithin_transpose D).symm

/-! ## Solenoidality -/

/-- Pull back Hessian column combination along a label map. -/
lemma div_pull {F : AsymptoticVector3 → AsymptoticVector3}
    (hf : RegularAt F X) (hne : F X ≠ 0) (v : AsymptoticVector3) :
    cdiv univ (fun z => (jacobianWithin univ F z).adjugate *ᵥ colHessian (F z) *ᵥ v) X = 0 := by
  rw [cdiv_pull hf ((jet_hessian hne).reg.mulVec (.const v)), div_hessian hne, mul_zero]

lemma div_K₀ (h : A.det ≠ 0) (hx : X ≠ 0) (i) :
    cdiv univ (fun z => (K₀ A z).col i) X = 0 := by
  refine (cdiv_congr ?_).trans (div_pull (.mulVec (.const A) .id) (mulVec_ne h hx)
    (A.det⁻¹ • (A⁻¹)ᵀ.col i))
  filter_upwards with z
  rw [K₀_eq h, mul_assoc, mul_col, mul_col, jacobianWithin_mulVec_id,
    Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.smul_mulVec]
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
variable [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {x : E}

lemma div_variation {f : E × AsymptoticVector3 → AsymptoticMatrix3}
    (hf : RegularAt f (x, X)) (v : E) (i)
    (h : ∀ᶠ y in 𝓝 x, cdiv univ (fun z => (f (y, z)).col i) X = 0) :
    cdiv univ (fun z => (dirDerivWithin univ v (fun y => f (y, z)) x).col i) X = 0 := by
  refine (cdiv_congr ?_).trans (((hf.col i).cdat_cdiv v).eqn.symm.trans ?_)
  · filter_upwards [(continuous_const.prodMk continuous_id').continuousAt.eventually
      hf.eventually] with z hz
    have hr : RegularAt (fun y => f (y, z)) x :=
      hz.comp (f := fun y => (y, z)) (.prod .id (.const _))
    exact (hr.cdr.dirDerivWithin_col i v).symm
  · exact cds_zero_near h [v]

end

lemma div_dK₀ (h : A.det ≠ 0) (D) (hx : X ≠ 0) (i) :
    cdiv univ (fun z => (dK₀ A D z).col i) X = 0 := by
  refine div_variation (regularAt_K₀ h hx) D i ?_
  filter_upwards [open_invertible.mem_nhds h] with B hb
  exact div_K₀ hb hx i

/-! ## Input-frame transformations -/

private lemma covariance (h : A.det ≠ 0) {B : AsymptoticMatrix3} (hb : B.det ≠ 0) (X) :
    K₀ A (B *ᵥ X) = B * K₀ (A * B) X * Bᵀ := by
  have hab : (A * B).det ≠ 0 := (Matrix.det_mul A B).trans_ne (mul_ne_zero h hb)
  have hm : B * (A * B)⁻¹ = A⁻¹ := by
    rw [Matrix.mul_inv_rev, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb),
      one_mul]
  rw [K₀_eq h, K₀_eq hab, Matrix.mulVec_mulVec, ← hm]
  simp only [Matrix.transpose_mul, mul_assoc]

/-- Differentiated input-frame covariance. -/
lemma transform (h : A.det ≠ 0) (M : AsymptoticMatrix3) (hx : X ≠ 0) :
    dK₀ A (A * M) X = dirDerivWithin univ (M *ᵥ X) (K₀ A) X - M * K₀ A X - K₀ A X * Mᵀ := by
  have he : (fun B => K₀ A (B *ᵥ X)) =ᶠ[𝓝 1] fun B => B * K₀ (A * B) X * Bᵀ := by
    filter_upwards [open_invertible.mem_nhds (show (1 : AsymptoticMatrix3).det ≠ 0 by simp)] with B hB
    exact covariance h hB _
  have hl : dirDerivWithin univ M (fun B => cdVia (K₀ A) (B *ᵥ X)) 1 =
      dirDerivWithin univ (M *ᵥ X) (K₀ A) X := by
    chain_cd
    · simpa only [Matrix.one_mulVec] using reg_right_K₀ h hx
    · simp
  have hr : dirDerivWithin univ M (fun B => B * cdVia (fun C => K₀ C X) (A * B) * Bᵀ) 1 =
      M * K₀ A X + dK₀ A (A * M) X + K₀ A X * Mᵀ := by
    chain_cd
    · simpa using reg_left_K₀ h hx
    · simp [dK₀, cdVia]
  rw [hl.symm.trans ((dirDerivWithin_congr_near he M).trans hr)]
  abel

private lemma euler (h : A.det ≠ 0) (hx : X ≠ 0) :
    dirDerivWithin univ X (K₀ A) X = (-3 : 𝓡) • K₀ A X := by
  have he : (fun c : 𝓡 => K₀ A (c • X)) =ᶠ[𝓝 1] fun c => (c ^ 3)⁻¹ • K₀ A X :=
    (eventually_gt_nhds (zero_lt_one' 𝓡)).mono fun _ hc => hom_K₀ A hc X
  exact mod_cast dirDerivWithin_radial (reg_right_K₀ h hx) 3 he

lemma scale (h : A.det ≠ 0) (hx : X ≠ 0) :
    dK₀ A A X = (-5 : 𝓡) • K₀ A X := by
  have ht := transform h 1 hx
  rw [mul_one, Matrix.one_mulVec, euler h hx, one_mul, Matrix.transpose_one, mul_one] at ht
  rw [ht, show (-5 : 𝓡) = -3 - 1 - 1 by ring, sub_smul, sub_smul, one_smul]

end Frozen

open Frozen

variable {a : Aperture} {m : Motion} (c : Controls a m)
variable {t e r : 𝓡} {x y X : AsymptoticVector3} {k : ℝ}

/-! ## Regular families -/

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] [NormedAddCommGroup P]
variable [NormedSpace 𝓡 P]

/-- The joint regularity and slice regularity we'll use for affine-path families. -/
private structure Family (f : 𝓡 × P → AsymptoticMatrix3) (S : Set P) : Prop where
  value : RegularOn (fun p => f (0, p)) S
  variation : RegularOn (fun p => dirDerivWithin univ 1 (fun e => f (e, p)) 0) S
  local_reg : ∀ p ∈ S, RegularAt f (0, p)

private lemma family {f : 𝓡 × P → AsymptoticMatrix3} {U : Set (𝓡 × P)} {S : Set P}
    (hf : RegularOn f U) (ho : IsOpen U) (hs : MapsTo (Prod.mk 0) S U) :
    Family f S where
  value := hf.comp (.prod (.const _) .id) hs
  variation := (hf.sliceCds_left_open ho [1]).comp (.prod (.const _) .id) hs
  local_reg _ hp := hf.regAt (ho.mem_nhds (hs hp))

private lemma family_hessian {L R : 𝓡 × P → AsymptoticMatrix3}
    {V : 𝓡 × P → AsymptoticVector3} {S : Set P}
    (hl : Regular L) (hr : Regular R) (hv : Regular V) (hn : ∀ p ∈ S, V (0, p) ≠ 0) :
    Family (fun z => (L z).adjugate * colHessian (V z) * (R z).adjugateᵀ) S := by
  have ho : IsOpen {z | V z ≠ 0} :=
    isOpen_ne.preimage (continuousOn_univ.mp hv.continuousOn)
  refine family ?_ ho (fun p hp => hn p hp)
  exact ((hl.adjugate.mono (subset_univ _)).matMul
    (reg_hessian.comp (hv.mono (subset_univ _)) (fun _ h => h))).matMul
      (hr.adjugate.transpose.mono (subset_univ _))

/-! ## Elementary identities -/

namespace Motion

lemma mat_zero (m : Motion) (t x) : m.mat t 0 x = m.A t x := by
  simp [Motion.mat]

lemma affine_zero (m : Motion) (t x) : m.affine t 0 x = m.F t x := by
  simp [Motion.affine]

lemma symm_two (m : Motion) (t e x y) :
    (m.twoPoint t e x y)ᵀ = m.twoPoint t e y x := by
  unfold Motion.twoPoint
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, symm_colHessian,
    ← even_hessian, neg_sub, mul_assoc]

lemma secant_zero (m : Motion) (t e x X) :
    m.secant t e x 0 X = m.mat t e x *ᵥ X := by
  simp [Motion.secant]

lemma symm_K (m : Motion) (t x y) :
    (m.K t x y)ᵀ = m.K t y x :=
  symm_two m t 0 x y

end Motion

/-! ## Deformation gradient -/

namespace Controls
open Motion (mat_zero affine_zero symm_two secant_zero)
include c

lemma regular_mat {t e : P → 𝓡} {x : P → AsymptoticVector3}
    (ht : Regular t) (he : Regular e) (hx : Regular x) :
    Regular (fun p => m.mat (t p) (e p) (x p)) :=
  (c.A_regular.after (ht.prod hx)).add (he.smul (c.dA_regular.after (ht.prod hx)))

lemma regular_affine {t e : P → 𝓡} {x : P → AsymptoticVector3}
    (ht : Regular t) (he : Regular e) (hx : Regular x) :
    Regular (fun p => m.affine (t p) (e p) (x p)) :=
  (c.regular_F.after (ht.prod hx)).add (he.smul (c.regular_Y.after (ht.prod hx)))

lemma jac_affine (t e x) : jacobianWithin univ (m.affine t e) x = m.mat t e x := by
  have hf : RegularAt (m.F t) x := (c.regular_F.regAt univ_mem).comp ((RegularAt.const t).prod .id)
  have hy : RegularAt (m.Y t) x := (c.regular_Y.regAt univ_mem).comp ((RegularAt.const t).prod .id)
  refine (jacobianWithin_add hf.diff ((RegularAt.const e).smul hy).diff).trans ?_
  rw [jacobianWithin_smul_left]
  rfl

lemma det_ne (ht : t ∈ m.I) (hx : x ∈ a.domain) : (m.A t x).det ≠ 0 :=
  (c.det _ ht _ hx).trans_ne one_ne_zero

lemma inv_eq (ht : t ∈ m.I) (hx : x ∈ a.domain) :
    (m.A t x)⁻¹ = (m.A t x).adjugate :=
  inv_of_det_one (c.det _ ht _ hx)

lemma reg_invA : RegularOn (fun p : AsymptoticVector3 × 𝓡 => (m.A p.2 p.1)⁻¹) (a.domain ×ˢ m.I) :=
  (c.A_regular.after (RegularOn.id.snd.prod RegularOn.id.fst)).matInv fun _ hp => det_ne c hp.2 hp.1

private lemma primitive {f : AsymptoticVector3 × 𝓡 → AsymptoticMatrix3}
    (hf : RegularOn f (a.domain ×ˢ m.I)) :
    RegularOn (fun p => intervalIntegral m.star p.2 fun t => f (p.1, t)) (a.domain ×ˢ m.I) := by
  refine RegularOn.ci ?_ (.const _) RegularOn.id.snd
    ((StarLocal.of_isOpen a.isOpen_domain).prod (.of_convex (convex_Icc ..)))
    (a.isOpen_domain.uniqueDiffOn.prod (col_uniqueDiffOn_Icc c.time))
  exact hf.comp (RegularOn.id.fst.fst.prod RegularOn.id.snd)
    fun _ hp => ⟨hp.1.1, uIcc_subset_Icc c.star hp.1.2 hp.2⟩

lemma reg_cum : RegularOn (fun p : AsymptoticVector3 × 𝓡 => m.cum p.2 p.1) (a.domain ×ˢ m.I) :=
  c.primitive (c.reg_invA.matMul c.reg_invA.transpose)

/-! ## Kernel away from the diagonal -/

lemma pair_ne (ht : t ∈ m.I) (hp : (x, y) ∈ a.pairs) :
    m.affine t 0 x - m.affine t 0 y ≠ 0 := by
  obtain ⟨_, s⟩ := c.stretch t ht
  rw [affine_zero, affine_zero]
  exact norm_pos_iff.mp (lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (sub_ne_zero.mpr hp.2.2)))
    (s.normal _ hp.1 _ hp.2.1))

private lemma two_family :
    Family (fun z : 𝓡 × (AsymptoticVector3 × AsymptoticVector3) ×
      𝓡 => m.twoPoint z.2.2 z.1 z.2.1.1 z.2.1.2)
      (a.pairs ×ˢ m.I) := by
  have hp : Regular (fun z : 𝓡 × (AsymptoticVector3 × AsymptoticVector3) × 𝓡 => z) := .id
  exact family_hessian
    (regular_mat c hp.snd.snd hp.fst hp.snd.fst.fst)
    (regular_mat c hp.snd.snd hp.fst hp.snd.fst.snd)
    ((regular_affine c hp.snd.snd hp.fst hp.snd.fst.fst).sub
      (regular_affine c hp.snd.snd hp.fst hp.snd.fst.snd))
    (fun _ h => pair_ne c h.2 h.1)

lemma reg_K : RegularOn (fun p => m.K p.2 p.1.1 p.1.2) (a.pairs ×ˢ m.I) :=
  (two_family c).value

lemma reg_dK : RegularOn (fun p => m.dK p.2 p.1.1 p.1.2) (a.pairs ×ˢ m.I) :=
  (two_family c).variation

lemma reg_two (ht : t ∈ m.I) (hp : (x, y) ∈ a.pairs) :
    RegularAt (fun e => m.twoPoint t e x y) 0 :=
  ((two_family c).local_reg ((x, y), t) ⟨hp, ht⟩).comp
    (f := fun e => (e, (x, y), t)) (.prod .id (.const _))

lemma symm_dK (ht : t ∈ m.I) (hp : (x, y) ∈ a.pairs) :
    (m.dK t x y)ᵀ = m.dK t y x := by
  simpa only [symm_two, Motion.dK] using ((reg_two c ht hp).cdr.dirDerivWithin_transpose 1).symm

lemma div_two (hne : m.affine t e x - m.affine t e y ≠ 0) (i) :
    cdiv univ (fun z => (m.twoPoint t e z y).col i) x = 0 := by
  have hf (z) : RegularAt (m.affine t e) z :=
    (regular_affine c (.const t) (.const e) .id).regAt univ_mem
  refine (cdiv_congr ?_).trans
    (div_pull ((hf x).sub (.const _)) hne ((m.mat t e y).adjugateᵀ.col i))
  filter_upwards with z
  rw [jacobianWithin_sub_const, jac_affine c, Motion.twoPoint, mul_assoc, mul_col, mul_col]

lemma div_K (ht : t ∈ m.I) (hp : (x, y) ∈ a.pairs) (i) :
    cdiv univ (fun z => (m.K t z y).col i) x = 0 :=
  div_two c (pair_ne c ht hp) i

lemma div_dK (ht : t ∈ m.I) (hp : (x, y) ∈ a.pairs) (i) :
    cdiv univ (fun z => (m.dK t z y).col i) x = 0 := by
  have hr : RegularAt (fun p => m.twoPoint t p.1 p.2 y) (0, x) :=
    ((two_family c).local_reg ((x, y), t) ⟨hp, ht⟩).comp
      (p := (0, x)) (f := fun p : 𝓡 × AsymptoticVector3 => (p.1, (p.2, y), t))
      (RegularAt.id.fst.prod ((RegularAt.id.snd.prod (.const _)).prod (.const _)))
  have hf (z) : ContinuousAt (fun e => m.affine t e z) 0 :=
    ((regular_affine c (.const t) .id (.const z)).regAt univ_mem).diff.continuousAt
  exact div_variation hr 1 i
    ((((hf x).sub (hf y)).eventually_ne (pair_ne c ht hp)).mono fun _ h => div_two c h i)

/-! ## Secants -/

section

variable {t e r s : P → 𝓡} {x X : P → AsymptoticVector3}

lemma regular_integrand (ht : Regular t) (he : Regular e) (hx : Regular x) (hr : Regular r)
    (hX : Regular X) (hs : Regular s) :
    Regular (fun p => m.mat (t p) (e p) (x p - (s p * r p) • X p) *ᵥ X p) :=
  (regular_mat c ht he (hx.sub ((hs.mul hr).smul hX))).mulVec hX

lemma regular_integrand_joint (ht : Regular t) (he : Regular e)
    (hx : Regular x) (hr : Regular r) (hX : Regular X) :
    RegularOn (fun z => m.mat (t z.1) (e z.1) (x z.1 - (z.2 * r z.1) • X z.1) *ᵥ X z.1)
      (univ ×ˢ uIcc 0 1) := by
  have h : Regular (fun z : P × 𝓡 => z.1) := RegularOn.id.fst
  exact (regular_integrand c (ht.after h) (he.after h) (hx.after h) (hr.after h) (hX.after h)
    RegularOn.id.snd).mono (subset_univ _)

lemma regular_secant [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P]
    (ht : Regular t) (he : Regular e) (hx : Regular x) (hr : Regular r) (hX : Regular X) :
    Regular (fun p => m.secant (t p) (e p) (x p) (r p) (X p)) := by
  unfold Motion.secant
  exact RegularOn.intervalIntegral_const_open (regular_integrand_joint c ht he hx hr hX) isOpen_univ

end

lemma mul_secant (t e x r X) :
    r • m.secant t e x r X = m.affine t e x - m.affine t e (x - r • X) := by
  have hu := regular_integrand c (.const t) (.const e) (.const x) (.const r) (.const X) .id
  have hf := regular_affine c (.const t) (.const e) .id
  have h := intervalIntegral_dirDerivWithin_segment hf.ni hf.diff (x := x) (v := (-r) • X) (by simp)
  rw [Motion.secant, ← neg_inj, ← neg_smul,
    neg_sub, ← intervalIntegral_smul (hu.ni.mono (subset_univ _))]
  simpa only [Matrix.mulVec_neg, Matrix.mulVec_smul, ← jacobianWithin_mulVec, jac_affine c,
    neg_smul, smul_neg, smul_smul, sub_eq_add_neg] using h

lemma secant_lower (hs : Stretch a m t k) (h : (x, r, X) ∈ a.rays) :
    Real.exp (k - a.α) ≤ ‖m.secant t 0 x r X‖ := by
  have aux {r} (h : (x, r, X) ∈ a.rays) (hr : r ≠ 0) :
      Real.exp (k - a.α) ≤ ‖m.secant t 0 x r X‖ := by
    have hn := hs.normal _ h.1 _ (Aperture.ray_source h)
    rw [Aperture.ray_normal_gap h, ← affine_zero, ← affine_zero,
      ← mul_secant c, norm_smul, mul_comm] at hn
    exact le_of_mul_le_mul_left hn (norm_pos_iff.mpr hr)
  rcases eq_or_ne r 0 with rfl | hr
  · have hc := regular_secant c (.const t) (.const 0) (.const x) .id (.const X)
    refine ge_of_tendsto (((hc.regAt univ_mem).diff.continuousAt.norm.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    have he : ∀ᶠ r in 𝓝 (0 : 𝓡), (x, r, X) ∈ a.rays :=
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
        (a.isOpen_rays.mem_nhds h)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h' hr
    exact aux h' hr
  · exact aux h hr

lemma secant_ne (ht : t ∈ m.I) (h : (x, r, X) ∈ a.rays) :
    m.secant t 0 x r X ≠ 0 := by
  obtain ⟨_, hs⟩ := c.stretch t ht
  exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (secant_lower c hs h))

/-! ## Desingularization -/

private lemma blown_family :
    Family (fun z : 𝓡 × (AsymptoticVector3 × 𝓡 × AsymptoticVector3) × 𝓡 =>
      m.blown z.2.2 z.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2)
      (a.rays ×ˢ m.I) := by
  have hp : Regular (fun z : 𝓡 × (AsymptoticVector3 × 𝓡 × AsymptoticVector3) × 𝓡 => z) := .id
  have hx := hp.snd.fst.fst
  have hr := hp.snd.fst.snd.fst
  have hX := hp.snd.fst.snd.snd
  exact family_hessian
    (regular_mat c hp.snd.snd hp.fst hx)
    (regular_mat c hp.snd.snd hp.fst (hx.sub (hr.smul hX)))
    (regular_secant c hp.snd.snd hp.fst hx hr hX)
    (fun _ h => secant_ne c h.2 h.1)

lemma reg_B : RegularOn (fun p => m.B p.2 p.1.1 p.1.2.1 p.1.2.2) (a.rays ×ˢ m.I) :=
  (blown_family c).value

lemma reg_dB : RegularOn (fun p => m.dB p.2 p.1.1 p.1.2.1 p.1.2.2) (a.rays ×ˢ m.I) :=
  (blown_family c).variation

lemma blown_pos (t e x) (hr : 0 < r) (X) :
    m.blown t e x r X = r ^ 3 • m.twoPoint t e x (x - r • X) := by
  rw [Motion.blown, Motion.twoPoint, ← mul_secant c, hom_hessian hr, Matrix.mul_smul,
    Matrix.smul_mul, smul_inv_smul₀ (pow_ne_zero _ hr.ne')]

lemma B_pos (t x) (hr : 0 < r) (X) :
    m.B t x r X = r ^ 3 • m.K t x (x - r • X) :=
  blown_pos c t 0 x hr X

lemma dB_pos (hr : 0 < r) (ht : t ∈ m.I) (h : (x, r, X) ∈ a.rays) :
    m.dB t x r X = r ^ 3 • m.dK t x (x - r • X) := by
  simp only [Motion.dB, Motion.dK, blown_pos c _ _ _ hr]
  exact (reg_two c ht (Aperture.ray_pairs h hr.ne')).cdr.dirDerivWithin_const_smul _ _

omit c in
private lemma blown_zero (hn : (m.mat t e x).det ≠ 0) (X) :
    m.blown t e x 0 X = (m.mat t e x).det ^ 2 • K₀ (m.mat t e x) X := by
  rw [Motion.blown, secant_zero, zero_smul, sub_zero, adj_of_det_ne hn, K₀_eq hn,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, sq]

lemma B_zero (ht : t ∈ m.I) (hx : x ∈ a.domain) (X) :
    m.B t x 0 X = K₀ (m.A t x) X := by
  have hn : (m.mat t 0 x).det ≠ 0 := by rw [mat_zero]; exact det_ne c ht hx
  rw [Motion.B, blown_zero hn, mat_zero, c.det _ ht _ hx, one_pow, one_smul]

/-- Variation at the front face: differentiating with a tangent deformation
annihilates the density factor (square determinant; see `blown_zero`). -/
lemma dB_zero (ht : t ∈ m.I) (hx : x ∈ a.domain) (hX : X ≠ 0) :
    m.dB t x 0 X = dK₀ (m.A t x) (m.dA t x) X := by
  have hm : HasRegularDerivAlongAt 0 1 (fun e => m.mat t e x) (m.dA t x) := by
    unfold Motion.mat
    jets
    simp
  have hd : HasRegularDerivAlongAt 0 1 (fun e => (m.mat t e x).det) 0 := ⟨hm.reg.det, by
    rw [dirDerivWithin_det hm.reg.diff, hm.eqn, mat_zero, Matrix.trace_mul_comm, ← inv_eq c ht hx]
    exact c.tangent _ ht _ hx⟩
  have hn : (m.mat t 0 x).det ≠ 0 := by rw [mat_zero]; exact det_ne c ht hx
  have he : (fun e => m.blown t e x 0 X) =ᶠ[𝓝 0]
      fun e => (m.mat t e x).det ^ 2 • K₀ (m.mat t e x) X :=
    (hd.reg.diff.continuousAt.eventually_ne hn).mono fun _ h => blown_zero h _
  have hk := hm.after (fun A => K₀ A X) (reg_left_K₀ hn hX)
  refine (dirDerivWithin_congr_near he 1).trans (((hd.pow 2).smul hk).eqn.trans ?_)
  simp [mat_zero, c.det _ ht _ hx, dK₀]

end Controls
end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
