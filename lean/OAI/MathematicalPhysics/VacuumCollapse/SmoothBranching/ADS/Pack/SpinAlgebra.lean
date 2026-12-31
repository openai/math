module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIGeometryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterRot

/-!
# Spinor algebra over the zoom field

* `spIP`, `spdet`: the two basic invariants.
* `spC`: complex scalar multiplication on a spinor, respecting the
  complex structure of `asSpin`.
* `spMat`: matrix action. Determinant, adjoint, antipode.
* `erg`: norm squared divided by four.
* `spin`: rotation action.
* `spSigma`: Pauli algebra.
* Quaternion columns: `qa`, `qb`, `ofCol`.
* `dir`: the direction associated to a spinor, with the Hopf and
  energy/projector identities.
* `spinOne`, `pol`: polarization identities.
* `tw_decomp`: ray coordinates (and an extra coordinate `twOut` for
  the charge on general twistors).
* `spinGen_bdir`: relation between the impact vector and angular momentum.
* Algebra of the inter-leg rotation moment. `twXY_isotropic`: for fixed
  horizontal Z the four linear observables Poisson commute.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin Matrix
open scoped ComplexConjugate

variable [Zoom]

/-- Hermitian product on spinors. -/
def spIP (z w : Sp) : KC := star (asSpin z) ⬝ᵥ asSpin w

/-- Complex scalar multiplication. -/
def spC (a : KC) (z : Sp) : Sp := asReal (a • asSpin z)

/-! ## Complex structure -/

@[simp] theorem asSpin_spC (a : KC) (z : Sp) : asSpin (spC a z) = a • asSpin z :=
  asSpin_asReal _

@[simp] theorem spC_zero (a : KC) : spC a 0 = 0 := asSpin_injective (by simp)
@[simp] theorem spC_add (a : KC) (z w : Sp) : spC a (z + w) = spC a z + spC a w :=
  asSpin_injective (by simp)
@[simp] theorem spC_neg (a : KC) (z : Sp) : spC a (-z) = -spC a z := asSpin_injective (by simp)
theorem spC_smul (a : KC) (t : K) (z : Sp) : spC a (t • z) = t • spC a z :=
  asSpin_injective (by simp only [asSpin_smul, asSpin_spC]; exact smul_comm ..)

@[simp] theorem zero_spC (z : Sp) : spC 0 z = 0 := asSpin_injective (by simp)
@[simp] theorem one_spC (z : Sp) : spC 1 z = z := asSpin_injective (by simp)
@[simp] theorem neg_spC (a : KC) (z : Sp) : spC (-a) z = -spC a z := asSpin_injective (by simp)
theorem add_spC (a b : KC) (z : Sp) : spC (a + b) z = spC a z + spC b z :=
  asSpin_injective (by simp [add_smul])
theorem mul_spC (a b : KC) (z : Sp) : spC (a * b) z = spC a (spC b z) :=
  asSpin_injective (by simp [mul_smul])

theorem ofK_spC (t : K) (z : Sp) : spC t z = t • z := by
  apply asSpin_injective
  rw [asSpin_spC, asSpin_smul]
  exact funext fun i => (KC.smul_def ..).symm

theorem phase_eq_spC (θ : K) (z : Sp) : phase θ z = spC (KC.phase θ) z := rfl

/-! ## Hermitian product -/

theorem spIP_re (z w : Sp) : (spIP z w).re = z ⬝ᵥ w := by
  simp only [spIP, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Pi.star_apply,
    KC.add_re, KC.mul_re]
  simp [asSpin]
  ring

theorem conj_spIP (z w : Sp) : conj (spIP z w) = spIP w z := (star_dotProduct ..).symm

theorem spIP_self (z : Sp) : spIP z z = ↑(z ⬝ᵥ z) := by
  refine KC.ext (by rw [spIP_re, KC.ofK_re]) ?_
  have := congrArg KC.im (conj_spIP z z)
  rw [KC.conj_im] at this
  rw [KC.ofK_im]
  exact neg_eq_self.mp this

@[simp] theorem spIP_zero_right (z : Sp) : spIP z 0 = 0 := by simp [spIP]
@[simp] theorem spIP_zero_left (w : Sp) : spIP 0 w = 0 := by simp [spIP]
@[simp] theorem spIP_add_right (z w v : Sp) : spIP z (w + v) = spIP z w + spIP z v := by
  rw [spIP, asSpin_add, dotProduct_add]; rfl

theorem spIP_spC_left (a : KC) (z w : Sp) : spIP (spC a z) w = conj a * spIP z w := by
  rw [spIP, asSpin_spC, star_smul, smul_dotProduct]
  rfl

theorem spIP_spC_right (z : Sp) (a : KC) (w : Sp) : spIP z (spC a w) = a * spIP z w := by
  rw [spIP, asSpin_spC, dotProduct_smul]; rfl

@[simp] theorem spIP_add_left (z w v : Sp) : spIP (z + w) v = spIP z v + spIP w v := by
  rw [spIP, asSpin_add, star_add, add_dotProduct]; rfl
@[simp] theorem spIP_neg_right (z w : Sp) : spIP z (-w) = -spIP z w := by simp [spIP]
@[simp] theorem spIP_neg_left (z w : Sp) : spIP (-z) w = -spIP z w := by simp [spIP]

theorem spIP_smul_left (t : K) (z w : Sp) : spIP (t • z) w = ↑t * spIP z w := by
  rw [← ofK_spC, spIP_spC_left, KC.conj_ofK]
theorem spIP_smul_right (z : Sp) (t : K) (w : Sp) : spIP z (t • w) = ↑t * spIP z w := by
  rw [← ofK_spC, spIP_spC_right]

theorem pairZ_spIP (z w : Sp) : pairZ z w = (spIP z w).re := by
  rw [spIP_re]; simp only [dotProduct, pairZ_pi, pairZ_k]

theorem spIP_left_ext {z w : Sp} (h : ∀ v, spIP z v = spIP w v) : z = w :=
  pairZ_left_ext fun v => by rw [pairZ_spIP, pairZ_spIP, h v]

theorem kOrth_spC {a : KC} (ha : a.abs = 1) : KOrth (spC a) :=
  fun z w => by
    rw [pairZ_spIP, pairZ_spIP, spIP_spC_right, spIP_spC_left, ← mul_assoc, KC.mul_conj,
        ← KC.sq_abs, ha]; simp

/-! ## Antipode and determinant -/

theorem spIP_antip (z w : Sp) : spIP (antip z) (antip w) = spIP w z := by
  simp [spIP, dotProduct, Fin.sum_univ_two]
  ring

theorem spdet_eq (z w : Sp) : spdet z w = -spIP (antip z) w := by
  simp [spIP, dotProduct, Fin.sum_univ_two, spdet]; ring

theorem spdet_swap (z w : Sp) : spdet z w = -spdet w z := by unfold spdet; ring

theorem antip_spC (a : KC) (z : Sp) : antip (spC a z) = spC (conj a) (antip z) :=
  asSpin_injective (by funext i; fin_cases i <;> simp)

private theorem antip_kOrth : KOrth antip :=
  fun z w => by rw [pairZ_spIP, pairZ_comm z w, pairZ_spIP, spIP_antip]

theorem spdet_expansion (z w : Sp) :
    spC (spIP z w) z - spC (spdet z w) (antip z) = (z ⬝ᵥ z) • w := by
  rw [← ofK_spC, ← spIP_self, sub_eq_add_neg]
  apply asSpin_injective
  funext i
  fin_cases i <;> simp [spIP, spdet, dotProduct, Fin.sum_univ_two] <;> ring

theorem spdet_add_left (z w v : Sp) : spdet (z+w) v = spdet z v + spdet w v := by
  simp only [spdet, asSpin_add, Pi.add_apply]; ring

theorem spdet_add_right (z w v : Sp) : spdet z (w+v) = spdet z w + spdet z v := by
  simp only [spdet, asSpin_add, Pi.add_apply]; ring

theorem spdet_spC_left (a : KC) (z w : Sp) : spdet (spC a z) w = a * spdet z w := by
  simp only [spdet, asSpin_spC, Pi.smul_apply, smul_eq_mul]; ring

theorem spdet_spC_right (z : Sp) (a : KC) (w : Sp) : spdet z (spC a w) = a * spdet z w := by
  rw [spdet_swap, spdet_spC_left, spdet_swap w, mul_neg, neg_neg]

theorem spdet_smul_left (t : K) (z w : Sp) : spdet (t • z) w = ↑t * spdet z w := by
  rw [← ofK_spC, spdet_spC_left]
theorem spdet_smul_right (z : Sp) (t : K) (w : Sp) : spdet z (t • w) = ↑t * spdet z w := by
  rw [← ofK_spC, spdet_spC_right]

@[simp] theorem spdet_self (z : Sp) : spdet z z = 0 := by unfold spdet; ring

/-! ## Energy -/

theorem erg_eq (z : Sp) : erg z = pairZ z z / 4 := by rw [erg, pairZ_spIP, spIP_re]

theorem erg_nonneg (z : Sp) : 0 ≤ erg z := by
  rw [erg_eq]; exact div_nonneg (pairZ_self_nonneg z) (by norm_num)

theorem erg_eq_zero {z : Sp} : erg z = 0 ↔ z = 0 := by
  rw [erg_eq, div_eq_zero_iff, pairZ_self_eq_zero]
  simp

theorem erg_pos {z : Sp} : 0 < erg z ↔ z ≠ 0 := (erg_nonneg z).lt_iff_ne'.trans (not_congr erg_eq_zero)

theorem KOrth.erg {f : Sp → Sp} (hf : KOrth f) (z : Sp) : erg (f z) = erg z := by
  rw [erg_eq, erg_eq, hf]

theorem erg_antip (z : Sp) : erg (antip z) = erg z := antip_kOrth.erg _

theorem erg_phase (θ : K) (z : Sp) : erg (phase θ z) = erg z :=
  (kOrth_spC (KC.abs_phase θ)).erg _

private theorem low_four : Low 0 (4 : K) := by
  rw [← map_ofNat K.real 4]
  exact (ExactPrice.real (by norm_num)).low

theorem price_erg {p : ℝ} {z : Sp} : Price (2*p) (erg z) ↔ Price p z := by
  rw [two_mul, erg_eq, ← price_pairZ_self (x := z)]
  constructor
  · intro h
    simpa only [add_zero, div_mul_cancel₀ _ (by norm_num : (4 : K) ≠ 0)]
      using h.mul (.ofNat 4)
  · intro h; simpa only [sub_zero] using h.div low_four

theorem low_erg {p : ℝ} {z : Sp} : Low (2*p) (erg z) ↔ Low p z := by
  rw [two_mul, erg_eq, ← low_pairZ_self (x := z)]
  constructor
  · intro h
    simpa only [add_zero, div_mul_cancel₀ _ (by norm_num : (4 : K) ≠ 0)]
      using h.mul low_four
  · intro h; simpa only [sub_zero] using h.div (.ofNat 4) (by norm_num)

/-! ## Matrices -/

@[simp] theorem asSpin_spMat (m : CMat 2) (z : Sp) :
    asSpin (spMat m z) = m *ᵥ asSpin z := asSpin_asReal _

@[simp] theorem spMat_add (m : CMat 2) (z w : Sp) :
    spMat m (z + w) = spMat m z + spMat m w := asSpin_injective (by simp [mulVec_add])
@[simp] theorem spMat_zero (m : CMat 2) : spMat m 0 = 0 := asSpin_injective (by simp)
@[simp] theorem spMat_neg (m : CMat 2) (z : Sp) : spMat m (-z) = -spMat m z :=
  asSpin_injective (by simp [mulVec_neg])

theorem spMat_spC (m : CMat 2) (a : KC) (z : Sp) :
    spMat m (spC a z) = spC a (spMat m z) :=
  asSpin_injective (by simp [mulVec_smul])
theorem spMat_smul (m : CMat 2) (t : K) (z : Sp) :
    spMat m (t • z) = t • spMat m z :=
  asSpin_injective (by simp [mulVec_smul])

@[simp] theorem one_spMat (z : Sp) : spMat 1 z = z := asSpin_injective (by simp)
theorem add_spMat (m n : CMat 2) (z : Sp) : spMat (m+n) z = spMat m z + spMat n z :=
  asSpin_injective (by simp [add_mulVec])
theorem smul_spMat (a : KC) (m : CMat 2) (z : Sp) :
    spMat (a • m) z = spC a (spMat m z) :=
  asSpin_injective (by simp [smul_mulVec])
theorem mul_spMat (m n : CMat 2) (z : Sp) : spMat (m*n) z = spMat m (spMat n z) :=
  asSpin_injective (by simp)

theorem spdet_spMat (m : CMat 2) (z w : Sp) :
    spdet (spMat m z) (spMat m w) = m.det * spdet z w := by
  simp only [spdet, asSpin_spMat, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

theorem adj_spMat (m : CMat 2) (z w : Sp) :
    spIP (spMat m z) w = spIP z (spMat mᴴ w) := by
  rw [spIP, asSpin_spMat, star_mulVec, ← dotProduct_mulVec, spIP, asSpin_spMat]

theorem adj_pairZ_spMat (m : CMat 2) (z w : Sp) :
    pairZ (spMat m z) w = pairZ z (spMat mᴴ w) := by
  rw [pairZ_spIP, pairZ_spIP, adj_spMat]

def spMatEquiv {m : CMat 2} (hm : m.det ≠ 0) : Sp ≃ₗ[K] Sp where
  toFun := spMat m
  invFun := spMat (m⁻¹)
  left_inv z := by rw [← mul_spMat, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm), one_spMat]
  right_inv z := by rw [← mul_spMat, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm), one_spMat]
  map_add' := spMat_add m
  map_smul' := spMat_smul m

@[simp] theorem spMatEquiv_apply {m : CMat 2} (hm : m.det ≠ 0) (z : Sp) :
    spMatEquiv hm z = spMat m z := rfl

@[simp] theorem spMatEquiv_symm_apply {m : CMat 2} (hm : m.det ≠ 0) (z : Sp) :
    (spMatEquiv hm).symm z = spMat (m⁻¹) z := rfl

theorem adj_antip_spMat (m : CMat 2) (z : Sp) :
    spMat mᴴ (antip (spMat m z)) = spC (conj m.det) (antip z) := by
  apply spIP_left_ext
  intro w
  rw [adj_spMat, conjTranspose_conjTranspose, spIP_spC_left, starRingEnd_self_apply]
  have := spdet_spMat m z w
  rwa [spdet_eq, spdet_eq z, mul_neg, neg_inj] at this

theorem kAdj_spMatEquiv {m : CMat 2} (hm : m.det ≠ 0) (z : Sp) :
    kAdj (spMatEquiv hm) z = spMat mᴴ z :=
  pairZ_right_ext fun w => by rw [pairZ_kAdj_right, spMatEquiv_apply, adj_pairZ_spMat]

theorem abs_det_spMatEquiv {m : CMat 2} (hm : m.det ≠ 0) (h : m.det.abs = 1) :
    |LinearMap.det (spMatEquiv hm).toLinearMap| = 1 := by
  let E := spMatEquiv hm
  let D := antip_kOrth.equiv
  let L := (kAdj E).toLinearMap.comp (D.toLinearMap.comp E.toLinearMap)
  have eqn : (L : Sp → Sp) = spC (conj m.det) ∘ antip := by
    funext z
    change kAdj (spMatEquiv hm) (antip (spMat m z)) = spC (conj m.det) (antip z)
    rw [kAdj_spMatEquiv, adj_antip_spMat]
  have u : KOrth L :=
    eqn.symm ▸ (kOrth_spC (show (conj m.det).abs = 1 by simpa)).comp antip_kOrth
  have e : |LinearMap.det D.toLinearMap| = 1 := KOrth.abs_det antip_kOrth
  have := u.abs_det
  change |LinearMap.det E.toLinearMap| = 1
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, one_pow]
  simpa only [L, LinearMap.det_comp, abs_mul, e, one_mul, det_kAdj, sq] using this

theorem antip_spMat {m : CMat 2} (h : m.det = 1) (z : Sp) :
    antip (spMat m z) = spMat (m⁻¹)ᴴ (antip z) := by
  calc
    _ = spMat (m⁻¹)ᴴ (spMat mᴴ (antip (spMat m z))) := by
      have u : IsUnit m.det := h.symm ▸ isUnit_one
      rw [← mul_spMat, ← conjTranspose_mul, mul_nonsing_inv _ u, conjTranspose_one, one_spMat]
    _ = _ := by rw [adj_antip_spMat, h, map_one, one_spC]

/-! ## Pauli algebra

Here and in the quaternion algebra below, we reuse the real spinor
identities via the `Reads` dictionary.
-/

open Ultra

private theorem readsAdj {n : ℕ} {a : CMat n} {A : Hy (CM n)}
    (h : Reads a A) : Reads aᴴ Aᴴ :=
  fun i j => ((h.apply j).apply i).conj

theorem psigma_mul (u v : Fin 3 → K) :
    psigma u * psigma v = ((u ⬝ᵥ v : K) : KC) • 1 + KC.I • psigma (cross3 u v) :=
  let a := Reads.rep u
  let b := Reads.rep v
  (a.psigma.mul b.psigma).eq
    (.add ((a.kdot b).ofK.smul .one) (.smul .I (a.cross3 b).psigma))
    (.of_forall (Spin.psigma_mul ..))

theorem psigma_add (u v : Fin 3 → K) :
    psigma (u+v) = psigma u + psigma v :=
  let a := Reads.rep u
  let b := Reads.rep v
  (a.add b).psigma.eq (a.psigma.add b.psigma) (.of_forall (Spin.psigma_add ..))

theorem psigma_smul (t : K) (v : Fin 3 → K) :
    psigma (t • v) = (t : KC) • psigma v :=
  let a := Reads.rep t
  let b := Reads.rep v
  (a.smul b).psigma.eq (a.ofK.smul b.psigma) (.of_forall (Spin.psigma_smul ..))

theorem psigma_conjTranspose (v : Fin 3 → K) : (psigma v)ᴴ = psigma v :=
  let h := (Reads.rep v).psigma
  (readsAdj h).eq h (.of_forall (Spin.psigma_conjTranspose ..))

theorem spSigma_eq (v : Fin 3 → K) : spSigma v = spMat (psigma v) := rfl

theorem adj_spSigma (v : Fin 3 → K) (z w : Sp) :
    spIP (spSigma v z) w = spIP z (spSigma v w) := by
  rw [spSigma_eq, adj_spMat, psigma_conjTranspose]

theorem spSigma_symm (v : Fin 3 → K) (z w : Sp) :
    spSigma v z ⬝ᵥ w = z ⬝ᵥ spSigma v w := by
  rw [← spIP_re, ← spIP_re, adj_spSigma]

theorem spSigma_mul (u v : Fin 3 → K) (z : Sp) :
    spSigma u (spSigma v z) = (u ⬝ᵥ v) • z + spC KC.I (spSigma (cross3 u v) z) := by
  rw [spSigma_eq, spSigma_eq, ← mul_spMat, psigma_mul, add_spMat, smul_spMat,
    one_spMat, ofK_spC, smul_spMat, spSigma_eq]

theorem add_spSigma (u v : Fin 3 → K) (z : Sp) :
    spSigma (u+v) z = spSigma u z + spSigma v z := by
  simp only [spSigma_eq, psigma_add, add_spMat]

theorem smul_spSigma (t : K) (u : Fin 3 → K) (z : Sp) :
    spSigma (t • u) z = t • spSigma u z := by
  simp only [spSigma_eq, psigma_smul, smul_spMat, ofK_spC]

theorem spSigma_spC (u : Fin 3 → K) (a : KC) (z : Sp) :
    spSigma u (spC a z) = spC a (spSigma u z) := spMat_spC _ _ _

theorem spinGen_eq (u : Fin 3 → K) (z : Sp) :
    spinGen u z = spC (-KC.I / 2) (spSigma u z) := rfl

/-! ## Quaternion algebra -/

theorem qmat_kmul (p q : Sp) : qmat (kmulQ p q) = qmat p * qmat q :=
  let a := Reads.rep p
  let b := Reads.rep q
  (a.mulQ b).qmat.eq (a.qmat.mul b.qmat) (.of_forall (Spin.qmat_mulQ ..))

theorem qmat_mul (r s : KS3) : qmat (r*s).1 = qmat r.1 * qmat s.1 := qmat_kmul ..

theorem qmat_one : qmat (1 : KS3).1 = 1 :=
  Reads.oneQ.qmat.eq .one (.of_forall Spin.qmat_oneQ)

theorem qmat_inv (r : KS3) : qmat (r⁻¹).1 = (qmat r.1)ᴴ :=
  let a := Reads.rep r.1
  a.conjQ.qmat.eq (readsAdj a.qmat) (.of_forall (Spin.qmat_conjQ ..))

theorem psigma_rotate (r : KS3) (v : Fin 3 → K) :
    psigma (r.rotate *ᵥ v) = qmat r.1 * psigma v * (qmat r.1)ᴴ :=
  let a := Reads.rep r
  let b := Reads.rep v
  let h := a.ksph_val.qmat
  (a.rotate_mulVec b).psigma.eq ((h.mul b.psigma).mul (readsAdj h))
    (.of_forall (Spin.psigma_rotate ..))

private theorem readsDet {a : CMat 2} {A : Hy (CM 2)} (h : Reads a A) :
    Reads a.det A.det := by
  simp only [det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem det_qmat (p : Sp) : (qmat p).det = ↑(p ⬝ᵥ p : K) :=
  let a := Reads.rep p
  (readsDet a.qmat).eq (a.kdot a).ofK (.of_forall (Spin.det_qmat ..))

theorem det_qmat_one (r : KS3) : (qmat r.1).det = 1 := by rw [det_qmat, r.2]; simp

theorem spin_eq (r : KS3) : spin r = spMat (qmat r.1) := rfl

@[simp] theorem spin_one (z : Sp) : spin 1 z = z := by rw [spin_eq, qmat_one, one_spMat]
theorem spin_mul (r s : KS3) (z : Sp) : spin (r*s) z = spin r (spin s z) := by
  simp only [spin_eq, qmat_mul, mul_spMat]

@[simp] theorem spin_inv_spin (r : KS3) (z : Sp) : spin (r⁻¹) (spin r z) = z := by
  rw [← spin_mul, inv_mul_cancel, spin_one]
@[simp] theorem spin_spin_inv (r : KS3) (z : Sp) : spin r (spin (r⁻¹) z) = z := by
  rw [← spin_mul, mul_inv_cancel, spin_one]

theorem spdet_spin (r : KS3) (z w : Sp) :
    spdet (spin r z) (spin r w) = spdet z w := by
  rw [spin_eq, spdet_spMat, det_qmat_one, one_mul]

theorem spIP_spin (r : KS3) (z w : Sp) : spIP (spin r z) (spin r w) = spIP z w := by
  rw [spin_eq, adj_spMat, ← qmat_inv, ← spin_eq, ← spin_eq, spin_inv_spin]

theorem kOrth_spin (r : KS3) : KOrth (spin r) :=
  fun z w => by rw [pairZ_spIP, spIP_spin, ← pairZ_spIP]

theorem erg_spin (r : KS3) (z : Sp) : erg (spin r z) = erg z := (kOrth_spin r).erg _

theorem spin_antip (r : KS3) (z : Sp) : spin r (antip z) = antip (spin r z) := by
  have h := adj_antip_spMat (qmat r.1) z
  rw [det_qmat_one, map_one, one_spC, ← qmat_inv, ← spin_eq, ← spin_eq] at h
  rw [← h, spin_spin_inv]

theorem spin_spC (r : KS3) (a : KC) (z : Sp) : spin r (spC a z) = spC a (spin r z) :=
  spMat_spC _ _ _

theorem spin_phase (r : KS3) (θ : K) (z : Sp) : spin r (phase θ z) = phase θ (spin r z) :=
  spin_spC _ _ _

theorem spin_spSigma (r : KS3) (v : Fin 3 → K) (z : Sp) :
    spin r (spSigma v z) = spSigma (r.rotate *ᵥ v) (spin r z) := by
  symm
  rw [spSigma_eq, psigma_rotate, ← qmat_inv, mul_spMat, ← spin_eq, spin_inv_spin, mul_spMat]
  rfl

theorem spin_spinGen (r : KS3) (v : Fin 3 → K) (z : Sp) :
    spin r (spinGen v z) = spinGen (r.rotate *ᵥ v) (spin r z) := by
  rw [spinGen_eq, spin_spC, spin_spSigma, spinGen_eq]

/-! ## The first column identifies SU(2) with unit spinors -/

/-- First entry of the quaternion matrix. -/
def qa (q : Sp) : KC := KC.mk (q 3) (-q 0)

/-- Second entry in the first column. -/
def qb (q : Sp) : KC := KC.mk (q 2) (-q 1)

def ofCol (a b : KC) : Sp := arr4 (-a.im) (-b.im) b.re a.re

theorem qmat_eq (q : Sp) :
    qmat q = mat2 (qa q) (-conj (qb q)) (qb q) (conj (qa q)) := by
  let h := Reads.rep q
  have ha : Reads (qa q) _ := (h 3).mk (h 0).neg
  have hb : Reads (qb q) _ := (h 2).mk (h 1).neg
  apply h.qmat.eq (.spinMat ha hb.conj.neg hb ha.conj)
  refine .of_forall ?_
  intro
  rw [Spin.qmat_eq]
  congr 1 <;> apply Complex.ext <;>
    simp only [Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg] <;> rfl

@[simp] theorem qa_ofCol (a b : KC) : qa (ofCol a b) = a := by simp [qa, ofCol]
@[simp] theorem qb_ofCol (a b : KC) : qb (ofCol a b) = b := by simp [qb, ofCol]
@[simp] theorem ofCol_qa_qb (q : Sp) : ofCol (qa q) (qb q) = q := by
  funext i; fin_cases i <;> simp [qa, qb, ofCol]

theorem qa_mul (r s : KS3) :
    qa (r*s).1 = qa r.1 * qa s.1 - conj (qb r.1) * qb s.1 := by
  have h := congrArg (fun m => m 0 0) (qmat_mul r s)
  simpa [qmat_eq, mat2, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using h

theorem qb_mul (r s : KS3) :
    qb (r*s).1 = qb r.1 * qa s.1 + conj (qa r.1) * qb s.1 := by
  have h := congrArg (fun m => m 1 0) (qmat_mul r s)
  simpa [qmat_eq, mat2, Matrix.mul_apply, Fin.sum_univ_two] using h

theorem qa_inv (r : KS3) : qa (r⁻¹).1 = conj (qa r.1) := by
  have h := congrArg (fun m => m 0 0) (qmat_inv r)
  simpa [qmat_eq, mat2] using h

theorem qb_inv (r : KS3) : qb (r⁻¹).1 = -qb r.1 := by
  have h := congrArg (fun m => m 1 0) (qmat_inv r)
  simpa [qmat_eq, mat2] using h

theorem dot_ofCol (a b : KC) : ofCol a b ⬝ᵥ ofCol a b = a.normSq + b.normSq := by
  simp [ofCol, dotProduct, Fin.sum_univ_four, KC.normSq_apply]
  ring

theorem qa_qb (r : KS3) : (qa r.1).normSq + (qb r.1).normSq = 1 := by
  rw [← dot_ofCol, ofCol_qa_qb, r.2]

def qCol (q : Sp) : Sp := asReal (arr2 (qa q) (qb q))
def qFrame (z : Sp) : Sp := ofCol (asSpin z 0) (asSpin z 1)

@[simp] theorem qFrame_qCol (q : Sp) : qFrame (qCol q) = q := by
  simp [qFrame, qCol]
@[simp] theorem qCol_qFrame (z : Sp) : qCol (qFrame z) = z :=
  asSpin_injective (by funext i; fin_cases i <;> simp [qFrame, qCol])

theorem kOrth_qCol : KOrth qCol := by
  intro p q
  simp only [pairZ_spIP, spIP_re, dotProduct, Fin.sum_univ_four]
  simp [qCol, asReal, qa, qb]
  ring

theorem kOrth_qFrame : KOrth qFrame := by
  intro p q; rw [← kOrth_qCol, qCol_qFrame, qCol_qFrame]

def spNorth : Sp := Pi.single 0 1

theorem spin_spNorth (r : KS3) : spin r spNorth = qCol r.1 := by
  apply asSpin_injective
  funext i
  rw [spin_eq, asSpin_spMat, qmat_eq, qCol, asSpin_asReal]
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two, mat2, spNorth, asSpin,
      show KC.mk 0 0 = 0 by ext <;> simp, show KC.mk 1 0 = 1 by ext <;> simp]

theorem dot_spNorth : spNorth ⬝ᵥ spNorth = 1 := by simp [spNorth]

/-- Quaternion carrying the reference spinor to a given unit spinor. -/
def spFrame (z : KS3) : KS3 :=
  ⟨qFrame z.1, by
    have h := kOrth_qFrame z.1 z.1
    simpa only [pairZ_spIP, spIP_re, z.2] using h⟩

theorem spin_spFrame (z : KS3) : spin (spFrame z) spNorth = z.1 := by
  rw [spin_spNorth]
  exact qCol_qFrame z.1

theorem spin_qCol (r s : KS3) : spin r (qCol s.1) = qCol (r*s).1 := by
  rw [← spin_spNorth, ← spin_mul, spin_spNorth]

/-! ## Direction -/

theorem exists_KC_phase {a : KC} (ha : a.abs = 1) : ∃ θ, KC.phase θ = a := by
  have hm : Moderate (Complex.arg (rep a)) :=
    (Moderate.const Real.pi).of_bound
      (.of_abs_le (.of_forall ((Complex.abs_arg_le_pi _).trans (le_abs_self _))))
  have h := Reads.rep a
  have := (h.norm.ofK.mul hm.reads.phase).eq h (.of_forall (Complex.norm_mul_exp_arg_mul_I _))
  rw [ha, KC.ofK_one, one_mul] at this
  exact ⟨_, this⟩

private theorem readsCDot {n : ℕ} {a b : CVec n} {A B : Hy (CV n)}
    (ha : Reads a A) (hb : Reads b B) :
    Reads (a ⬝ᵥ b) (A ⬝ᵥ B) :=
  .sum (fun i _ => (ha.apply i).mul (hb.apply i))

private theorem readsStar {n : ℕ} {a : CVec n} {A : Hy (CV n)}
    (ha : Reads a A) : Reads (star a) (star A) :=
  fun i => (ha.apply i).conj

theorem nullVec_time (z : Sp) : nullVec (asSpin z) 0 = 2 * erg z := by
  have s := (Reads.rep z).asSpin
  have t : 2 * (nullVec (asSpin z) 0 : KC) = spIP z z :=
    ((Reads.ofNat 2).mul (s.nullVec.apply 0).ofK).eq (readsCDot (readsStar s) s)
      (.of_forall (Spin.nullVec_time _))
  have : 2 * nullVec (asSpin z) 0 = z ⬝ᵥ z :=
    KC.ofK_injective (by rw [KC.ofK_mul, KC.ofK_ofNat, t, spIP_self])
  unfold erg
  linarith

theorem nullVec_space (z : Sp) :
    space (nullVec (asSpin z)) = (2 * erg z) • (dir z).1 := by
  have h : 2 * erg z = krad (space (nullVec (asSpin z))) := by
    apply (sq_eq_sq₀ (mul_nonneg zero_le_two (erg_nonneg _)) (krad_nonneg _)).mp
    rw [krad_sq, ← nullVec_time]
    have s := (Reads.rep z).asSpin.nullVec
    exact ((s.apply 0).pow 2).eq (s.space.kdot s.space) (.of_forall (Spin.nullVec_null _))
  rw [h, dir, KSph.krad_smul_toSph]

theorem spIP_spSigma (v : Fin 3 → K) (z : Sp) :
    spIP z (spSigma v z) = ↑((4 * erg z) * (v ⬝ᵥ (dir z).1) : K) := by
  have raw (x : Sp) :
      star (asSpin z) ⬝ᵥ (KSpin.dual x *ᵥ asSpin z) =
        ↑(2 * (-x 0 * nullVec (asSpin z) 0 + space x ⬝ᵥ space (nullVec (asSpin z))) : K) :=
    let hx := Reads.rep x
    let h := (Reads.rep z).asSpin
    (readsCDot (readsStar h) (hx.spinDual.mulVec h)).eq
      ((Reads.ofNat 2).mul (((hx 0).neg.mul (h.nullVec 0)).add
        (hx.space.kdot h.nullVec.space))).ofK (.of_forall (Spin.dot_dual_mulVec ..))
  specialize raw (vecT 0 v)
  rw [KSpin.dual, vecT_zero, KC.ofK_zero, neg_zero, zero_smul, zero_add,
      neg_zero, zero_mul, zero_add, space_vecT, nullVec_space, dotProduct_smul, smul_eq_mul] at raw
  rw [spIP, spSigma_eq, asSpin_spMat, raw]
  congr 1
  ring

theorem spSigma_quad (v : Fin 3 → K) (z : Sp) :
    z ⬝ᵥ spSigma v z = 4 * erg z * (v ⬝ᵥ (dir z).1) := by rw [← spIP_re, spIP_spSigma, KC.ofK_re]

theorem spSigma_dot (u v : Fin 3 → K) (z : Sp) :
    spSigma u z ⬝ᵥ spSigma v z = 4 * erg z * (u ⬝ᵥ v) := by
  rw [← spIP_re, adj_spSigma, spSigma_mul, spIP_add_right,
      spIP_smul_right, spIP_self, spIP_spC_right, spIP_spSigma]
  simp only [KC.add_re, KC.mul_re, KC.ofK_re, KC.ofK_im, KC.I_re, KC.I_im]
  unfold erg
  ring

theorem spSigma_dir (z : Sp) : spSigma (dir z).1 z = z := by
  rw [← sub_eq_zero, ← pairZ_self_eq_zero, pairZ_spIP, spIP_re, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, dotProduct_comm _ z, spSigma_quad, spSigma_dot, (dir z).2]
  unfold erg
  ring

theorem sp_projector (z w : Sp) :
    spC (spIP z w) z = (2 * erg z) • (w + spSigma (dir z).1 w) := by
  have raw : KSpin.slash (nullVec (asSpin z)) = vecMulVec (asSpin z) (star (asSpin z)) :=
    let h := (Reads.rep z).asSpin
    h.nullVec.spinSlash.eq (show Reads _ (vecMulVec (Spin.asSpin (rep z))
        (star (Spin.asSpin (rep z)))) from fun i j => (h i).mul ((h j).conj))
      (.of_forall (Spin.slash_nullVec ..))
  rw [KSpin.slash, nullVec_time, nullVec_space, psigma_smul, ← smul_add] at raw
  calc
    _ = spMat (vecMulVec (asSpin z) (star (asSpin z))) w := by
      apply asSpin_injective
      rw [asSpin_spC, asSpin_spMat, vecMulVec_mulVec, op_smul_eq_smul]
      rfl
    _ = _ := by rw [← raw, smul_spMat, ofK_spC, add_spMat, one_spMat]; rfl

theorem normSq_spIP (z w : Sp) :
    (spIP z w).normSq = 8 * erg z * erg w * (1 + (dir z).1 ⬝ᵥ (dir w).1) := by
  apply KC.ofK_injective
  rw [← KC.mul_conj, conj_spIP, ← spIP_spC_right, sp_projector, spIP_smul_right,
      spIP_add_right, spIP_self, spIP_spSigma]
  rw [← KC.ofK_add, ← KC.ofK_mul]
  congr 1
  unfold erg; ring

theorem eq_dir_of_spSigma {z : Sp} (hz : z ≠ 0) {n : KS2} (h : spSigma n.1 z = z) :
    n = dir z := by
  ext i : 2
  let v : Fin 3 → K := Pi.single i 1
  have m := spSigma_dot n.1 v z
  rw [h, spSigma_quad] at m
  have e := mul_left_cancel₀ (mul_ne_zero (by norm_num) (erg_pos.mpr hz).ne') m.symm
  simpa [v] using e

theorem dir_spin (r : KS3) {z : Sp} (hz : z ≠ 0) :
    dir (spin r z) = KS2.rotate r (dir z) := by
  have h : spin r z ≠ 0 := erg_pos.mp (by rw [erg_spin]; exact erg_pos.mpr hz)
  symm
  apply eq_dir_of_spSigma h
  change spSigma (r.rotate *ᵥ (dir z).1) _ = _
  rw [← spin_spSigma, spSigma_dir]

theorem dir_spC {a : KC} (ha : a ≠ 0) (z : Sp) : dir (spC a z) = dir z := by
  by_cases h : spC a z = 0
  · have hz : z = 0 := by
      have := congrArg (spC a⁻¹) h
      rwa [← mul_spC, inv_mul_cancel₀ ha, one_spC, spC_zero] at this
    rw [h, hz]
  · exact (eq_dir_of_spSigma h (by rw [spSigma_spC, spSigma_dir])).symm

theorem dir_smul {a : K} (ha : a ≠ 0) (z : Sp) : dir (a • z) = dir z := by
  rw [← ofK_spC]; exact dir_spC (by simpa) _

theorem dir_phase (θ : K) (z : Sp) : dir (phase θ z) = dir z := dir_spC (by simp) _

theorem spIP_antip_self (z : Sp) : spIP (antip z) z = 0 := by
  have h := spdet_self z
  rwa [spdet_eq, neg_eq_zero] at h

theorem neg_spSigma (v : Fin 3 → K) (z : Sp) : spSigma (-v) z = -spSigma v z := by
  simpa using smul_spSigma (-1) v z

theorem dir_antip {z : Sp} (hz : z ≠ 0) : dir (antip z) = -dir z := by
  have he := erg_pos.mpr hz
  have ha : antip z ≠ 0 := erg_pos.mp (by rwa [erg_antip])
  symm
  apply eq_dir_of_spSigma ha
  change spSigma (-(dir z).1) _ = _
  have h := (sp_projector z (antip z)).symm
  rw [← conj_spIP, spIP_antip_self, map_zero, zero_spC] at h
  rw [neg_spSigma, eq_comm, ← add_eq_zero_iff_eq_neg]
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero he.ne')

theorem normSq_spdet (z w : Sp) :
    (spdet z w).normSq = 8 * erg z * erg w * (1 - (dir z).1 ⬝ᵥ (dir w).1) := by
  rw [spdet_eq, KC.normSq_neg, normSq_spIP, erg_antip]
  by_cases h : z = 0
  · rw [erg_eq_zero.mpr h, mul_zero, zero_mul, zero_mul, zero_mul]
  · rw [dir_antip h, sub_eq_add_neg, ← neg_dotProduct]
    rfl

theorem exists_sp_phase {z w : Sp} (he : erg z = erg w) (hn : dir z = dir w) :
    ∃ θ : K, phase θ z = w := by
  by_cases h : erg z = 0
  · exact ⟨0, by rw [phase_zero, erg_eq_zero.mp h, erg_eq_zero.mp (he.symm.trans h)]⟩
  have e4 : 0 < 4 * erg z := mul_pos (by norm_num) ((erg_nonneg z).lt_of_ne' h)
  let a := spIP z w / (↑(4 * erg z) : KC)
  have ha : a.abs = 1 := by
    unfold a
    rw [KC.abs_div, KC.abs_ofK, abs_of_pos e4, div_eq_one_iff_eq e4.ne']
    apply (sq_eq_sq₀ (KC.abs_nonneg _) e4.le).mp
    rw [KC.sq_abs, normSq_spIP, ← he, hn, (dir w).2]
    ring
  obtain ⟨θ,hθ⟩ := exists_KC_phase ha
  refine ⟨θ, (smul_right_inj e4.ne').mp ?_⟩
  have ha' : (↑(4 * erg z) : KC) * a = spIP z w :=
    mul_div_cancel₀ _ (by simpa using e4.ne')
  rw [phase_eq_spC, hθ, ← ofK_spC, ← mul_spC, ha', sp_projector, hn, spSigma_dir]
  rw [← two_smul K w, smul_smul]; congr 1; ring

/-! ## Polarization -/

private theorem readsOne {z : CVec 2} {Z : Hy (CV 2)} (h : Reads z Z) :
    Reads (spinOne z) (Spin.spinOne Z) := fun i => h.spinOne i

private theorem readsRot {r : KS3} {R : Hy S3} (h : Reads r R) :
    Reads (r.rotate.map KC.ofK) (Spin.rot3 R) :=
  fun i j => (h.rotate_entry i j).ofK

theorem spinOne_qmat (r : KS3) (z : CVec 2) :
    spinOne (qmat r.1 *ᵥ z) = r.rotate.map KC.ofK *ᵥ spinOne z :=
  let a := Reads.rep r
  let b := Reads.rep z
  (readsOne (a.ksph_val.qmat.mulVec b)).eq
    ((readsRot a).mulVec (readsOne b)) (.of_forall (Spin.spinOne_qmat ..))

theorem spinOne_smul (a : KC) (z : CVec 2) :
    spinOne (a • z) = a ^ 2 • spinOne z :=
  let h := Reads.rep a
  let g := Reads.rep z
  (readsOne (h.smul g)).eq ((h.pow 2).smul (readsOne g))
    (.of_forall (Spin.spinOne_smul ..))

theorem spinOne_null (z : CVec 2) : spinOne z ⬝ᵥ spinOne z = 0 :=
  let h := readsOne (.rep z)
  (readsCDot h h).eq .zero (.of_forall (Spin.spinOne_null ..))

theorem spinOne_eq (z : CVec 2) :
    spinOne z = arr3 (-2 * z 0 * z 1) (z 0 ^ 2 - z 1 ^ 2)
      (KC.I * (z 0 ^ 2 + z 1 ^ 2)) := by
  have h := Reads.rep z
  refine (readsOne h).eq ?_ (.of_forall (Spin.spinOne_eq ..))
  intro i
  fin_cases i
  · exact (((Reads.ofNat 2).neg).mul (h 0)).mul (h 1)
  · exact ((h 0).pow 2).sub ((h 1).pow 2)
  · exact Reads.I.mul (((h 0).pow 2).add ((h 1).pow 2))

theorem spinOne_antip (z : Sp) (i : Fin 3) :
    spinOne (asSpin (antip z)) i = -conj (spinOne (asSpin z) i) := by
  fin_cases i <;> simp [spinOne_eq, map_ofNat] <;> ring

theorem spinOne_dir (z : Sp) :
    (fun i => ((dir z).1 i : KC)) ⬝ᵥ spinOne (asSpin z) = 0 := by
  by_cases hz : z = 0
  · rw [hz, asSpin_zero, show spinOne 0 = 0 from
      funext fun i => show 0 ⬝ᵥ _ = _ by rw [zero_dotProduct]; rfl, dotProduct_zero]
  have h : (fun i => KC.ofK (space (nullVec (asSpin z)) i)) ⬝ᵥ spinOne (asSpin z) = 0 :=
    let s := (Reads.rep z).asSpin
    (readsCDot (fun i => (s.nullVec.space i).ofK) (readsOne s)).eq .zero
      (.of_forall (Spin.spinOne_transverse ..))
  rw [nullVec_space] at h
  have v : ∀ a : K, ∀ b : Fin 3 → K, (fun i => KC.ofK ((a • b) i)) =
      (a : KC) • fun i => KC.ofK (b i) :=
    fun _ _ => funext fun i => KC.ofK_mul ..
  rw [v, smul_dotProduct, smul_eq_mul, mul_eq_zero] at h
  exact h.resolve_left (fun e => mul_ne_zero two_ne_zero (erg_pos.mpr hz).ne' (by simpa using e))

theorem pol_smul (a : KC) (z : CVec 2) :
    pol (a • z) = a ^ 4 • pol z :=
  let h := Reads.rep a
  let g := Reads.rep z
  (h.smul g).pol.eq ((h.pow 4).smul g.pol) (.of_forall (Spin.pol_smul ..))

theorem pol_qmat (r : KS3) (z : CVec 2) :
    pol (qmat r.1 *ᵥ z) = r.rotate.map KC.ofK * pol z * (r.rotate.map KC.ofK)ᵀ := by
  let a := Reads.rep r
  let b := Reads.rep z
  have h := readsRot a
  have t : Reads (r.rotate.map KC.ofK)ᵀ (Spin.rot3 (rep r))ᵀ := fun i j => h j i
  exact (a.ksph_val.qmat.mulVec b).pol.eq ((h.mul b.pol).mul t)
    (.of_forall (Spin.pol_qmat ..))

theorem pol_antip (z : Sp) (i j : Fin 3) :
    pol (asSpin (antip z)) i j = conj (pol (asSpin z) i j) := by
  simp only [pol, of_apply, spinOne_antip, neg_mul_neg, map_mul]

theorem trace_pol_pol (z w : CVec 2) :
    ((pol z)ᴴ * pol w).trace = 4 * (star z ⬝ᵥ w)^4 := by
  let a := Reads.rep z
  let b := Reads.rep w
  have h := (readsAdj a.pol).mul b.pol
  have t : Reads ((pol z)ᴴ * pol w).trace
      ((Spin.pol (rep z))ᴴ * Spin.pol (rep w)).trace :=
    .sum (fun i _ => h i i)
  exact t.eq ((Reads.ofNat 4).mul ((readsCDot (readsStar a) b).pow 4))
    (.of_forall (Spin.trace_pol_pol ..))

/-! ## Twistor coordinates -/

/-- Imaginary counterpart of `twTime`.
Zero for horizontal twistors. -/
def twOut (Z : Zond) : K := (spIP Z.1 Z.2).im / (2 * erg Z.1)

theorem twTime_pair (z w : Sp) : twTime (z,w) = (z ⬝ᵥ w) / (2 * erg z) := by
  simp only [twTime, tdir, smul_dotProduct, smul_eq_mul, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem spC_I_dot (z w : Sp) : spC KC.I z ⬝ᵥ w = (spIP z w).im := by
  rw [← spIP_re, spIP_spC_left]; simp

/-- Given spinor `z`, assemble its momentum. -/
private def makeMom (z : Sp) (h : K) (v : Fin 3 → K) : Sp :=
  (1/2 : K) • (spSigma v z + h • spC KC.I z)

private theorem make_ip (z : Sp) (h : K) (v : Fin 3 → K) :
    spIP z (makeMom z h v) =
      (2 * (erg z : KC)) * (↑(v ⬝ᵥ (dir z).1 : K) + (h : KC) * KC.I) := by
  rw [makeMom, spIP_smul_right, spIP_add_right, spIP_spSigma, spIP_smul_right,
      spIP_spC_right, spIP_self]
  unfold erg
  simp only [KC.ofK_mul, KC.ofK_div, KC.ofK_ofNat, KC.ofK_one]
  ring

private theorem make_dot (z : Sp) (h : K) (v u : Fin 3 → K) :
    spSigma u z ⬝ᵥ makeMom z h v = 2 * erg z * (u ⬝ᵥ v) := by
  rw [makeMom, dotProduct_smul, dotProduct_add, spSigma_dot, dotProduct_smul,
      dotProduct_comm _ (spC _ _), spC_I_dot, spIP_spSigma, KC.ofK_im, smul_zero, add_zero,
      smul_eq_mul]
  ring

private theorem make_time {z : Sp} (hz : z ≠ 0) (h : K) (v : Fin 3 → K) :
    twTime (z,makeMom z h v) = v ⬝ᵥ (dir z).1 := by
  rw [twTime_pair, ← spIP_re, make_ip,
      div_eq_iff (mul_ne_zero two_ne_zero (erg_pos.mpr hz).ne')]
  simp
  ring

private theorem make_out {z : Sp} (hz : z ≠ 0) (h : K) (v : Fin 3 → K) :
    twOut (z,makeMom z h v) = h := by
  simp only [twOut]
  rw [make_ip, div_eq_iff (mul_ne_zero two_ne_zero (erg_pos.mpr hz).ne')]
  simp
  ring

private theorem make_impact {z : Sp} (hz : z ≠ 0) (h : K) (v : Fin 3 → K) :
    twImpact (z,makeMom z h v) = v - (v ⬝ᵥ (dir z).1) • (dir z).1 := by
  funext i
  simp only [twImpact, bdir, Pi.sub_apply, Pi.smul_apply]
  rw [smul_dotProduct, make_dot, sub_dotProduct, single_dotProduct, smul_dotProduct,
      dotProduct_comm _ v, div_eq_iff (erg_pos.mpr hz).ne']
  simp only [smul_eq_mul]
  ring

private theorem make_surj {z : Sp} (hz : z ≠ 0) (w : Sp) :
    ∃ h v, makeMom z h v = w := by
  let f : Sp →ₗ[K] Sp :=
    { toFun x := makeMom z (x 0) (space x)
      map_add' x y := by
        change (1/2 : K) • (spSigma (space x + space y) z + (x 0 + y 0) • _) = _
        rw [add_spSigma, add_smul, add_add_add_comm, smul_add]
        rfl
      map_smul' t x := by
        change (1/2 : K) • (spSigma (t • space x) z + (t * x 0) • _) = _
        rw [smul_spSigma, mul_smul, ← smul_add, smul_comm]
        rfl }
  let g (w : Sp) := vecT (twOut (z,w)) (twImpact (z,w) + twTime (z,w) • (dir z).1)
  have h : Function.LeftInverse g f := by
    intro x
    change g (makeMom _ _ _) = x
    unfold g
    rw [make_out hz, make_impact hz, make_time hz, sub_add_cancel, vecT_space]
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective h.injective w
  exact ⟨_, _, hx⟩

theorem twImpact_tangent (Z : Zond) : twImpact Z ⬝ᵥ (dir Z.1).1 = 0 := by
  rcases Z with ⟨z,w⟩
  by_cases hz : z = 0
  · have : twImpact (z,w) = 0 := by funext; simp [twImpact, erg_eq_zero.mpr hz]
    rw [this, zero_dotProduct]
  · obtain ⟨h,v,rfl⟩ := make_surj hz w
    rw [make_impact hz, sub_dotProduct, smul_dotProduct, (dir z).2, smul_eq_mul, mul_one, sub_self]

/-- Coordinate decomposition of a twistor based at a nonzero spinor. -/
theorem tw_decomp (Z : Zond) (hz : Z.1 ≠ 0) :
    Z.2 = (1/2 : K) • (twTime Z • Z.1 + spSigma (twImpact Z) Z.1 +
      twOut Z • spC KC.I Z.1) := by
  rcases Z with ⟨z,w⟩
  change z ≠ 0 at hz
  obtain ⟨h,v,rfl⟩ := make_surj hz w
  rw [make_time hz, make_impact hz, make_out hz, sub_eq_add_neg, add_spSigma, neg_spSigma,
      smul_spSigma, spSigma_dir, add_comm (spSigma v z), ← add_assoc, add_neg_cancel, zero_add]
  rfl

theorem twAim_recover {Z : Zond} (hz : Z.1 ≠ 0) (hh : twHorizontal Z) :
    twAim Z.1 (twTime Z) (twImpact Z) = Z := by
  refine Prod.ext rfl ?_
  have : twOut Z = 0 := div_eq_zero_iff.mpr (.inl hh)
  have h := tw_decomp Z hz
  rw [this, zero_smul, add_zero] at h
  exact h.symm

private theorem twAim_eq (z : Sp) (t : K) (b : Fin 3 → K) :
    twAim z t b = (z,makeMom z 0 (t • (dir z).1 + b)) := by
  rw [makeMom, zero_smul, add_zero, add_spSigma, smul_spSigma, spSigma_dir]; rfl

theorem twHorizontal_twAim (z : Sp) (t : K) (b : Fin 3 → K) :
    twHorizontal (twAim z t b) := by
  rw [twAim_eq]
  change (spIP z _).im = 0
  rw [make_ip]
  simp

theorem twTime_twAim {z : Sp} (hz : z ≠ 0) (t : K)
    {b : Fin 3 → K} (hb : b ⬝ᵥ (dir z).1 = 0) :
    twTime (twAim z t b) = t := by
  rw [twAim_eq, make_time hz, add_dotProduct, hb, add_zero, smul_dotProduct, (dir z).2,
    smul_eq_mul, mul_one]

theorem twImpact_twAim {z : Sp} (hz : z ≠ 0) (t : K)
    {b : Fin 3 → K} (hb : b ⬝ᵥ (dir z).1 = 0) :
    twImpact (twAim z t b) = b := by
  rw [twAim_eq, make_impact hz, add_dotProduct, hb, add_zero, smul_dotProduct, (dir z).2,
    smul_eq_mul, mul_one, add_comm _ b, add_sub_cancel_right]

/-- Impact vector from infinitesimal rotation around `n × v`. -/
theorem spinGen_cross_eq (z : Sp) (v : Fin 3 → K) :
    spinGen (cross3 (dir z).1 v) z =
      (1/2 : K) • spSigma (v - (v ⬝ᵥ (dir z).1) • (dir z).1) z := by
  have swap : cross3 (dir z).1 v = -cross3 v (dir z).1 :=
    let a := Reads.rep (dir z).1
    let b := Reads.rep v
    (a.cross3 b).eq (b.cross3 a).neg (.of_forall (cross3_swap ..))
  have h := spSigma_mul v (dir z).1 z
  rw [spSigma_dir] at h
  rw [spinGen_eq, swap, neg_spSigma, spC_neg, sub_eq_add_neg, add_spSigma, neg_spSigma,
    smul_spSigma, spSigma_dir, h]
  let w := (v ⬝ᵥ (dir z).1) • z
  let y := spSigma (cross3 v (dir z).1) z
  change -spC (-KC.I/2) y = (1/2 : K) • (w + spC KC.I y + -w)
  rw [add_comm w, add_assoc, add_neg_cancel, add_zero, ← ofK_spC, ← mul_spC, ← neg_spC]
  simp only [KC.ofK_div, KC.ofK_one, KC.ofK_ofNat]
  congr 1
  ring

theorem spinGen_bdir (z : Sp) (v : Fin 3 → K) :
    spinGen (cross3 (dir z).1 v) z = ∑ i, v i • bdir i z := by
  rw [spinGen_cross_eq]
  let B : (Fin 3 → K) →ₗ[K] Sp :=
    { toFun u := (1/2 : K) • spSigma u z
      map_add' u v := by rw [add_spSigma, smul_add]
      map_smul' t u := by rw [smul_spSigma, smul_comm]; rfl }
  let n := (dir z).1
  have h : v - (v ⬝ᵥ n) • n = ∑ i, v i • (Pi.single i 1 - n i • n) := by
    simp only [smul_sub, ← Pi.single_smul, smul_eq_mul, mul_one, smul_smul]
    rw [Finset.sum_sub_distrib, Finset.univ_sum_single v, ← Finset.sum_smul]
    rfl
  change B (v - (v ⬝ᵥ n) • n) = ∑ i, v i • B (Pi.single i 1 - n i • n)
  simp only [h, map_sum, map_smul]

/-! ## Moment algebra -/

def twC (a : KC) (Z : Zond) : Zond := (spC a Z.1, spC a Z.2)

theorem twX_eq (Z W : Zond) :
    twX Z W = (spIP Z.1 W.2 - spIP Z.2 W.1) / 2 := rfl

theorem twY_eq (Z W : Zond) : twY Z W = twX (twFlip Z) W := by
  have h (z : Sp) : star (asSpin (KSpin.flip z)) = asSpin z := by funext i; simp
  simp only [twFlip, twX, twY, h]

theorem psPair_twX (Z W : Zond) : psPair Z W = 2 * (twX Z W).re := by
  have h : twX Z W = (1/2 : K) • (spIP Z.1 W.2 - spIP Z.2 W.1) := by
    rw [twX_eq, KC.smul_def, KC.ofK_div, KC.ofK_one, KC.ofK_ofNat]
    ring
  rw [psPair, pairZ_spIP, pairZ_spIP, h, KC.smul_re, KC.sub_re]
  ring

theorem twX_swap (Z W : Zond) : twX Z W = -conj (twX W Z) := by
  simp only [twX_eq, map_div₀, map_ofNat, map_sub, conj_spIP]
  ring

theorem twY_swap (Z W : Zond) : twY Z W = -twY W Z := by
  unfold twY
  rw [dotProduct_comm _ (asSpin Z.2), dotProduct_comm _ (asSpin Z.1)]
  ring

@[simp] theorem twY_self (Z : Zond) : twY Z Z = 0 := neg_eq_self.mp (twY_swap Z Z).symm

theorem twX_twC_right (Z : Zond) (a : KC) (W : Zond) : twX Z (twC a W) = a * twX Z W := by
  simp only [twX_eq, twC, spIP_spC_right]; ring
theorem twX_twC_left (a : KC) (Z W : Zond) : twX (twC a Z) W = conj a * twX Z W := by
  simp only [twX_eq, twC, spIP_spC_left]; ring
theorem twY_twC_right (Z : Zond) (a : KC) (W : Zond) : twY Z (twC a W) = a * twY Z W := by
  simp only [twY_eq, twX_twC_right]
theorem twY_twC_left (a : KC) (Z W : Zond) : twY (twC a Z) W = a * twY Z W := by
  rw [twY_swap, twY_twC_right, twY_swap W, mul_neg, neg_neg]

theorem twX_add_right (Z W V : Zond) : twX Z (W + V) = twX Z W + twX Z V := by
  simp only [twX_eq, Prod.fst_add, Prod.snd_add, spIP_add_right]; ring
theorem twY_add_right (Z W V : Zond) : twY Z (W + V) = twY Z W + twY Z V := by
  simp only [twY_eq, twX_add_right]

theorem twX_twFlip_right (Z W : Zond) : twX Z (twFlip W) = conj (twY Z W) := by
  rw [twX_swap, ← twY_eq, twY_swap W, map_neg, neg_neg]
theorem twY_twFlip_right (Z W : Zond) : twY Z (twFlip W) = conj (twX Z W) := by
  have : twFlip (twFlip W) = W := by simp [twFlip]
  rw [twY_swap, twY_eq, this, twX_swap W, neg_neg]

theorem twHorizontal_iff_twX {Z : Zond} : twHorizontal Z ↔ twX Z Z = 0 := by
  change (spIP Z.1 Z.2).im = 0 ↔ _
  rw [twX_eq, div_eq_zero_iff, or_iff_left (by norm_num), sub_eq_zero, ← conj_spIP Z.1 Z.2]
  constructor
  · intro h; exact KC.ext (KC.conj_re _).symm (by rw [KC.conj_im, h, neg_zero])
  · intro h; exact neg_eq_self.mp (by rw [← KC.conj_im, ← h])

theorem twXY_isotropic {Z : Zond} (hz : twHorizontal Z) {r : KC × KC} {V : Zond}
    (h : ∀ W, psPair V W = pairZ r (twX Z W, twY Z W)) :
    twX Z V = 0 ∧ twY Z V = 0 := by
  have e : V + V = twC r.1 Z + twC r.2 (twFlip Z) := by
    apply psPair_left_ext
    intro W
    rw [psPair_add_left, h, psPair_add_left, psPair_twX, psPair_twX, twX_twC_left,
      twX_twC_left, ← twY_eq, ← kip_kc, ← kip_kc, kip_re, kip_re]
    simp only [pairZ_prod]
    ring
  have h₀ := twHorizontal_iff_twX.mp hz
  constructor
  · apply neg_eq_self.mp
    rw [neg_eq_iff_add_eq_zero, ← twX_add_right, e, twX_add_right, twX_twC_right, twX_twC_right,
      h₀, twX_twFlip_right, twY_self, map_zero, mul_zero, mul_zero, add_zero]
  · apply neg_eq_self.mp
    rw [neg_eq_iff_add_eq_zero, ← twY_add_right, e, twY_add_right, twY_twC_right, twY_twC_right,
      twY_self, twY_twFlip_right, h₀, map_zero, mul_zero, mul_zero, add_zero]

theorem twPhase_eq (θ : K) (Z : Zond) : twPhase θ Z = twC (KC.phase θ) Z := rfl
theorem twC_ofK (a : K) (Z : Zond) : twC a Z = a • Z := by
  rw [twC, ofK_spC, ofK_spC]
  rfl

theorem KSympl.twX_eq {f : Zond → Zond} (hf : KSympl f)
    (hp : ∀ θ Z, f (twPhase θ Z) = twPhase θ (f Z)) (Z W : Zond) :
    twX (f Z) (f W) = twX Z W := by
  have hr (V : Zond) : (twX (f Z) (f V)).re = (twX Z V).re :=
    mul_left_cancel₀ two_ne_zero (by rw [← psPair_twX, ← psPair_twX, hf])
  refine KC.ext (hr _) ?_
  have := hr (twPhase (K.pi/2) W)
  rw [hp, twPhase_eq, twPhase_eq, KC.phase_pi_div_two, twX_twC_right, twX_twC_right] at this
  simpa using this

theorem twX_twSpin (r : KS3) (Z W : Zond) :
    twX (twSpin r Z) (twSpin r W) = twX Z W := by
  simp only [twX_eq, twSpin, spIP_spin]

theorem kSympl_twSpin (r : KS3) : KSympl (twSpin r) :=
  fun Z W => by rw [psPair_twX, psPair_twX, twX_twSpin]

theorem kOrth_twSpin (r : KS3) : KOrth (twSpin r) :=
  fun Z W => by simp only [twSpin, pairZ_prod, kOrth_spin r _ _]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
