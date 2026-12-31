module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterFourier

/-!
# Laplacian basis for the spatial Fourier calculus

Provides `RM.PeterAPI`, using area-normalized complex harmonics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3

set_option autoImplicit false

noncomputable section

open MeasureTheory Micro RM
open scoped Real ComplexConjugate

private def w (n : ℕ) : ℝ := Real.sqrt (((n : ℝ)+1)/(2*π^2))

private theorem w_pos (n) : 0 < w n := by unfold w; positivity

private theorem norm_w (n) : (2 * π^2) * (w n * w n) = n+1 := by
  rw [w, Real.mul_self_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]

private theorem hpsi (n i j q) :
    psi ⟨n,i,j⟩ q = (w n : ℂ) * spin n q i j := rfl

private theorem psi_deg (l) : HasDegree (deg l) (psi l) :=
  (spin_deg l.1 l.2.1 l.2.2).smul (w l.1)

private theorem test_psi (n i j) (f : S3 → ℂ) :
    ∫ q, conj (psi ⟨n,i,j⟩ q) * f q ∂area3 =
      (2 * π^2 : ℝ) * ((w n : ℂ) * hat n f i j) := by
  rw [int_area, hat, Matrix.of_apply, ← integral_const_mul]
  simp only [hpsi, map_mul, Complex.conj_ofReal, mul_assoc, Complex.real_smul]

private theorem orth {f : S3 → ℂ} {m} (hf : HasDegree m f) {l} (hne : deg l ≠ m) :
    ∫ q, conj (psi l q) * f q ∂area3 = 0 := by
  rw [int_area, (psi_deg l).conj.orthogonal_mul hf.1
    ((hf.project_of_deg _).trans (ite_eq_right hne)), smul_zero]

private theorem ortho_psi (l r) :
    ∫ q, conj (psi l q) * psi r q ∂area3 = unit r l := by
  by_cases hm : deg l = deg r
  · rcases l with ⟨n,i,j⟩
    rcases r with ⟨m,a,b⟩
    change n = m at hm
    subst m
    have h : hat n (psi ⟨n,a,b⟩) i j =
        (w n : ℂ) * if i = a ∧ j = b then (n+1:ℂ)⁻¹ else 0 := by
      rw [hat, Matrix.of_apply, ← ortho, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun q => mul_left_comm ..)
    rw [test_psi, h, ← mul_assoc (w n : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, norm_w]
    simp [unit, Pi.single_apply, show (n+1 : ℂ) ≠ 0 by exact_mod_cast n.succ_ne_zero]
  · rw [orth (psi_deg r) hm]
    simp [unit, show l ≠ r from fun e => hm (congrArg deg e)]

private theorem complete_psi {f : S3 → ℂ} (hf : MemLp f 2 area3)
    (h : ∀ l, (∫ q, conj (psi l q) * f q ∂area3) = 0) : f =ᵐ[area3] 0 := by
  have hi := hf.integrable (by norm_num)
  rw [area_eq_prob, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at hi
  have hz : f =ᵐ[prob3] 0 := by
    refine complete_ae hi fun n => ?_
    have hn : hat n f = 0 := by
      ext i j : 1
      specialize h ⟨n,i,j⟩
      rw [test_psi, mul_eq_zero, mul_eq_zero] at h
      exact (h.resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))).resolve_left
        (Complex.ofReal_ne_zero.mpr (w_pos n).ne')
    rw [project_eq_synth hi, hn, synth_zero]
  change area3 {q | f q ≠ 0} = 0
  rw [area_eq_prob, Measure.smul_apply, show prob3 {q | f q ≠ 0} = 0 from hz, smul_zero]

private theorem projector (n : ℕ) (q : S3) :
    (∑ ij : Fin (n+1) × Fin (n+1), ‖psi ⟨n, ij⟩ q‖ ^ 2) =
      ((n : ℝ) + 1) ^ 2 / (2 * π ^ 2) := by
  simp only [Fintype.sum_prod_type, hpsi, norm_mul, mul_pow, ← Finset.mul_sum,
    spin_row_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Complex.norm_real, Real.norm_of_nonneg (w_pos n).le, w, Real.sq_sqrt (by positivity)]
  simp; ring

private theorem parity (l) (q) : psi l (-q) = (-1) ^ deg l * psi l q := by
  rw [(psi_deg l).parity, Complex.real_smul]
  simp

private theorem coord_off (i : Fin 4) {l j} (h₁ : deg l ≠ deg j + 1) (h₂ : deg j ≠ deg l + 1) :
    ∫ q, conj (psi l q) * ((q.1 i : ℂ) * psi j q) ∂area3 = 0 := by
  rw [int_area]
  refine smul_eq_zero_of_right _ ?_
  have hi : HasDegree 1 (fun q : S3 => (q.1 i : ℂ)) :=
    (coord_deg i).clm Complex.ofRealCLM
  rcases lt_trichotomy (deg l) (deg j) with h|h|h
  · have g := hi.mul (psi_deg l).conj
    refine Eq.trans ?_ ((psi_deg j).orthogonal_mul g.1 (g.high _ (by omega)))
    refine integral_congr_ae (.of_forall fun q => ?_)
    dsimp only [Pi.mul_apply]
    ring
  · let g q := conj (psi l q) * ((q.1 i : ℂ) * psi j q)
    have a (q) : g (-1 * q) = -g q := by
      rw [antipode_mul, one_mul]
      dsimp only [g]
      rw [parity, parity, h, map_mul, map_pow, map_neg, map_one,
        show (-q).1 i = -(q.1 i) from rfl, Complex.ofReal_neg]
      have : ((-1:ℂ) ^ deg j)^2 = 1 := by rw [pow_right_comm, neg_one_sq, one_pow]
      linear_combination - (conj (psi l q) * ((q.1 i : ℂ) * psi j q)) * this
    have h := int_left (-1) g
    rw [integral_congr_ae (.of_forall a), integral_neg] at h
    exact neg_eq_self.mp h
  · have g := hi.mul (psi_deg j)
    exact (psi_deg l).conj.orthogonal_mul g.1 (g.high _ (by omega))

private theorem conj_psi (l) (q) : conj (psi l q) = sbarSign l * psi (sbarIdx l) q := by
  rcases l with ⟨n,i,j⟩
  rw [hpsi, map_mul, Complex.conj_ofReal, conj_spin, mul_left_comm]
  rfl

private theorem psi_mirror (l) (q) :
    psi l (mirror q) = smirrorSign l * psi (smirrorIdx l) q := by
  rw [mirror, parity, smirrorSign, mul_assoc]
  rcases l with ⟨n,i,j⟩
  rw [hpsi, spin_inv_apply, conj_spin, add_comm j.val, mul_left_comm (w n : ℂ)]
  rfl

public theorem providesRM : RM.PeterAPI where
  psi_cm l := (psi_deg l).cm
  psi_ortho := ortho_psi
  psi_complete := complete_psi
  psi_projector := projector
  psi_lap l q := by
    rw [← Finset.sum_apply, ← lap, (psi_deg l).lap, Pi.smul_apply, Complex.real_smul]
    simp [neg_mul]
  psi_deriv_off i _ _ h := orth ((psi_deg _).Qderiv i) h
  psi_coord_off := coord_off
  conj_psi := conj_psi
  psi_mirror := psi_mirror
  psi_neg := parity

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.S3.providesRM

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3
