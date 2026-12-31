module

public import OAI.NumberTheory.Langlands.Arch.Spherical.Levi
public import OAI.NumberTheory.Langlands.HilbRepOps
import OAI.NumberTheory.Langlands.HilbRep.TensorOps
import OAI.NumberTheory.Langlands.BlockSize

/-!
# Twisting cost bound

The worst product of determinant powers on blocks is bounded
by diagonal weight to the maximum absolute exponent. To see
this, split into a contraction and an inverse contraction.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MGL _root_.MeasureTheory Blocks HilbRep
open scoped InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}
variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

private lemma op_product (g h : MGL n K)
    (hg : opSize g.val ≤ 1) (hh : opSize h.val ≤ 1) :
    opSize (g*h).val ≤ 1 :=
  (opSize_mul_le ..).trans ((mul_le_of_le_one_left (opSize_nonneg _) hg).trans hh)

omit [LocalFld K] in
private lemma op_k (k : maxK n K) : opSize k.val.val ≤ 1 :=
  (opSize_le_groupSize _).trans (groupSize_of_mem_maxK k.property).le

private lemma block_det (p : s.lower K) (hp : opSize p.val.val ≤ 1) (i : ι) :
    detNorm (s.lowerProj p i) ≤ 1 := by
  change uvol (det (s.lowerProj p i)) ≤ _
  rw [uvol_eq_modulus, coe_modulus]
  apply pow_le_one₀ (norm_nonneg _)
  refine (det_le_opSize _).trans (pow_le_one₀ (opSize_nonneg _) ?_)
  exact (opSize_submatrix_le _ (s.coord_injective i) (s.coord_injective i)).trans hp

private lemma diagonal (a : Fin n → Kˣ) :
    detNorm (diag a) = ∏ i, uvol (a i) := by
  change uvol (det (diag a)) = _
  rw [← map_prod]
  congr 1
  apply Units.ext
  simp

private lemma split_unit (a : Kˣ) :
    ∃ x y : Kˣ, a = x * y⁻¹ ∧ ‖(x : K)‖ ≤ 1 ∧ ‖(y : K)‖ ≤ 1 ∧
      max (uvol a) (uvol a)⁻¹ = (uvol x)⁻¹ * (uvol y)⁻¹ := by
  rcases le_total ‖(a : K)‖ 1 with le|ge
  · refine ⟨a,1,by simp,le,by simp,?_⟩
    have l : uvol a ≤ 1 := by
      rw [uvol_eq_modulus,coe_modulus]; exact pow_le_one₀ (norm_nonneg _) le
    rw [max_eq_right (l.trans (one_le_inv₀ (uvol_pos _) |>.mpr l))]
    simp
  · refine ⟨1,a⁻¹,by simp,by simp,by simpa using inv_le_one_of_one_le₀ ge,?_⟩
    have l : 1 ≤ uvol a := by rw [uvol_eq_modulus,coe_modulus]; exact one_le_pow₀ ge
    rw [max_eq_left ((inv_le_one_of_one_le₀ l).trans l)]
    simp

private lemma cut_diag (u l : maxK n K) (x : Fin n → Kˣ) (p : s.lower K)
    (h : u.val * diag x = p.val * l.val) (b : ∀ i, ‖(x i : K)‖ ≤ 1) :
    (∀ i, detNorm (s.lowerProj p i) ≤ 1) ∧
    (∏ i, detNorm (s.lowerProj p i)) = ∏ i, uvol (x i) := by
  constructor
  · apply block_det
    rw [← mul_inv_eq_iff_eq_mul.mpr h]
    exact op_product _ _ (op_product _ _ (op_k u) (opSize_diagonal_le _ zero_le_one b))
      (op_k l⁻¹)
  · have d : detNorm p.val = detNorm (diag x) := by
      simpa [detNorm_of_mem_maxK u.property,detNorm_of_mem_maxK l.property]
        using congrArg detNorm h.symm
    rw [← diagonal, ← d]
    change _ = uvol (det p.val)
    rw [det_lower,map_prod]
    rfl

private lemma scalar_bound {x y z b : ℝ} (xp : 0 < x) (yp : 0 < y)
    (xl : x ≤ 1) (yl : y ≤ 1) (hz : |z| ≤ b) :
    (x * y⁻¹)^z ≤ (x⁻¹ * y⁻¹)^b := by
  rw [Real.mul_rpow xp.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow xp.le, ← Real.rpow_neg xp.le]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge xp xl (abs_le.mp hz).1)
    (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ yp).mpr yl) (abs_le.mp hz).2)
    (by positivity) (by positivity)

lemma twist_cost (u l : maxK n K) (a : Fin n → Kˣ) (p : s.lower K)
    (h : u.val * diag a = p.val * l.val) (z : ι → ℝ) {b : ℝ} (hz : ∀ i, |z i| ≤ b) :
    (∏ i, detNorm (s.lowerProj p i) ^ z i) ≤ diagWeight a ^ b := by
  choose x y e bx by' w using fun i => split_unit (a i)
  obtain ⟨q,k,g⟩ := s.iwasawa_lower (u.val * diag x)
  let r := p⁻¹ * q
  have ey : l.val * diag y = r.val * k.val := by
    dsimp [r]
    rw [mul_assoc, ← g]
    have : a = x * y⁻¹ := funext e
    rw [this, map_mul, map_inv] at h
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h]
    group
  obtain ⟨le,sx⟩ := cut_diag s u k x q g bx
  obtain ⟨le',sy⟩ := cut_diag s l k y r ey by'
  have W : diagWeight a =
      ∏ i, (detNorm (s.lowerProj q i))⁻¹ * (detNorm (s.lowerProj r i))⁻¹ := by
    simp only [diagWeight,w,Finset.prod_mul_distrib,Finset.prod_inv_distrib,sx,sy]
  rw [show p = q * r⁻¹ by simp [r], map_mul,map_inv,W,← Real.finsetProd_rpow]
  · apply Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (detNorm_pos _).le _)
    intro i _
    rw [Pi.mul_apply,Pi.inv_apply,map_mul,map_inv]
    exact scalar_bound (detNorm_pos _) (detNorm_pos _) (le i) (le' i) (hz i)
  · exact fun _ _ => mul_nonneg (inv_nonneg.mpr (detNorm_pos _).le)
      (inv_nonneg.mpr (detNorm_pos _).le)

variable [MeasurableSpace K] [BorelSpace K]

/-- Hypotheses for induction. -/
structure Controlled (b : ℝ) (τ : HilbRep (∀ i, MGL (s.size i) K)) : Prop where
  norm (k) (w : τ) : ‖τ.ρ (inc k) w‖ = ‖w‖
  bound (u l : maxK n K) (a : Fin n → Kˣ) (p : s.lower K)
      (h : u.val * diag a = p.val * l.val) (w v : τ) :
      (∫ z, ‖⟪w,τ.ρ (inc z.1 * s.lowerProj p * (inc z.2)⁻¹) v⟫_ℂ‖ ∂two s.size) ≤
        diagWeight a ^ b * ((∏ i, Xi (s.lowerProj p i)) * (‖w‖^2 + ‖v‖^2))

lemma controlled [IsArch K] [HasArchCell]
    (π : ∀ i, HilbRep (MGL (s.size i) K)) (hu : ∀ i, (π i).Unitary)
    (hr : ∀ i, ShellRegular (localHaar _ K) (π i))
    (χ : ∀ i, MGL (s.size i) K →ₜ* ℂˣ) (z : ι → ℝ) {b : ℝ} (hz : ∀ i, |z i| ≤ b)
    (hχ : ∀ i g, ‖(χ i g : ℂ)‖ = detNorm g ^ z i) :
    Controlled s b (tensor fun i => (π i).twist (χ i)) where
  norm k w := by
    rw [tensor_twist_ρ π, smul_apply, norm_smul, norm_prod,
      unitary_tensor π hu]
    simp [inc_apply,hχ,detNorm_of_mem_maxK (Subtype.property _)]
  bound u l a p h w v := by
    let m := s.lowerProj p
    have factor (k j) :
        ‖⟪w,(tensor fun i => (π i).twist (χ i)).ρ (inc k * m * (inc j)⁻¹) v⟫_ℂ‖ =
        (∏ i, detNorm (m i) ^ z i) * ‖⟪w,(tensor π).ρ (inc k * m * (inc j)⁻¹) v⟫_ℂ‖ := by
      rw [tensor_twist_ρ π, smul_apply, inner_smul_right, norm_mul,norm_prod]
      simp [inc_apply,hχ,detNorm_of_mem_maxK (Subtype.property _)]
    conv_lhs =>
      enter [2,z]
      rw [factor]
    rw [integral_const_mul]
    exact mul_le_mul (twist_cost s u l a p h z hz) (shell_avg m π hr w v)
      (integral_nonneg fun _ => norm_nonneg _) (Real.rpow_nonneg (diagWeight_pos _).le _)

end OAI.NumberTheory.Langlands.Arch.Spherical
