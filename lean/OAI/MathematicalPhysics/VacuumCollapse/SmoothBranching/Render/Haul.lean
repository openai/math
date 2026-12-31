module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Normalized action on contravariant densities

Change of homogeneous chart for stresses, as densities in
the Render cylinder normalization. Includes a wrapper transferring
conservation by the physical law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Haul

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cyl Matrix EAlg
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "T" => Ten ℝ

variable (φ : V 4 → V 4) {x : V 4}

def ratio (x : V 4) : ℝ := rad x ^ 2 / rad (φ x) ^ 2

lemma radPower (hx : x ≠ 0) : rad x ^ 2 ≠ 0 :=
  pow_ne_zero _ (rad_eq_zero.not.mpr hx)

def ply (x : V 4) : T →L[ℝ] T :=
  ratio φ x • mulVecB (weigh (jacmat φ x))

lemma ply_apply (x : V 4) (s : T) :
    ply φ x s = ratio φ x • weigh (jacmat φ x) *ᵥ s := rfl

def haul : Tensor →ₗ[ℝ] Tensor where
  toFun t x := ply φ x (t (φ x))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c _ := funext fun x => map_smul (ply φ x) c _

lemma haul_apply (t : Tensor) (x : V 4) : haul φ t x = ply φ x (t (φ x)) := rfl

structure Chart : Prop where
  at_zero : φ 0 = 0
  map_ne_zero {x : V 4} : x ≠ 0 → φ x ≠ 0
  map_pos_smul {a : ℝ} (ha : 0 < a) (x : V 4) : φ (a • x) = a • φ x
  cd_map {x : V 4} : x ≠ 0 → ContDiffAt ℝ ∞ φ x
  det_map {x : V 4} : x ≠ 0 → (jacmat φ x).det ≠ 0
  jac_map_pos_smul {a : ℝ} (ha : 0 < a) (x : V 4) : jacmat φ (a • x) = jacmat φ x

namespace Chart
open SmoothBranching.Extensions

variable {φ} (R : Chart φ) {g : Tensor}
include R

lemma cd_jac_map (hx : x ≠ 0) : ContDiffAt ℝ ∞ (jacmat φ) x :=
  (R.cd_map hx).jacmat (by simp)

lemma ratio_cd (hx : x ≠ 0) : ContDiffAt ℝ ∞ (ratio φ) x :=
  ((contDiffAt_rad hx).pow _).div
    (((contDiffAt_rad (R.map_ne_zero hx)).comp x (R.cd_map hx)).pow _)
    (radPower (R.map_ne_zero hx))

lemma ratio_css {a : ℝ} (ha : 0 < a) (x : V 4) :
    ratio φ (a • x) = ratio φ x := by
  rw [ratio, ratio, R.map_pos_smul ha, rad_smul, rad_smul, mul_pow, mul_pow, abs_of_pos ha,
    mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]

lemma ply_norm (hx : x ≠ 0) (s : T) :
    ply φ x (rad (φ x) ^ 2 • s) = rad x ^ 2 • (weigh (jacmat φ x) *ᵥ s) := by
  rw [ply_apply, mulVec_smul, smul_smul, ratio, div_mul_cancel₀ _ (radPower (R.map_ne_zero hx))]

lemma haul_cd {k : ℕ} {t : Tensor} (ht : IsCd k t) : IsCd k (haul φ t) where
  at_zero := by rw [haul_apply, R.at_zero, ht.at_zero, _root_.map_zero]
  contDiffAt {x} hx :=
    have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hw := weigh_cd ((R.cd_jac_map hx).of_le hk) (R.det_map hx)
    ((R.ratio_cd hx).of_le hk).smul <|
      hw.matrix_mulVec ((ht.contDiffAt (R.map_ne_zero hx)).fun_comp x ((R.cd_map hx).of_le hk))

lemma haul_scroll (t : Tensor) (p : ℕ) :
    haul φ (scroll p t) = scroll p (haul φ t) := by
  funext x
  have h : 0 < (2 : ℝ) ^ (p : ℤ) := by positivity
  rw [scroll, haul_apply, dilate_apply, dilate_apply, haul_apply, ply_apply, ply_apply,
    R.ratio_css h, R.map_pos_smul h, R.jac_map_pos_smul h]

lemma haul_twist {p : ℕ} {z : Circle} {t : Fin 2 → Tensor} (ht : LoopTwist p z t) :
    LoopTwist p z (fun i => haul φ (t i)) := by
  exact ht.map (haul φ) fun _ => R.haul_scroll _ _

lemma ply_haul (hx : x ≠ 0) {ψ : V 4 → V 4} (he : ψ (φ x) = x)
    (hj : jacmat ψ (φ x) * jacmat φ x = 1) (t : Tensor) :
    ply φ x (haul ψ t (φ x)) = t x := by
  rw [haul_apply, ply_apply, ply_apply, ratio, ratio, he, mulVec_smul, mulVec_mulVec,
    ← weigh_mul, hj, weigh_one, one_mulVec, smul_smul,
    ← inv_div (rad x ^ 2), mul_inv_cancel₀, one_smul]
  exact div_ne_zero (radPower hx) (radPower (R.map_ne_zero hx))

lemma haul_grav [CovarianceAPI]
    {g' : Tensor} (he : g' = fun y => pullMat (jacmat φ y) *ᵥ g (φ y))
    (hg : Good g) (hc : IsCd 2 g) :
    grav g' = haul φ (grav g) := by
  funext x
  rw [haul_apply]
  by_cases hx : x = 0
  · simp [hx, R.at_zero]
  have hy := R.map_ne_zero hx
  rw [grav_physical hx, grav_physical hy, R.ply_norm hx, he,
    ein_pullMat ((R.cd_map hx).of_le (by decide)) (R.det_map hx)
      (hc.contDiffAt hy) (det_ne_of_good hg hy)]

lemma haul_conserved [CovarianceAPI]
    {g' : Tensor} (heq : g' = fun y => pullMat (jacmat φ y) *ᵥ g (φ y))
    (hg : Good g) (hc : IsCd 1 g) {t : Tensor} (ht : IsCd 1 t) (he : divert g t = 0) :
    divert g' (haul φ t) = 0 := by
  -- strip the normalization before applying the physical law
  let s := fun y => (rad y ^ 2)⁻¹ • t y
  have norm (y) : t y = rad y ^ 2 • s y := by
    by_cases hy : y = 0
    · simp [hy, s, ht.at_zero]
    · exact (smul_inv_smul₀ (radPower hy) _).symm
  have haul : haul φ t = fun y => rad y ^ 2 • (weigh (jacmat φ y) *ᵥ s (φ y)) := by
    funext y
    rw [haul_apply, ply_apply, ratio, div_eq_mul_inv, ← smul_smul, ← mulVec_smul]
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have hy := R.map_ne_zero hx
  have hs : ContDiffAt ℝ 1 s (φ x) :=
    (((contDiffAt_rad hy).pow _).inv (radPower hy)).smul (ht.contDiffAt hy)
  have hs' := ((weigh_cd ((R.cd_jac_map hx).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide))
    (R.det_map hx)).matrix_mulVec (hs.fun_comp x ((R.cd_map hx).of_le (by decide))))
  have hd := congrFun he (φ x)
  rw [funext norm, divert_physical hy g (hs.differentiableAt one_ne_zero), Pi.zero_apply,
    smul_eq_zero_iff_right (pow_ne_zero _ (rad_eq_zero.not.mpr hy))] at hd
  rw [haul, divert_physical hx _ (hs'.differentiableAt one_ne_zero), heq,
    dvg_pullMat ((R.cd_map hx).of_le (by decide)) (R.det_map hx) (hc.contDiffAt hy)
      (det_ne_of_good hg hy) hs, hd, mulVec_zero, smul_zero, smul_zero, Pi.zero_apply]

end Chart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Haul
