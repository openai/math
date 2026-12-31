module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Cuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-! # Angular tensors in spin-two form -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open Kerr (x polar ang)
open SmoothBranching.NP (cyl)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

open Matrix
local notation "vv" => Matrix.vecMulVec

variable {N : V 3} {u : Q}

lemma vv_mulVec (a b v : V 3) : vv a b *ᵥ v = (b ⬝ᵥ v) • a := by
  rw [vecMulVec_mulVec]
  exact funext fun _ => mul_comm ..

lemma screen_mulVec (N v : V 3) : screen N *ᵥ v = v - (N ⬝ᵥ v) • N := by
  rw [screen, sub_mulVec, one_mulVec, vv_mulVec]

lemma screen_null (hN : N ∈ News.sky) : screen N *ᵥ N = 0 := by
  rw [screen_mulVec, rad_eq_one.mp hN, one_smul, sub_self]

lemma screen_transpose (N) : (screen N)ᵀ = screen N := by
  rw [screen, transpose_sub, transpose_one, transpose_vecMulVec]

lemma mul_screen {m : Mat 3 3} (h : m *ᵥ N = 0) : m * screen N = m := by
  rw [screen, mul_sub, mul_one, mul_vecMulVec, h, zero_vecMulVec, sub_zero]

lemma screen_mul {m : Mat 3 3} (h : mᵀ *ᵥ N = 0) : screen N * m = m := by
  apply transpose_injective
  rw [transpose_mul, screen_transpose, mul_screen h]

lemma screen_idem (hN : N ∈ News.sky) : screen N * screen N = screen N :=
  mul_screen (screen_null hN)

lemma screen_basis (hu : u ≠ 0) :
    screen (n u) = vv (eOne u) (eOne u) + vv (eTwo u) (eTwo u) := by
  apply mulVec_injective
  funext v
  rw [screen_mulVec, add_mulVec, vv_mulVec, vv_mulVec, sub_eq_iff_eq_add',
    ← add_assoc, spin_basis hu]

lemma trace_screen (hN : N ∈ News.sky) : (screen N).trace = 2 := by
  rw [screen, trace_sub, trace_one, trace_vecMulVec, rad_eq_one.mp hN, Fintype.card_fin]
  norm_num

/-! ### Extraction -/

section
variable (u) (m m' : Mat 3 3)

lemma pack_add : pack u (m + m') = pack u m + pack u m' := by
  simp only [pack, Matrix.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

lemma pack_smul (c : ℝ) : pack u (c • m) = c • pack u m := by
  simp only [pack, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
    ← Finset.mul_sum, Complex.real_smul]

def packL : Mat 3 3 →L[ℝ] ℂ :=
  let f : Mat 3 3 →ₗ[ℝ] ℂ := ⟨⟨pack u, pack_add u⟩, fun c m => pack_smul u m c⟩
  ⟨f, f.continuous_of_finiteDimensional⟩

lemma pack_sub : pack u (m - m') = pack u m - pack u m' := (packL u).map_sub m m'
lemma pack_zero : pack u 0 = 0 := (packL u).map_zero

end

lemma dyad_sum (u) (a : V 3) : dyad u a = ∑ i, a i * dyad u (Pi.single i 1) := by
  let f : V 3 →ₗ[ℝ] ℂ := ⟨⟨dyad u, dyad_add u⟩, dyad_smul u⟩
  change f a = ∑ i, a i • f (Pi.single i 1)
  simp only [← map_smul, ← map_sum, ← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]

lemma pack_vv (u) (a b : V 3) : pack u (vv a b) = dyad u a * dyad u b := by
  rw [dyad_sum u a, dyad_sum u b, Finset.sum_mul_sum]
  unfold pack
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [vecMulVec_apply, Complex.ofReal_mul, mul_right_comm _ (b j : ℂ), mul_assoc]

lemma pack_project (hu : u ≠ 0) (m : Mat 3 3) :
    pack u (screen (n u) * m * screen (n u)) = pack u m := by
  rw [screen, mul_sub, mul_one, mul_vecMulVec, pack_sub, pack_vv, dyad_n hu,
    mul_zero, sub_zero, sub_mul, one_mul, vecMulVec_mul, pack_sub, pack_vv, dyad_n hu,
    zero_mul, sub_zero]

namespace Tensor

/-- Tangential symmetric matrix, in a real dyad basis. -/
def block (u : Q) (a b c : ℝ) : Mat 3 3 :=
  a • vv (eOne u) (eOne u) + b • vv (eOne u) (eTwo u) +
  (b • vv (eTwo u) (eOne u) + c • vv (eTwo u) (eTwo u))

lemma trace_block (hu : u ≠ 0) (a b c) : (block u a b c).trace = a+c := by
  simp only [block, trace_add, trace_smul, trace_vecMulVec,
    eOne_dot_eOne hu, eTwo_dot_eTwo hu, eOne_dot_eTwo hu, eTwo_dot_eOne hu,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]

lemma tangent_block (hu : u ≠ 0) (a b c) : block u a b c *ᵥ n u = 0 := by
  simp only [block, add_mulVec, smul_mulVec, vv_mulVec,
    eOne_dot_n hu, eTwo_dot_n hu, zero_smul, smul_zero, add_zero]

lemma traceform_block (hu : u ≠ 0) (a) : a • screen (n u) = block u a 0 a := by
  rw [screen_basis hu, smul_add, block, zero_smul, zero_smul, add_zero, zero_add]

lemma project_block (hu : u ≠ 0) {m : Mat 3 3} (hm : m.IsSymm) :
    ∃ a b c, screen (n u) * m * screen (n u) = block u a b c := by
  let f (v w : V 3) := v ⬝ᵥ (m *ᵥ w)
  have fs (v w) : f v w = f w v := by
    unfold f
    rw [dotProduct_mulVec, ← mulVec_transpose, hm.eq, dotProduct_comm]
  have e (v w) : vv v v * m * vv w w = f v w • vv v w := by
    rw [mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  refine ⟨f (eOne u) (eOne u), f (eOne u) (eTwo u), f (eTwo u) (eTwo u), ?_⟩
  rw [screen_basis hu, add_mul, add_mul, mul_add, mul_add,
    e, e, e, e, fs (eTwo u) (eOne u), block]

lemma pack_block (hu : u ≠ 0) (a b c) :
    pack u (block u a b c) = ⟨(a-c)/2,b⟩ := by
  simp only [block, pack_add, pack_smul, Complex.real_smul, pack_vv, dyad_eOne hu,
    dyad_eTwo hu, div_mul_div_comm]
  simp only [← pow_two, spin_sqrt_sq, Complex.I_sq]
  rw [← Complex.re_add_im ⟨(a-c)/2,b⟩]
  change _ = ((↑((a-c)/2) : ℂ) + b * Complex.I)
  push_cast
  ring

lemma dyad_unit (u : Q) (i) :
    dyad u (Pi.single i 1) = (⟨eOne u i, eTwo u i⟩ : ℂ) / (Real.sqrt 2 : ℂ) := by
  rw [dyad, dotProduct_single, dotProduct_single, mul_one, mul_one, mul_comm Complex.I]
  exact congrArg (· / _) (Complex.re_add_im ⟨_,_⟩)

lemma unpack_block (u z) : unpack u z = block u z.re z.im (-z.re) := by
  ext i j
  rw [unpack, of_apply, dyad_unit, dyad_unit, div_mul_div_comm, ← pow_two, spin_sqrt_sq,
    map_div₀, map_ofNat, ← mul_div_assoc]
  rw [Complex.div_ofNat_re, mul_div_cancel₀ _ two_ne_zero]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, block,
    Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

end Tensor

open Tensor

lemma pack_screen (hu : u ≠ 0) : pack u (screen (n u)) = 0 := by
  rw [← one_smul ℝ (screen _), traceform_block hu, pack_block hu, sub_self, zero_div]
  rfl

lemma pack_unpack (hu : u ≠ 0) (z) : pack u (unpack u z) = z := by
  rw [unpack_block, pack_block hu, sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

lemma trace_unpack (hu : u ≠ 0) (z) : (unpack u z).trace = 0 := by
  rw [unpack_block, trace_block hu, add_neg_cancel]

lemma tangent_unpack (hu : u ≠ 0) (z) : unpack u z *ᵥ n u = 0 := by
  rw [unpack_block, tangent_block hu]

lemma symm_unpack (u z) : (unpack u z).IsSymm := by
  ext i j
  rw [transpose_apply, unpack, of_apply, of_apply, mul_comm (dyad ..)]

lemma pack_eq_zero_iff (hu : u ≠ 0) {m : Mat 3 3} (hm : m.IsSymm) (ht : m *ᵥ n u = 0) :
    pack u m = 0 ↔ ∃ a : ℝ, m = a • screen (n u) := by
  constructor
  · intro h
    obtain ⟨a,b,c,he⟩ := project_block hu hm
    have ht' : mᵀ *ᵥ n u = 0 := by rw [hm.eq, ht]
    rw [screen_mul ht', mul_screen ht] at he
    rw [he, pack_block hu] at h
    have hab : (a-c)/2 = 0 := congrArg Complex.re h
    have hb : b = 0 := congrArg Complex.im h
    rw [div_eq_zero_iff, or_iff_left two_ne_zero, sub_eq_zero] at hab
    exact ⟨c, by rw [he, traceform_block hu, hb, hab]⟩
  · rintro ⟨a,rfl⟩
    rw [pack_smul, pack_screen hu, smul_zero]

lemma unpack_add (u z w) : unpack u (z+w) = unpack u z + unpack u w := by
  ext i j
  simp only [unpack, of_apply, Matrix.add_apply, add_mul, Complex.add_re, mul_add]

lemma unpack_zero (u) : unpack u 0 = 0 := by
  ext i j
  simp only [unpack, of_apply, zero_mul, Complex.zero_re, mul_zero, Matrix.zero_apply]

lemma unpack_smul (u z) (a : ℝ) : unpack u (a • z) = a • unpack u z := by
  ext i j
  rw [unpack, unpack, of_apply, Matrix.smul_apply, of_apply, smul_mul_assoc,
    Complex.smul_re, smul_eq_mul, smul_eq_mul, mul_left_comm]

lemma pack_rot (hu : u ≠ 0) {c : ℂ} (hc : c ≠ 0) (m) :
    pack (c • u) m = rot c ^ (2:ℤ) * pack u m := by
  simp only [pack, dyad_smul_left hc hu, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_left_comm (↑(m i j) : ℂ) (rot c), mul_mul_mul_comm, ← pow_two]
  rfl

lemma unpack_rot (hu : u ≠ 0) {c : ℂ} (hc : c ≠ 0) (z) :
    unpack (c • u) (rot c ^ (2:ℤ) * z) = unpack u z := by
  ext i j
  have hp : rot c ^ (2:ℤ) = rot c ^ 2 := rfl
  rw [unpack, unpack, of_apply, of_apply, dyad_smul_left hc hu, dyad_smul_left hc hu,
    mul_mul_mul_comm (rot c), ← pow_two, map_mul, map_pow, conj_rot, inv_pow,
    hp, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ (rot_ne_zero hc)), one_mul]

/-! ### The angular differential -/

lemma d_dir_sky (hN : N ∈ News.sky) (v) :
    fderiv ℝ dir N v = screen N *ᵥ v := by
  rw [fderiv_dir (sky_ne hN), dir_eq hN, show rad N = 1 from hN, inv_one, one_smul,
    screen_mulVec]

lemma cd_screen {k : ℕ∞ω} (N) : ContDiffAt ℝ k screen N := by
  refine contDiffAt_matrix.mpr (fun i j => ?_)
  simp only [screen, Matrix.sub_apply, vecMulVec_apply]
  exact contDiffAt_const.sub ((contDiffAt_apply ℝ ℝ i N).mul (contDiffAt_apply ℝ ℝ j N))

namespace Bridge

lemma jac_apply (B : Bridge) (N v) :
    B.jac N *ᵥ v = fderiv ℝ B.turn N (screen N *ᵥ v) := by
  rw [jac, ← mulVec_mulVec, jacmat_mulVec]

lemma jac_null (B : Bridge) (hN : N ∈ News.sky) : B.jac N *ᵥ N = 0 := by
  rw [jac_apply, screen_null hN, map_zero]

namespace Good
open SmoothBranching.Extensions

variable {B : Bridge} (h : B.Good)
include h

lemma cd_jac (hN : N ∈ News.sky) : ContDiffAt ℝ ∞ B.jac N :=
  ((h.cd_turn hN).jacmat le_rfl).matrix_mul (cd_screen N)

lemma diff_turn (hN : N ∈ News.sky) : DifferentiableAt ℝ B.turn N :=
  (h.cd_turn hN).differentiableAt (by decide)

omit h in
private lemma radial_jet {f : V 3 → V 3} {g : V 3 → ℝ} (hN : N ∈ News.sky)
    (df : DifferentiableAt ℝ f N) (dg : DifferentiableAt ℝ g (f N))
    (he : ∀ x ∈ News.sky, g (f x) = 1) (v) :
    fderiv ℝ g (f N) (fderiv ℝ f N (screen N *ᵥ v)) = 0 := by
  have ev : (g ∘ f) ∘ dir =ᶠ[𝓝 N] fun _ => 1 :=
    (eventually_ne_nhds (sky_ne hN)).mono fun _ hx => he _ (rad_dir hx)
  have d : DifferentiableAt ℝ (g ∘ f) (dir N) := (dir_eq hN).symm ▸ dg.comp N df
  have eq := ev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp N d (differentiableAt_dir (sky_ne hN)), dir_eq hN, fderiv_comp N dg df,
    fderiv_fun_const, Pi.zero_apply] at eq
  rw [← d_dir_sky hN]
  exact DFunLike.congr_fun eq v

lemma jac_tangent (hN : N ∈ News.sky) (v) : B.turn N ⬝ᵥ B.jac N *ᵥ v = 0 := by
  have hm := h.turn_sky hN
  have e := radial_jet hN (h.diff_turn hN) (differentiableAt_rad (sky_ne hm))
    (fun _ hn => h.turn_sky hn) v
  rw [fderiv_rad (sky_ne hm), dir_eq hm, ← jac_apply] at e
  exact e

lemma jacT_null (hN : N ∈ News.sky) : (B.jac N)ᵀ *ᵥ B.turn N = 0 := by
  rw [mulVec_transpose]
  funext i
  have e := h.jac_tangent hN (Pi.single i 1)
  rwa [dotProduct_mulVec, dotProduct_single, mul_one] at e

end Good
end Bridge

private lemma reverse_aux {N M : V 3} {U V : Mat 3 3}
    (n : N ∈ News.sky) (m : M ∈ News.sky)
    (u : U *ᵥ N = 0) (u' : Uᵀ *ᵥ M = 0) (v : V *ᵥ M = 0) (v' : Vᵀ *ᵥ N = 0)
    (e : V * U = screen N) :
    U * V = screen M := by
  have h : (V + vv N M) * (U + vv M N) = 1 := by
    rw [add_mul, mul_add, mul_add, vecMulVec_mul_vecMulVec, rad_eq_one.mp m, one_smul,
      e, mul_vecMulVec, v, zero_vecMulVec, add_zero, vecMulVec_mul, ← mulVec_transpose,
      u', vecMulVec_zero, zero_add, screen, sub_add_cancel]
  replace h := mul_eq_one_comm.mp h
  rw [add_mul, mul_add, mul_add, vecMulVec_mul_vecMulVec, rad_eq_one.mp n, one_smul,
    mul_vecMulVec, u, zero_vecMulVec, add_zero, vecMulVec_mul, ← mulVec_transpose,
    v', vecMulVec_zero, zero_add] at h
  exact eq_sub_of_add_eq h

namespace Bridge.Good

variable {B : Bridge} (h : B.Good)
include h

lemma conformal' (hN : N ∈ News.sky) :
    B.jac N * (B.jac N)ᵀ = B.ratio N ^ 2 • screen (B.turn N) := by
  have hn := pow_ne_zero 2 (h.pos hN).ne'
  have e : B.jac N * ((B.ratio N ^ 2)⁻¹ • (B.jac N)ᵀ) = screen (B.turn N) := by
    refine reverse_aux hN (h.turn_sky hN) (B.jac_null hN) (h.jacT_null hN) ?_ ?_ ?_
    · rw [smul_mulVec, h.jacT_null hN, smul_zero]
    · rw [transpose_smul, transpose_transpose, smul_mulVec, B.jac_null hN, smul_zero]
    · rw [smul_mul_assoc, h.conformal hN, inv_smul_smul₀ hn]
  rw [← e, mul_smul_comm, smul_inv_smul₀ hn]

lemma jac_screen (hN : N ∈ News.sky) :
    (B.jac N)ᵀ * screen (B.turn N) * B.jac N = B.ratio N ^ 2 • screen N := by
  rw [mul_screen (h.jacT_null hN), h.conformal hN]

end Bridge.Good

lemma sandwich {U V : Mat 3 3} {r : ℝ} {N} (he : U * V = r • screen N)
    {m : Mat 3 3} (ht : m *ᵥ N = 0) (ht' : mᵀ *ᵥ N = 0) :
    U * (V * m * U) * V = r • r • m := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ U V, he,
    mul_smul_comm, smul_mul_assoc, screen_mul ht', smul_mul_assoc, mul_screen ht]

namespace Bridge.Good

variable {B : Bridge} (h : B.Good)
include h

lemma pull_inj (hN : N ∈ News.sky) {m m' : Mat 3 3}
    (t : m *ᵥ B.turn N = 0) (s : mᵀ *ᵥ B.turn N = 0)
    (t' : m' *ᵥ B.turn N = 0) (s' : m'ᵀ *ᵥ B.turn N = 0)
    (he : (B.jac N)ᵀ * m * B.jac N = (B.jac N)ᵀ * m' * B.jac N) :
    m = m' := by
  have hn := pow_ne_zero 2 (h.pos hN).ne'
  apply smul_right_injective _ hn
  apply smul_right_injective _ hn
  dsimp only
  rw [← sandwich (h.conformal' hN) t s, he, sandwich (h.conformal' hN) t' s']

end Bridge.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
