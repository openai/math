module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# Analytic variables for IV

Variation of the separated metric chart.

Use nine entries (all but tt) of γ (det-normalized metric) as shape variables; thus linear
sensor readings of these variables are linear in γ as required in IV Ha2.1. With D the
determinant of the spatial block of γ, take scale variable ρ - (1/2) log (D²), where
ρ is as in Ha2.1 (determinants in coordinate volume). Like ρ, our scale variable translates
under constant rescaling. The modification allows a *globally analytic* decoding map.
Indeed its scale-free part D² • γ is polynomial in the shape variables: the formula
recovering γ_tt from them and det γ = -1 would divide by D.

Keep the scale variable in slot (1,1) of the packed tensor, as in the SB chart; this just
permutes (0,0) and (1,1).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.SmoothAt
open SmoothBranching SmoothBranching.EAlg

open _root_.Matrix
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => Mat 4 4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

def sizeL : G →L[ℝ] ℝ := ContinuousLinearMap.proj (ix 1 1)

def size (u : G) : ℝ := sizeL u

def scale : G := Pi.single (ix 1 1) 1

def logDet (m : M) : ℝ := Real.log (-m.det) / 4

def unitDet (m : M) : M := Real.exp (-logDet m) • m

namespace Split

def flipL : G →L[ℝ] G :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (Equiv.swap (ix 0 0) (ix 1 1) p)

def corner : G := Pi.single (ix 0 0) 1

def minor (m : M) : ℝ := (sliceMetric m).det

/-- Set tt to make det = -1, then multiply by the squared minor (polynomial extension). -/
def fill (t : G) : G :=
  (minor (mat t)) ^ 2 • t + (minor (mat t) * (-1 - (mat t).det)) • corner

def logWeight (m : M) : ℝ := Real.log ((minor m) ^ 2)

end Split

open Split

def shapeL : M →L[ℝ] G :=
  (ContinuousLinearMap.id ℝ G - sizeL.smulRight scale).comp (flipL.comp ten)

@[no_expose] def body (u : G) : G := fill (flipL u)

def Good (u : G) : Prop := Sliced (mat (body u))

def decode (u : G) : M := Real.exp (2 * size u) • mat (body u)

@[no_expose] def encode (m : M) : G :=
  shapeL (unitDet m) + ((logDet m - logWeight (unitDet m)) / 2) • scale

theorem size_apply (u) : size u = u (ix 1 1) := rfl

theorem size_scale : size scale = 1 := Pi.single_eq_same _ _

theorem size_add (u v) : size (u + v) = size u + size v := rfl

theorem size_sub (u v) : size (u - v) = size u - size v := rfl

theorem size_smul (r : ℝ) (u) : size (r • u) = r * size u := rfl

theorem size_shift (u) (r : ℝ) : size (u + r • scale) = size u + r := by
  rw [size_add, size_smul, size_scale, mul_one]

theorem body_eq (u) : body u = fill (flipL u) := by rw [body]

theorem encode_eq (m : M) :
    encode m = shapeL (unitDet m) + ((logDet m - logWeight (unitDet m)) / 2) • scale := by
  rw [encode]

theorem shapeL_eq (m) :
    shapeL m = flipL (ten m) - size (flipL (ten m)) • scale := rfl

theorem size_shapeL (m) : size (shapeL m) = 0 := by
  rw [shapeL_eq, size_sub, size_smul, size_scale, mul_one, sub_self]

private theorem size_encode' (m) :
    size (encode m) = (logDet m - logWeight (unitDet m)) / 2 := by
  rw [encode_eq, size_shift, size_shapeL, zero_add]

theorem size_encode_eta : size (encode (eta 4)) = 0 := by
  have h : sliceMetric (eta 4) = 1 := sliceMetric_eta 3
  simp [size_encode', unitDet, logDet, det_eta, logWeight, minor, h]

theorem encode_sub_scale (m : M) :
    encode m - size (encode m) • scale = shapeL (unitDet m) := by
  rw [size_encode', encode_eq, add_sub_cancel_right]

/-! ## Determinant normalization -/

private theorem det_scaled (m : M) (r : ℝ) :
    (Real.exp r • m).det = Real.exp (4 * r) * m.det := by
  rw [det_smul, Fintype.card_fin, ← Real.exp_nat_mul]
  norm_num

theorem logDet_smul (m : M) (r : ℝ) (h : m.det ≠ 0) :
    logDet (Real.exp r • m) = r + logDet m := by
  rw [logDet, logDet, det_scaled, ← mul_neg,
    Real.log_mul (Real.exp_ne_zero _) (neg_ne_zero.mpr h), Real.log_exp]
  ring

theorem unitDet_smul (m : M) (r : ℝ) (h : m.det ≠ 0) :
    unitDet (Real.exp r • m) = unitDet m := by
  rw [unitDet, logDet_smul _ _ h, smul_smul, ← Real.exp_add, neg_add_rev, neg_add_cancel_right]
  rfl

theorem encode_smul (m : M) (r : ℝ) (h : Sliced m) :
    encode (Real.exp (2 * r) • m) = encode m + r • scale := by
  rw [encode_eq, encode_eq, unitDet_smul _ _ h.det_ne, logDet_smul _ _ h.det_ne, add_assoc,
    ← add_smul]
  ring_nf

private theorem unscale {m : M} (hd : m.det = -1) (r : ℝ) :
    logDet (Real.exp r • m) = r ∧ unitDet (Real.exp r • m) = m := by
  have h : m.det ≠ 0 := hd ▸ neg_ne_zero.mpr one_ne_zero
  rw [unitDet_smul _ _ h, logDet_smul _ _ h, unitDet, logDet, hd]
  simp

theorem det_unitDet {m : M} (h : Sliced m) : (unitDet m).det = -1 := by
  rw [unitDet, det_scaled, mul_neg, logDet, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
    Real.exp_neg, Real.exp_log (neg_pos.mpr h.det_neg), inv_neg, neg_mul, inv_mul_cancel₀ h.det_ne]

theorem sliced_unitDet {m : M} (h : Sliced m) : Sliced (unitDet m) :=
  h.smul (Real.exp_pos _)

/-! ## The body polynomial and its invariance under scale shifts -/

private theorem twice (u) : flipL (flipL u) = u := by
  funext p
  change u (Equiv.swap (ix 0 0) (ix 1 1) (Equiv.swap _ _ p)) = _
  rw [Equiv.swap_apply_self]

private theorem flip_scale : flipL scale = corner := by
  funext p
  change scale (Equiv.swap _ _ p) = _
  rw [scale, Pi.single_apply, corner, Pi.single_apply]
  simp [← Equiv.eq_symm_apply]

private theorem corner_add (t) (r : ℝ) (i j : Ix) :
    mat (t + r • corner) i j = mat t i j + if i = 0 ∧ j = 0 then r else 0 := by
  rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mat_apply, mat_apply,
    corner, Pi.single_apply]
  simp [ix_eq]

private theorem corner_submatrix (t) (r : ℝ) (f : Fin 3 → Fin 4) :
    (mat (t + r • corner)).submatrix Fin.succ f = (mat t).submatrix Fin.succ f := by
  refine Matrix.ext fun i j => ?_
  rw [submatrix_apply, submatrix_apply, corner_add]
  simp

private theorem minor_add (t) (r : ℝ) :
    minor (mat (t + r • corner)) = minor (mat t) :=
  congrArg det (corner_submatrix t r Fin.succ)

private theorem det_add (t) (r : ℝ) :
    (mat (t + r • corner)).det = (mat t).det + r * minor (mat t) := by
  rw [det_succ_row_zero, det_succ_row_zero (mat t)]
  simp_rw [corner_submatrix, corner_add, mul_add, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [minor, sliceMetric]
  · intro j _ h; simp [h]
  · simp

private theorem fill_add (t) (r : ℝ) : fill (t + r • corner) = fill t := by
  rw [fill, minor_add, det_add, fill]
  module

theorem body_shift (u) (r : ℝ) : body (u + r • scale) = body u := by
  rw [body_eq, map_add, map_smul, flip_scale, fill_add, body_eq]

theorem decode_shift (u) (r : ℝ) :
    decode (u + r • scale) = Real.exp (2 * r) • decode u := by
  rw [decode, body_shift, size_shift, add_comm, mul_add, Real.exp_add, mul_smul]
  rfl

theorem decode_sym (u) : (decode u).IsSymm := (isSymm_mat _).smul _

theorem sliced_entry {m : M} (hm : Sliced m) : 0 < m 1 1 := by
  rw [← bil_single m 1 1]
  refine hm.bil_pos ?_ ?_
  · rw [Pi.single_eq_of_ne (by decide)]
  · intro he
    simpa using congrFun he 1

theorem sliced_decode (u) : Sliced (decode u) ↔ Good u :=
  sliced_smul_iff (Real.exp_pos _)

theorem good_shift (u) (r : ℝ) : Good (u + r • scale) ↔ Good u := by
  rw [Good, body_shift]; rfl

theorem Good.sliced {u} (h : Good u) : Sliced (mat (body u)) := h

theorem Good.det_ne {u} (h : Good u) : (mat (body u)).det ≠ 0 := h.sliced.det_ne

/-! ## Inversions -/

private theorem minor_ne {m : M} (h : Sliced m) : minor m ≠ 0 :=
  h.sliceMetric_posDef.det_ne

private theorem corner_exists {u} (h : Good u) :
    ∃ r : ℝ,
      let m := mat (flipL u + r • corner)
      m.det = -1 ∧ minor m ≠ 0 := by
  have hn : minor (mat (flipL u)) ≠ 0 := by
    intro hz
    apply h.det_ne
    rw [body_eq, fill, hz]
    simp
  refine ⟨(-1 - (mat (flipL u)).det) / minor (mat (flipL u)), ?_⟩
  dsimp only
  rw [det_add, minor_add, div_mul_cancel₀ _ hn]
  exact ⟨by ring, hn⟩

private theorem mat_fill {t} (hd : (mat t).det = -1) (hn : minor (mat t) ≠ 0) :
    mat (fill t) = Real.exp (logWeight (mat t)) • mat t := by
  rw [fill, hd, sub_self, mul_zero, zero_smul, add_zero, map_smul,
    logWeight, Real.exp_log (sq_pos_of_ne_zero hn)]

private theorem shape_add (u) (r : ℝ) :
    shapeL (mat (flipL u + r • corner)) = u - size u • scale := by
  rw [shapeL_eq, ten_mat, map_add, map_smul, twice, ← flip_scale, twice, size_shift, add_smul]
  abel

theorem encode_decode {u} (h : Good u) : encode (decode u) = u := by
  obtain ⟨r, hd, hn⟩ := corner_exists h
  rw [decode, body_eq, ← fill_add _ r, mat_fill hd hn, smul_smul, ← Real.exp_add,
    encode_eq, (unscale hd _).1, (unscale hd _).2, shape_add, add_sub_cancel_right,
    mul_div_cancel_left₀ _ two_ne_zero, sub_add_cancel]

private theorem body_shape {m : M} (hs : Sliced m) (hd : m.det = -1) :
    mat (body (shapeL m)) = Real.exp (logWeight m) • m := by
  rw [shapeL_eq, sub_eq_add_neg, ← neg_smul, body_shift, body_eq, twice]
  have he := mat_ten_of_isSymm hs.isSymm
  have hd' : (mat (ten m)).det = -1 := he.symm ▸ hd
  have hn : minor (mat (ten m)) ≠ 0 := he.symm ▸ minor_ne hs
  rw [mat_fill hd' hn, he]

theorem decode_encode_sliced {m : M} (hm : Sliced m) :
    decode (encode m) = m := by
  rw [decode, size_encode', encode_eq, body_shift, body_shape (sliced_unitDet hm) (det_unitDet hm),
    mul_div_cancel₀ _ two_ne_zero, smul_smul, ← Real.exp_add, sub_add_cancel, unitDet,
    smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem good_encode {m : M} (hm : Sliced m) : Good (encode m) := by
  rwa [← sliced_decode, decode_encode_sliced hm]

/-! ## Regularity -/

private theorem minor_cd {m : E → M} (hm : ContDiffAt ℝ n m x) :
    ContDiffAt ℝ n (fun y => minor (m y)) x :=
  hm.sliceMetric.matrix_det

theorem size_cd {u : E → G} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => size (u y)) x :=
  sizeL.contDiff.contDiffAt.fun_comp x hu

theorem body_cd {u : E → G} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => body (u y)) x := by
  unfold body fill
  smooth_at [minor_cd]

theorem decode_cd {u : E → G} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => decode (u y)) x := by
  unfold decode
  smooth_at [size_cd, body_cd]

theorem logDet_cd {m : E → M} (hm : ContDiffAt ℝ n m x) (h : (m x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => logDet (m y)) x := by
  unfold logDet
  smooth_at
  exact neg_ne_zero.mpr h

theorem unitDet_cd {m : E → M} (hm : ContDiffAt ℝ n m x) (h : (m x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => unitDet (m y)) x :=
  (logDet_cd hm h).neg.exp.smul hm

theorem encode_cd {m : E → M} (hm : ContDiffAt ℝ n m x) (h : Sliced (m x)) :
    ContDiffAt ℝ n (fun y => encode (m y)) x := by
  have hu := unitDet_cd hm h.det_ne
  have hl := logDet_cd hm h.det_ne
  unfold encode logWeight
  smooth_at [minor_cd]
  exact pow_ne_zero _ (minor_ne (sliced_unitDet h))

theorem isOpen_good : IsOpen {u | Good u} := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  have h : ContinuousAt (fun v => mat (body v)) u :=
    mat.continuous.continuousAt.comp (body_cd (n := 0) contDiffAt_id).continuousAt
  exact h.tendsto.eventually_sliced hu (Filter.Eventually.of_forall fun _ => isSymm_mat _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced
