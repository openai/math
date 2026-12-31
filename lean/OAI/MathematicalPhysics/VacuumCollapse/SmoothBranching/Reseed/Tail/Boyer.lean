module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerr
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Vacuum Kerr metric for Reseed

The Kerr template in the density argument (Zd3.1 convention) has no
subextremality restriction.

* First pull back the reflect-side BL metric: rescale, shift radius and
  rotate the spin axis. This proves vacuum in an open range of spins.
* Continue analytically in spin. Result: `kerr_ricci` (mass positive,
  radius greater than mass).
* Extend to a family of bent slices. See `sheet_geometry`: the sheet
  records components of the metric in new coordinates (still
  stationary). Use `cut` to read off its data. The family's purpose in
  our version of Ig is to supply three momentum parameters without
  having to vary the inner datum. The tilt fades beyond the gluing
  region, allowing us to match exactly a member of the rest family.
  Here we prepare the coordinate formulas, in particular `cut_snd`
  for the second fundamental form; later files prove the actual
  expansion and estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Tail

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
open _root_.Filter _root_.Set

/-! ### Dimensionless variables and sliced region -/

lemma tx_dot (s t : ℝ) (v w : V 3) :
    tx s v ⬝ᵥ tx t w = s * t + v ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_succ, tx_zero, tx_succ]

lemma symm_sq (v : V 4) : (sq v).IsSymm := by
  rw [Matrix.IsSymm, sq, Matrix.transpose_vecMulVec]

/-- Dimensionless shape variables: mass/radius, spin/radius, radial direction. -/
structure Shape where
  q : ℝ
  β : V 3
  n : V 3

namespace Shape

variable (S : Shape)

def σ := (1 + S.q)^2 + (S.β ⬝ᵥ S.n)^2
def Δ := 1 + S.β ⬝ᵥ S.β - S.q^2
def θ := S.β ⨯₃ S.n
def drag := 2 * S.q * (1 + S.q) / S.σ

def metric : Mat 4 4 :=
  let dt := tx 1 (0 : V 3)
  let w := tx 0 S.θ
  (- sq dt) + (S.σ / S.Δ - S.σ) • sq (tx 0 S.n) + S.σ • (1 - sq dt) +
    sq w + S.drag • sq (dt - w)

lemma symm : S.metric.IsSymm :=
  ((((symm_sq _).neg.add ((symm_sq _).smul _)).add
    ((Matrix.isSymm_one.sub (symm_sq _)).smul _)).add (symm_sq _)).add ((symm_sq _).smul _)

lemma bil_metric (s t : ℝ) (v w : V 3) :
    bil S.metric (tx s v) (tx t w) =
      -(s*t) + S.σ * (v ⬝ᵥ w)
      + (S.σ / S.Δ - S.σ) * (S.n ⬝ᵥ v) * (S.n ⬝ᵥ w)
      + (S.θ ⬝ᵥ v) * (S.θ ⬝ᵥ w)
      + S.drag * (s - S.θ ⬝ᵥ v) * (t - S.θ ⬝ᵥ w) := by
  simp only [metric, add_bil, neg_bil, smul_bil, sub_bil, sq, bil_one, bil_vecMulVec,
    sub_dotProduct, tx_dot, zero_dotProduct]
  rarith

structure Good : Prop where
  nonneg : 0 ≤ S.q
  small : S.q < 1
  unit : rad S.n = 1

namespace Good

variable {S} (h : S.Good)
include h

lemma σ_pos : 0 < S.σ := by
  unfold σ
  rarith [h.nonneg, sq_nonneg S.q, sq_nonneg (S.β ⬝ᵥ S.n)]

lemma deficit : 0 < 1 - S.q^2 := by
  rarith [h.small, h.small * h.nonneg]

lemma Δ_pos : 0 < S.Δ := by
  unfold Δ
  rw [← rad_sq]
  rarith [h.deficit, sq_nonneg (rad S.β)]

lemma drag_nonneg : 0 ≤ S.drag := div_nonneg
  (by rarith [h.nonneg, sq_nonneg S.q]) h.σ_pos.le

lemma drag_lt : S.drag < 1 := by
  refine (div_lt_one h.σ_pos).2 ?_
  unfold σ
  rarith [h.deficit, sq_nonneg (S.β ⬝ᵥ S.n)]

lemma sliced : Sliced S.metric := by
  refine sliced_of_pos (u := tx 1 (0 : V 3)) S.symm ?_ ?_
  · simp only [bil_metric, dotProduct_zero]
    rarith [h.drag_lt]
  intro u hu hne
  let v : V 3 := sp u
  have e : tx 0 v = u := hu ▸ tx_sp u
  rw [← e, bil_metric, ← rad_sq]
  have hv : 0 < rad v := rad_pos_iff.2 fun h0 =>
    hne (by rw [← e, h0, tx_zero_zero])
  have p := sq_nonneg (S.θ ⬝ᵥ v)
  by_cases hl : S.n ⬝ᵥ v = 0
  · rw [hl]
    rarith [sq_pos_of_pos hv * h.σ_pos, p, p * h.drag_nonneg]
  · have l := abs_dotProduct_le S.n v
    rw [h.unit, one_mul] at l
    have ll := sq_le_sq.mpr (l.trans (le_abs_self _))
    rarith [ll * h.σ_pos, sq_pos_of_ne_zero hl * div_pos h.σ_pos h.Δ_pos,
      p, p * h.drag_nonneg]

end Good
end Shape

def shape (m : ℝ) (a y : V 3) : Shape :=
  ⟨m / rad y, (rad y)⁻¹ • a, dir y⟩

lemma shape_good {m : ℝ} {a y : V 3} (hm : 0 ≤ m) (hr : m < rad y) :
    (shape m a y).Good :=
  let hr₀ := hm.trans_lt hr
  ⟨div_nonneg hm hr₀.le, (div_lt_one hr₀).2 hr, rad_dir (rad_pos_iff.1 hr₀)⟩

lemma kerr_eq (m : ℝ) (z a : V 3) (x : V 4) :
    kerr m z a x = (shape m a (sp x - z)).metric := by
  let y := sp x - z
  let n := dir y
  let S := shape m a y
  let e := (rad y)⁻¹
  change profile m a e n = S.metric
  have hq : S.q = m * e := div_eq_mul_inv ..
  have hb : S.β = e • a := rfl
  have hn : S.n = n := rfl
  have hσ : S.σ = (1 + m * e)^2 + e^2 * (a ⬝ᵥ n)^2 := by
    rw [Shape.σ, hq, hb, hn, smul_dotProduct, smul_eq_mul, mul_pow]
  have hΔ : S.Δ = 1 + e^2 * ((a ⬝ᵥ a) - m^2) := by
    rw [Shape.Δ, hb, hq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rarith
  have hw : tx 0 S.θ = e • tx 0 (a ⨯₃ n) := by
    rw [Shape.θ, hb, hn, LinearMap.map_smul₂, ← tx_smul, mul_zero]
  have hsq (v : V 4) : sq (e • v) = e^2 • sq v := by
    rw [sq, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, pow_two]
    rfl
  simp only [profile, Shape.metric, Shape.drag, hw, hsq, hσ, hΔ, hq, hn, mul_assoc]

lemma kerr_smul {c : ℝ} (hc : 0 < c) (m : ℝ) (z a : V 3) (x : V 4) :
    kerr (c*m) (c • z) (c • a) (c • x) = kerr m z a x := by
  rw [kerr_eq, kerr_eq, sp_smul, ← smul_sub]
  rw [shape, shape, dir_smul hc, rad_smul, abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne', mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

lemma kerr_symm (m : ℝ) (z a : V 3) (x : V 4) : (kerr m z a x).IsSymm := by
  rw [kerr_eq]
  exact Shape.symm _

lemma kerr_sliced {m : ℝ} {z a : V 3} {x : V 4}
    (hm : 0 ≤ m) (hr : m < rad (sp x - z)) : Sliced (kerr m z a x) := by
  rw [kerr_eq]
  exact (shape_good hm hr).sliced

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {k : ℕ∞ω}

lemma cd_sq {w : E → V 4} (hw : ContDiffAt ℝ k w p) :
    ContDiffAt ℝ k (fun x => sq (w x)) p :=
  contDiffAt_matrix.2 fun i j =>
    (contDiffAt_pi.1 hw i).mul (contDiffAt_pi.1 hw j)

def crossL : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct)

lemma cd_cross {u v : E → V 3} (hu : ContDiffAt ℝ k u p) (hv : ContDiffAt ℝ k v p) :
    ContDiffAt ℝ k (fun x => u x ⨯₃ v x) p :=
  ((contDiffAt_const (c := crossL)).clm_apply hu).clm_apply hv

lemma Shape.cd_metric {S : E → Shape}
    (hq : ContDiffAt ℝ k (fun x => (S x).q) p)
    (hb : ContDiffAt ℝ k (fun x => (S x).β) p)
    (hn : ContDiffAt ℝ k (fun x => (S x).n) p)
    (h : (S p).Good) : ContDiffAt ℝ k (fun x => (S x).metric) p := by
  have hσ : ContDiffAt ℝ k (fun x => (S x).σ) p :=
    ((contDiffAt_const.add hq).pow 2).add ((hb.dotProduct hn).pow 2)
  have hΔ : ContDiffAt ℝ k (fun x => (S x).Δ) p :=
    (contDiffAt_const.add (hb.dotProduct hb)).sub (hq.pow 2)
  have hd : ContDiffAt ℝ k (fun x => (S x).drag) p :=
    ((contDiffAt_const.mul hq).mul (contDiffAt_const.add hq)).div hσ h.σ_pos.ne'
  have hw : ContDiffAt ℝ k (fun x => tx 0 (S x).θ) p := contDiffAt_const.tx (cd_cross hb hn)
  exact (((contDiffAt_const.add (((hσ.div hΔ h.Δ_pos.ne').sub hσ).smul
    (cd_sq (contDiffAt_const.tx hn)))).add (hσ.smul contDiffAt_const)).add
    (cd_sq hw)).add (hd.smul (cd_sq (contDiffAt_const.sub hw)))

lemma cd_kerr {m : E → ℝ} {z a : E → V 3} {f : E → V 4}
    (hm : ContDiffAt ℝ k m p) (hz : ContDiffAt ℝ k z p) (ha : ContDiffAt ℝ k a p)
    (hf : ContDiffAt ℝ k f p)
    (hn : 0 ≤ m p) (hr : m p < rad (sp (f p) - z p)) :
    ContDiffAt ℝ k (fun x => kerr (m x) (z x) (a x) (f x)) p := by
  have h₀ := hn.trans_lt hr
  have h := rad_pos_iff.1 h₀
  have hy := hf.sp.sub hz
  have cr := (contDiffAt_rad h).comp p hy
  have cn := (contDiffAt_dir h).comp p hy
  simp only [kerr_eq]
  exact Shape.cd_metric (hm.div cr h₀.ne') ((cr.inv h₀.ne').smul ha)
    cn (shape_good hn hr)

end

lemma kerr_metric {k : ℕ∞ω} {m : ℝ} {z a : V 3} {x : V 4}
    (hm : 0 ≤ m) (hr : m < rad (sp x - z)) :
    Coord.IsMetricAt k (kerr m z a) x :=
  ⟨cd_kerr contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id hm hr,
    .of_forall (kerr_symm m z a), (kerr_sliced hm hr).det_ne⟩

/-! ### Pullback: orthonormal frame with prescribed north direction -/

namespace Boyer

structure Frame where
  e : V 3
  f : V 3
  ee : e ⬝ᵥ e = 1
  ff : f ⬝ᵥ f = 1
  ef : e ⬝ᵥ f = 0

lemma frame (a : V 3) : ∃ R : Frame, rad a • R.e = a := by
  obtain ⟨e, he, hea⟩ : ∃ e, rad e = 1 ∧ rad a • e = a := by
    by_cases ha : a = 0
    · exact ⟨Pi.single 2 1, by rw [rad_eq_one]; simp, by simp [ha]⟩
    · exact ⟨dir a, rad_dir ha, rad_smul_dir a⟩
  let L : V 3 →ₗ[ℝ] ℝ :=
    { toFun := dotProduct e
      map_add' := dotProduct_add e
      map_smul' := fun c v => dotProduct_smul _ _ _ }
  have h : ¬Function.Injective L := by
    intro h
    simpa [V] using LinearMap.finrank_le_finrank_of_injective h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨v, hev, hv⟩ := h
  change e ⬝ᵥ v = 0 at hev
  exact ⟨⟨e, dir v, rad_eq_one.1 he, rad_eq_one.1 (rad_dir hv),
    by rw [dir, dotProduct_smul, hev, smul_zero]⟩, hea⟩

namespace Frame

variable (R : Frame)

def mat : Mat 3 3 := Matrix.of ![R.f, R.e ⨯₃ R.f, R.e]
def rot : V 3 →L[ℝ] V 3 := LinearMap.toContinuousLinearMap R.mat.mulVecLin

lemma orth : R.matᵀ * R.mat = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  change ![R.f, R.e ⨯₃ R.f, R.e] i ⬝ᵥ ![R.f, R.e ⨯₃ R.f, R.e] j = (1 : Mat 3 3) i j
  have fe : R.f ⬝ᵥ R.e = 0 := by rw [dotProduct_comm, R.ef]
  fin_cases i <;> fin_cases j <;>
    simp [cross_dot_cross, R.ff, R.ee, R.ef, fe,
      dot_self_cross, dot_cross_self]
  all_goals first | rw [dotProduct_comm, dot_cross_self] | rw [dotProduct_comm, dot_self_cross]

lemma dot (v w : V 3) : R.rot v ⬝ᵥ R.rot w = v ⬝ᵥ w := by
  change R.mat *ᵥ v ⬝ᵥ R.mat *ᵥ w = _
  rw [← dot_transpose_mulVec, Matrix.mulVec_mulVec, orth, Matrix.one_mulVec]

lemma rot0 (v : V 3) : R.rot v 0 = R.f ⬝ᵥ v := rfl
lemma rot1 (v : V 3) : R.rot v 1 = (R.e ⨯₃ R.f) ⬝ᵥ v := rfl
lemma rot2 (v : V 3) : R.rot v 2 = R.e ⬝ᵥ v := rfl

lemma rot_cross (v : V 3) :
    R.rot (R.e ⨯₃ v) = ![-R.rot v 1, R.rot v 0, 0] := by
  ext i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [rot0, ← triple_product_permutation, ← cross_anticomm, dotProduct_neg,
      dotProduct_comm]
    rfl
  · rw [rot1, cross_dot_cross, R.ee, dotProduct_comm R.f R.e, R.ef, one_mul, mul_zero, sub_zero]
    rfl
  · rw [rot2, dot_self_cross]
    rfl

end Frame

/-! ### BL quadratic form -/

open ADS.Ax ADS.Kerr

lemma dr_axis (p : V 4) : dr p ⬝ᵥ axis p = 0 := by
  rw [dr, dotProduct, Fin.sum_univ_four]
  change (0 : ℝ) * 0 + ((srad p)⁻¹ * p 1) * (-(p 2)) +
    ((srad p)⁻¹ * p 2) * p 1 + ((srad p)⁻¹ * p 3) * 0 = 0
  rarith

lemma axis_dot (p : V 4) : axis p ⬝ᵥ axis p = srad p ^ 2 - p 3 ^ 2 := by
  rw [dotProduct, Fin.sum_univ_four, srad_sq]
  change (0 : ℝ) * 0 + (-p 2) * (-p 2) + p 1 * p 1 + 0 * 0 = _
  rarith

lemma unitAngular_adjusted (p v : V 4) (c : ℝ) :
    bil (unitAngular p) (v - c • axis p) (v - c • axis p) =
      (srad p ^ 2)⁻¹ * (v ⬝ᵥ v - v 0 ^ 2 - (dr p ⬝ᵥ v)^2 -
        2 * c * (axis p ⬝ᵥ v) + c^2 * (srad p ^ 2 - p 3 ^ 2)) := by
  simp only [unitAngular, smul_bil, sub_bil, ADS.Kerr.square, bil_one, bil_vecMulVec,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dr_axis,
    dt_dotProduct, axis_dot]
  rw [dotProduct_comm v (axis p), show axis p 0 = 0 from rfl]
  rarith

def curl (a : ℝ) (p v : V 4) := a / (srad p ^ 2) * (axis p ⬝ᵥ v)

lemma gamma_dot (a : ℝ) (p v : V 4) :
    gamma a p ⬝ᵥ v = v 0 - curl a p v := by
  simp only [gamma, sub_dotProduct, dt_dotProduct, axialForm, smul_dotProduct, smul_eq_mul,
    curl, div_eq_mul_inv, mul_assoc]

lemma adjust_mulVec (a : ℝ) (p v : V 4) :
    adjust a p *ᵥ v = v - (a / sigma a p * (v 0 - curl a p v)) • axis p := by
  rw [adjust, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, gamma_dot, op_smul_eq_smul, smul_smul]

lemma bl_coef {a r z D S : ℝ} (hr : 0 < r) (hd : D = delta a r)
    (hs : S = r^2 + a^2 * (z/r)^2) (hs' : 0 < S) :
    S * (r^2)⁻¹ * (a / S)^2 * (r^2 - z^2) - D/S = 2*r/S - 1 := by
  rw [hd, delta]
  field_simp
  rw [hs]
  field_simp
  rarith

lemma bl_bil (a : ℝ) {p : V 4} (hp : 0 < srad p) (v : V 4) :
    bil (bl a p) v v = -(v 0 ^ 2)
      + sigma a p / (srad p ^ 2) * (v ⬝ᵥ v - v 0 ^ 2 - (dr p ⬝ᵥ v)^2)
      + sigma a p / delta a (srad p) * (dr p ⬝ᵥ v)^2
      + curl a p v ^ 2
      + 2 * srad p / sigma a p * (v 0 - curl a p v)^2 := by
  simp only [bl, add_bil, sub_bil, smul_bil, ADS.Kerr.square, bil_vecMulVec,
    bil_pull, adjust_mulVec, unitAngular_adjusted, gamma_dot]
  have hs := sigma_pos a hp
  have h := bl_coef (z := p 3) hp (a := a) rfl (S := sigma a p) rfl hs
  have h' : sigma a p * (srad p ^ 2)⁻¹ * (a / sigma a p) * (axis p ⬝ᵥ v)
      = curl a p v := by
    unfold curl
    field_simp
  rarith [h * (v 0 - curl a p v)^2, h' * (v 0 - curl a p v)]

/-! ### Quadratic form on a rescaled tangent -/

/-- Jacobian on spatial tangents (excluding rotation and constant scaling). -/
def stretch (q : ℝ) (n v : V 3) : V 3 :=
  (1 + q) • v - (q * (n ⬝ᵥ v)) • n

structure View (R : Frame) (S : Shape) (a : ℝ) (p : V 4) : Prop where
  qpos : 0 < S.q
  unit : rad S.n = 1
  axis_eq : S.β = (S.q * a) • R.e
  spatial : sp p = ((1 + S.q) / S.q) • R.rot S.n

namespace View

variable {R : Frame} {S : Shape} {a : ℝ} {p : V 4}
variable (h : View R S a p)
include h

lemma add_pos : 0 < 1 + S.q := by rarith [h.qpos]

lemma rad_eq : srad p = (1 + S.q) / S.q := by
  have he : rad (R.rot S.n) = 1 := by rw [rad_eq_one, R.dot, ← rad_eq_one, h.unit]
  rw [srad, h.spatial, rad_smul, he, mul_one, abs_of_pos (div_pos h.add_pos h.qpos)]

lemma rad_pos : 0 < srad p := h.rad_eq.symm ▸ div_pos h.add_pos h.qpos

lemma spatial' : sp p = srad p • R.rot S.n := by rw [h.rad_eq, h.spatial]

lemma D : delta a (srad p) = S.Δ / S.q^2 := by
  rw [delta, h.rad_eq, Shape.Δ, h.axis_eq, smul_dotProduct, dotProduct_smul,
    R.ee, smul_eq_mul, smul_eq_mul]
  have hq := h.qpos
  field_simp
  rarith

lemma sigma_eq : sigma a p = S.σ / S.q^2 := by
  have e : p 3 / srad p = R.e ⬝ᵥ S.n := by
    change sp p 2 / srad p = _
    rw [h.spatial', Pi.smul_apply, smul_eq_mul, R.rot2, mul_div_cancel_left₀ _ h.rad_pos.ne']
  rw [sigma, e, h.rad_eq, Shape.σ, h.axis_eq, smul_dotProduct, smul_eq_mul]
  have hq := h.qpos
  field_simp

lemma dr_eq (t : ℝ) (v : V 3) :
    dr p ⬝ᵥ tx t (R.rot (stretch S.q S.n v)) = S.n ⬝ᵥ v := by
  rw [dr, h.spatial', inv_smul_smul₀ h.rad_pos.ne', tx_dot, R.dot]
  simp only [stretch, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    rad_eq_one.mp h.unit]
  rarith

lemma axis_spatial : axis p = tx 0 (srad p • R.rot (R.e ⨯₃ S.n)) := by
  have base : axis p = tx 0 (![-sp p 1, sp p 0, (0:ℝ)]) := by ext i; fin_cases i <;> rfl
  rw [base, R.rot_cross, h.spatial']
  congr 1
  ext i
  fin_cases i <;> simp

lemma curl_eq (t : ℝ) (v : V 3) :
    curl a p (tx t (R.rot (stretch S.q S.n v))) = S.θ ⬝ᵥ v := by
  rw [curl, h.axis_spatial, tx_dot, smul_dotProduct, smul_eq_mul, R.dot]
  simp only [stretch, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm _ S.n, dot_cross_self, Shape.θ, h.axis_eq, LinearMap.map_smul₂,
    smul_dotProduct, smul_eq_mul, h.rad_eq]
  rw [zero_mul, zero_add, mul_zero, sub_zero]
  have hq := h.qpos
  field_simp

lemma bil_eq (t : ℝ) (v : V 3) :
    let u := tx t (R.rot (stretch S.q S.n v))
    bil (bl a p) u u = bil S.metric (tx t v) (tx t v) := by
  let w := R.rot (stretch S.q S.n v)
  have e : tx t w ⬝ᵥ tx t w - t^2 - (S.n ⬝ᵥ v)^2 =
      (1 + S.q)^2 * (v ⬝ᵥ v - (S.n ⬝ᵥ v)^2) := by
    rw [tx_dot, R.dot]
    simp only [stretch, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, rad_eq_one.mp h.unit, dotProduct_comm v S.n]
    rarith
  have hd : sigma a p / delta a (srad p) = S.σ / S.Δ := by
    rw [h.sigma_eq, h.D, div_div_div_cancel_right₀ (pow_ne_zero 2 h.qpos.ne')]
  have hq := h.qpos
  have hu : 2 * srad p / sigma a p = S.drag := by
    rw [h.sigma_eq, h.rad_eq, Shape.drag]
    field_simp
  have hv : sigma a p / (srad p ^ 2) * (1 + S.q)^2 = S.σ := by
    rw [h.sigma_eq, h.rad_eq]
    field_simp
  dsimp only
  rw [bl_bil _ h.rad_pos, tx_zero, h.dr_eq, h.curl_eq, hd, hu, e,
    ← mul_assoc, hv, S.bil_metric]
  rarith

end View

/-! ### The change of coordinates -/

def chart (R : Frame) (m : ℝ) (z : V 3) (x : V 4) : V 4 :=
  let y := sp x - z
  m⁻¹ • tx (x 0) (R.rot (y + m • dir y))

lemma cd_chart {R : Frame} {m : ℝ} {z : V 3} {x : V 4} (h : sp x - z ≠ 0) :
    ContDiffAt ℝ 3 (chart R m z) x := by
  have hy : ContDiffAt ℝ 3 (fun x : V 4 => sp x - z) x :=
    contDiffAt_id.sp.sub contDiffAt_const
  have ht : ContDiffAt ℝ 3 (fun x : V 4 => x 0) x := contDiffAt_pi.1 contDiffAt_id 0
  have hn := (contDiffAt_dir h).comp x hy
  exact (contDiffAt_const (c := m⁻¹)).smul (ht.tx
    ((contDiffAt_const (c := R.rot)).clm_apply
      (hy.add ((contDiffAt_const (c := m)).smul hn))))

lemma fderiv_of_path {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : E} {w : F} (hf : DifferentiableAt ℝ f x)
    (h : ∀ p : ℝ → E, p 0 = x → HasDerivAt p v 0 → HasDerivAt (f ∘ p) w 0) :
    fderiv ℝ f x v = w := by
  let p (t : ℝ) := x + t • v
  have hp : p 0 = x := by simp [p]
  have dp : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have df : HasFDerivAt f (fderiv ℝ f x) (p 0) := by rw [hp]; exact hf.hasFDerivAt
  exact (df.comp_hasDerivAt 0 dp).unique (h p hp dp)

lemma jac_chart {R : Frame} {m : ℝ} {z : V 3} {x : V 4} (h : sp x - z ≠ 0) (u : V 4) :
    jacmat (chart R m z) x *ᵥ u =
      let y := sp x - z
      m⁻¹ • tx (u 0) (R.rot (stretch (m / rad y) (dir y) (sp u))) := by
  rw [jacmat_mulVec]
  apply fderiv_of_path ((cd_chart h).differentiableAt (by decide))
  intro p hp dp
  let y := sp x - z
  have dy := dp.sp.sub_const z
  have he : HasFDerivAt dir (fderiv ℝ dir y) (sp (p 0) - z) := by
    rw [hp]; exact (differentiableAt_dir h).hasFDerivAt
  have df := dy.add ((he.comp_hasDerivAt 0 dy).const_smul m)
  have e : sp u + m • (fderiv ℝ dir y (sp u)) =
      stretch (m / rad y) (dir y) (sp u) := by
    rw [fderiv_dir h, stretch, smul_smul, ← div_eq_mul_inv, smul_sub, smul_smul,
      add_smul, one_smul, add_sub_assoc]
  rw [e] at df
  have dr := R.rot.hasFDerivAt.comp_hasDerivAt 0 df
  have dtx := (hasDerivAt_pi.1 dp 0).tx dr
  exact dtx.const_smul m⁻¹

variable {R : Frame} {m : ℝ} {z a : V 3} {x : V 4}

lemma view (hR : rad a • R.e = a) (hm : 0 < m) (hr : m < rad (sp x - z)) :
    View R (shape m a (sp x - z)) (rad a / m) (chart R m z x) := by
  let y := sp x - z
  have hr₀ : 0 < rad y := hm.trans hr
  refine ⟨div_pos hm hr₀, rad_dir (rad_pos_iff.1 hr₀), ?_, ?_⟩
  · change (rad y)⁻¹ • a = ((m / rad y) * (rad a / m)) • R.e
    rw [show m / rad y * (rad a / m) = (rad y)⁻¹ * rad a by field_simp,
      ← smul_smul, hR]
  · have e : y + m • dir y = (rad y + m) • dir y := by
      rw [add_smul, rad_smul_dir]
    have c : m⁻¹ * (rad y + m) = (1 + m / rad y) / (m / rad y) := by field_simp
    simp only [chart, sp_smul, sp_tx]
    rw [e, map_smul, smul_smul, c]
    rfl

lemma chart_pull [BLTheory] (hR : rad a • R.e = a) (hm : 0 < m)
    (hr : m < rad (sp x - z)) :
    m^2 • Coord.pullback (chart R m z) (bl (rad a / m)) x = kerr m z a x := by
  refine bil_ext_self (((symm_bl ..).pull _).smul _) (kerr_symm ..) fun u => ?_
  rw [smul_bil, Coord.bil_pullback, jac_chart (rad_pos_iff.1 (hm.trans hr)), bil_smul_smul,
    inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 hm.ne'), kerr_eq]
  simpa only [tx_sp] using! (view hR hm hr).bil_eq (u 0) (sp u)

lemma ricci_small [BLTheory] [CurvatureAPI] (ha : rad a < m)
    (hr : m < rad (sp x - z)) :
    Coord.ricci (kerr m z a) x = 0 := by
  have hm := (rad_nonneg a).trans_lt ha
  obtain ⟨F, hf⟩ := frame a
  have e : kerr m z a =ᶠ[𝓝 x] m^2 • Coord.pullback (chart F m z) (bl (rad a / m)) := by
    have hc : Continuous (fun x : V 4 => rad (sp x - z)) :=
      continuous_rad.comp (continuous_sp.sub continuous_const)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hr)] with y hy
    exact (chart_pull hf hm hy).symm
  have hn : (jacmat (chart F m z) x).det ≠ 0 := by
    have h := (kerr_sliced (a := a) hm.le hr).det_ne
    rw [e.self_of_nhds, Pi.smul_apply, Matrix.det_smul] at h
    exact (pull_det_ne_iff.mp (right_ne_zero_of_mul h)).2
  have he : |rad a / m| < 1 := by
    rw [abs_of_nonneg (div_nonneg (rad_nonneg a) hm.le), div_lt_one hm]
    exact ha
  have hv := view hf hm hr
  have hp : rplus (rad a / m) < srad (chart F m z x) := by
    refine (rplus_le _).trans_lt ?_
    rw [hv.rad_eq, lt_div_iff₀ hv.qpos]
    rarith [(shape_good (a := a) hm.le hr).small]
  have hb := (metric_bl he hp).of_le (s := 2) le_top
  rw [Coord.ricci_congr e, Coord.ricci_smul (pow_ne_zero 2 hm.ne'),
    hb.ricci_pullback (cd_chart _) hn, Coord.pullback, ricci_bl he hp, zero_pull]
  exact rad_pos_iff.1 (hm.trans hr)

end Boyer

/-! ### Joint regularity and continuation -/

section

open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {p : E × V n} {k : ℕ∞ω}

lemma cd_pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → V n → F} (hf : ContDiffAt ℝ k (uncurry f) p)
    (hk : k + 1 ≤ k) (i : Fin n) :
    ContDiffAt ℝ k (fun q => pd i (f q.1) q.2) p := by
  have hf' : ContDiffAt ℝ k (uncurry (fun q : E × V n => f q.1)) (p, p.2) := by
    have := hf.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact this
  exact (hf'.fderiv contDiffAt_snd hk).clm_apply contDiffAt_const

lemma cd_christ {g : E → V n → Mat n n} (hg : ContDiffAt ℝ k (uncurry g) p)
    (hd : (g p.1 p.2).det ≠ 0) (hk : k + 1 ≤ k) :
    ContDiffAt ℝ k (fun q => Coord.christ (g q.1) q.2) p := by
  have hp (i j l : Fin n) := (cd_pd hg hk i).matrix_elem j l
  have hi := hg.matrix_inv hd
  simp only [contDiffAt_pi]
  exact fun i j l => contDiffAt_const.mul (.sum fun b _ =>
    (hi.matrix_elem i b).mul (((hp j l b).add (hp l j b)).sub (hp b j l)))

lemma cd_ricci {g : E → V n → Mat n n} (hg : ContDiffAt ℝ k (uncurry g) p)
    (hd : (g p.1 p.2).det ≠ 0) (hk : k + 1 ≤ k) :
    ContDiffAt ℝ k (fun q => Coord.ricci (g q.1) q.2) p := by
  have hc : ContDiffAt ℝ k (uncurry (fun q => Coord.christ (g q))) p :=
    cd_christ hg hd hk
  have hp := cd_pd hc hk
  have hu : ContDiffAt ℝ k (fun q => Coord.riemannUp (g q.1) q.2) p := by
    simp only [contDiffAt_pi]
    exact fun i j l r =>
      (((hp l).t3 i r j).sub ((hp r).t3 i l j)).add (.sum fun b _ =>
        ((hc.t3 i l b).mul (hc.t3 b r j)).sub ((hc.t3 i r b).mul (hc.t3 b l j)))
  simp only [contDiffAt_matrix, Coord.ricci, Matrix.of_apply]
  exact fun j l => .sum fun i _ => hu.t4 i j i l

end

lemma kerr_ricci [ADS.Kerr.BLTheory] [CurvatureAPI] {m : ℝ} {z a : V 3} {x : V 4}
    (hm : 0 < m) (hr : m < rad (sp x - z)) :
    Coord.ricci (kerr m z a) x = 0 := by
  let f b := Coord.ricci (kerr m z b) x
  have hf : AnalyticOnNhd ℝ f univ := by
    intro b _
    have h0 : ContDiffAt ℝ ω (Function.uncurry (kerr m z)) (b, x) :=
      cd_kerr contDiffAt_const contDiffAt_const contDiffAt_fst contDiffAt_snd hm.le hr
    have h := cd_ricci h0 (kerr_sliced hm.le hr).det_ne le_top
    have := h.comp b (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
    exact this.analyticAt
  have h : f =ᶠ[𝓝 0] 0 := by
    have e : rad (0 : V 3) < m := by rwa [rad_zero]
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds e)] with b hb
    exact Boyer.ricci_small hb hr
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ 0) h (mem_univ a)

/-! ## Changing the slice

In the gluing shell we also use a slice with a tiny tilt. We include its
basic calculus here. In physical space this tilt rolls off before reaching
actual infinity, allowing a rest end.
-/

lemma second_eq [SecondAPI] {g : V 4 → Mat 4 4} {x : V 3}
    (hs : Sliced (g (tx 0 x))) (i j : Fin 3) :
    (Coord.sliceData g 0 x).2 i j =
      sliceLapse (g (tx 0 x)) * Coord.christ g (tx 0 x) 0 i.succ j.succ := by
  simp only [Coord.sliceData, Coord.second, Matrix.of_apply, Coord.acc_tx,
    hs.bil_sliceNormal, neg_mul, neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cd_sliceData [SecondAPI] {g : E → V 4 → Mat 4 4} {p : E × V 3}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (p.1, tx 0 p.2))
    (he : ∀ r y, (g r y).IsSymm) (hs : Sliced (g p.1 (tx 0 p.2))) :
    ContDiffAt ℝ ∞ (fun q => Coord.sliceData (g q.1) 0 q.2) p := by
  have hu : ContDiffAt ℝ ∞ (fun q => (q.1, tx 0 q.2)) p :=
    contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd)
  have h := hg.comp p hu
  have hc := (cd_christ hg hs.det_ne (by simp)).comp p hu
  have hev := h.continuousAt.tendsto.eventually_sliced hs (.of_forall fun _ => he ..)
  have hl : ContDiffAt ℝ ∞ (fun q => sliceLapse (g q.1 (tx 0 q.2))) p := by
    have hp := neg_pos.mpr hs.inv_neg
    exact (((h.matrix_inv hs.det_ne).matrix_elem 0 0).neg.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  have ha : ContDiffAt ℝ ∞ (fun q => (Coord.sliceData (g q.1) 0 q.2).1) p :=
    contDiffAt_matrix.2 fun i j => h.matrix_elem i.succ j.succ
  have hb : ContDiffAt ℝ ∞ (fun q => (Coord.sliceData (g q.1) 0 q.2).2) p := by
    refine contDiffAt_matrix.2 fun i j => (hl.mul (hc.t3 0 i.succ j.succ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    exact second_eq hq i j
  exact ha.prodMk hb

lemma cd_rest [SecondAPI] {p : (ℝ × V 3 × V 3) × V 3}
    (hm : 0 ≤ p.1.1) (hr : p.1.1 < rad (p.2 - p.1.2.1)) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × V 3 × V 3) × V 3 => rest q.1.1 q.1.2.1 q.1.2.2 q.2) p := by
  have hx : p.1.1 < rad (sp (tx 0 p.2) - p.1.2.1) := by rwa [sp_tx]
  let g (q : ℝ × V 3 × V 3) := kerr q.1 q.2.1 q.2.2
  have hc : ContDiffAt ℝ ∞ (fun q : (ℝ × V 3 × V 3) × V 4 =>
      kerr q.1.1 q.1.2.1 q.1.2.2 q.2) (p.1, tx 0 p.2) :=
    cd_kerr contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd contDiffAt_snd hm hx
  exact cd_sliceData (g := g) (p := p) hc (fun _ _ => kerr_symm ..) (kerr_sliced hm hx)

def bend (v x : V 3) : ℝ :=
  Real.smoothTransition (7 - 4 * rad x ^ 2) * (v ⬝ᵥ x)

def bank (v x : V 3) : V 3 := fun i => pd i (bend v) x

lemma cd_bend {v x : E → V 3} {p : E} (hv : ContDiffAt ℝ ∞ v p)
    (hx : ContDiffAt ℝ ∞ x p) : ContDiffAt ℝ ∞ (fun q => bend (v q) (x q)) p := by
  have hr := contDiff_sq_rad.contDiffAt.comp p hx
  have hf : ContDiffAt ℝ ∞ (fun q => 7 - 4 * rad (x q) ^ 2) p :=
    contDiffAt_const.sub (contDiffAt_const.mul hr)
  have hc := Real.smoothTransition.contDiff.contDiffAt.comp p hf
  exact hc.mul (hv.dotProduct hx)

lemma cd_bank {v x : E → V 3} {p : E} (hv : ContDiffAt ℝ ∞ v p)
    (hx : ContDiffAt ℝ ∞ x p) : ContDiffAt ℝ ∞ (fun q => bank (v q) (x q)) p := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry bend) (v p, x p) :=
    cd_bend contDiffAt_fst contDiffAt_snd
  refine contDiffAt_pi.2 fun i => ?_
  have := (cd_pd h (by simp) i).comp p (hv.prodMk hx)
  exact this

lemma bank_flat {x : V 3} (hx : rad x < 6/5) (v : V 3) : bank v x = v := by
  have e : bend v =ᶠ[𝓝 x] fun y => v ⬝ᵥ id y := by
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    change rad y < 6/5 at hy
    rw [bend, Real.smoothTransition.one_of_one_le, one_mul, id_eq]
    rarith [hy, hy * rad_nonneg y]
  ext i
  change pd i (bend v) x = _
  rw [e.pd_eq, pd_dotProduct (differentiableAt_const v) differentiableAt_id,
    pd_const, pd_id, zero_dotProduct, dotProduct_single, mul_one, zero_add]

lemma bank_zero {x v : V 3} (h : v = 0 ∨ 4/3 < rad x) : bank v x = 0 := by
  have e : bend v =ᶠ[𝓝 x] fun _ => 0 := by
    rcases h with rfl|h
    · exact .of_forall fun y => by simp [bend]
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds h)] with y hy
    change 4/3 < rad y at hy
    rw [bend, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rarith [hy, hy * rad_nonneg y]
  ext i
  exact e.pd_eq.trans (pd_const _)

def shear (d : V 3) : Mat 4 4 :=
  1 + Matrix.vecMulVec (tx 1 0) (tx 0 d)

def tilted (t : ℝ) (v : V 3) (x : V 4) : V 4 :=
  tx (x 0 + t^3 * bend v (sp x)) (sp x)

lemma shear_zero : shear 0 = 1 := by simp [shear]

lemma shear_col_zero (d : V 3) :
    (shear d).col 0 = tx 1 0 := by
  funext i
  cases i using Fin.cases <;>
    simp [Matrix.col, shear, Matrix.vecMulVec]

lemma shear_col_succ (d : V 3) (i : Fin 3) :
    (shear d).col i.succ = tx (d i) (Pi.single i 1) := by
  funext j
  cases j using Fin.cases <;>
    simp [Matrix.col, shear, Matrix.one_apply, Pi.single_apply,
      Matrix.vecMulVec, (Fin.succ_ne_zero i).symm]

lemma cd_shear {d : E → V 3} {p : E} (hd : ContDiffAt ℝ ∞ d p) :
    ContDiffAt ℝ ∞ (fun q => shear (d q)) p :=
  contDiffAt_matrix.2 fun _ j => contDiffAt_const.add <|
    contDiffAt_const.mul (contDiffAt_pi.1 (contDiffAt_const.tx hd) j)

lemma cd_tilted (t : ℝ) (v : V 3) (x : V 4) :
    ContDiffAt ℝ ∞ (tilted t v) x :=
  ((contDiffAt_pi.1 contDiffAt_id 0).add
    (contDiffAt_const.mul (cd_bend contDiffAt_const contDiffAt_id.sp))).tx contDiffAt_id.sp

lemma jac_tilted (t : ℝ) (v : V 3) (x : V 4) :
    jacmat (tilted t v) x = shear (t^3 • bank v (sp x)) := by
  have cb : ContDiffAt ℝ ∞ (bend v) (sp x) := cd_bend contDiffAt_const contDiffAt_id
  have db := cb.differentiableAt (by simp)
  have da := (db.comp x (differentiable_sp x)).const_mul (t^3)
  have dt := differentiableAt_pi.1 (differentiableAt_id (𝕜 := ℝ) (x := x)) 0
  ext i j
  rw [jacmat_apply]
  change pd j (fun y => tx (id y 0 + t^3 * ((bend v ∘ sp) y)) (sp y)) x i =
    (shear _).col j i
  rw [pd_tx (dt.fun_add da) (differentiable_sp x), pd_fun_add dt da, pd_apply differentiableAt_id,
    pd_id, pd_const_mul, pd_comp db (differentiable_sp x), pd_sp]
  cases j using Fin.cases with
  | zero => rw [sp_single_zero, map_zero, mul_zero, add_zero, Pi.single_eq_same, shear_col_zero]
  | succ j =>
    rw [sp_single_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, zero_add, shear_col_succ]
    rfl

/-- Spatial profile of the pulled-back spacetime metric. -/
def sheet (m : ℝ) (z a : V 3) (t : ℝ) (v : V 3) (x : V 3) : Mat 4 4 :=
  pull (kerr m z a (tx 0 x)) (shear (t^3 • bank v x))

lemma sheet_symm (m : ℝ) (z a : V 3) (t : ℝ) (v x : V 3) :
    (sheet m z a t v x).IsSymm :=
  (kerr_symm ..).pull _

lemma cd_sheet {m t : E → ℝ} {z a v x : E → V 3} {p : E}
    (hm : ContDiffAt ℝ ∞ m p) (hz : ContDiffAt ℝ ∞ z p) (ha : ContDiffAt ℝ ∞ a p)
    (ht : ContDiffAt ℝ ∞ t p) (hv : ContDiffAt ℝ ∞ v p) (hx : ContDiffAt ℝ ∞ x p)
    (hn : 0 ≤ m p) (hr : m p < rad (x p - z p)) :
    ContDiffAt ℝ ∞ (fun q => sheet (m q) (z q) (a q) (t q) (v q) (x q)) p := by
  have h := cd_kerr hm hz ha ((contDiffAt_const (c := 0)).tx hx) hn (by rwa [sp_tx])
  have j := cd_shear ((ht.pow 3).smul (cd_bank hv hx))
  exact (j.matrix_transpose.matrix_mul h).matrix_mul j

def stationary (g : V 3 → Mat 4 4) := g ∘ sp

lemma sheet_pullback (m : ℝ) (z a : V 3) (t : ℝ) (v : V 3) :
    stationary (sheet m z a t v) = Coord.pullback (tilted t v) (kerr m z a) := by
  funext x
  simp only [stationary, Function.comp_apply, sheet, Coord.pullback, jac_tilted,
    kerr_eq, tilted, sp_tx]

lemma stationary_tx (g : V 3 → Mat 4 4) (x : V 3) :
    stationary g (tx 0 x) = g x := by simp only [stationary, Function.comp_apply, sp_tx]

lemma sheet_geometry [ADS.Kerr.BLTheory] [CurvatureAPI] {m t : ℝ} {z a v x : V 3}
    (hm : 0 < m) (hr : m < rad (x - z)) (hs : Sliced (sheet m z a t v x)) :
    let g := stationary (sheet m z a t v)
    Coord.IsMetricAt 2 g (tx 0 x) ∧ Coord.ricci g (tx 0 x) = 0 := by
  rw [← stationary_tx (sheet m z a t v) x, sheet_pullback] at hs
  have hj := (pull_det_ne_iff.mp hs.det_ne).2
  have h : m < rad (sp (tilted t v (tx 0 x)) - z) := by
    simpa only [tilted, sp_tx] using hr
  have hg := kerr_metric (k := 2) (a := a) hm.le h
  have hd := (cd_tilted t v (tx 0 x)).of_le (show (3 : ℕ∞ω) ≤ ∞ by decide)
  dsimp only
  rw [sheet_pullback]
  refine ⟨hg.pullback hd hj, ?_⟩
  rw [hg.ricci_pullback hd hj, Coord.pullback, kerr_ricci hm h, zero_pull]

def cut (g : V 3 → Mat 4 4) : Data := Coord.sliceData (stationary g) 0

lemma sheet_flat {m t : ℝ} {z a v x : V 3} (h : t = 0 ∨ v = 0 ∨ 4/3 < rad x) :
    sheet m z a t v x = kerr m z a (tx 0 x) := by
  have h0 : t^3 • bank v x = 0 := by
    rcases h with rfl|h
    · simp
    · rw [bank_zero h, smul_zero]
  rw [sheet, h0, shear_zero, pull_one]

lemma cut_flat [SecondAPI] {m t : ℝ} {z a v x : V 3} (h : t = 0 ∨ v = 0 ∨ 4/3 < rad x) :
    cut (sheet m z a t v) x = rest m z a x := by
  have h' : ∀ᶠ y in 𝓝 x, t = 0 ∨ v = 0 ∨ 4/3 < rad y := by
    rcases h with h|h|h
    · exact .of_forall fun _ => .inl h
    · exact .of_forall fun _ => .inr (.inl h)
    · exact (continuous_rad.continuousAt.eventually (lt_mem_nhds h)).mono
        fun _ w => .inr (.inr w)
  have ht : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
    simpa only [sp_tx] using (continuous_sp.tendsto (tx 0 x))
  apply Coord.sliceData_congr
  filter_upwards [ht.eventually h'] with y hy
  rw [stationary, Function.comp_apply, sheet_flat hy, kerr_eq, sp_tx, ← kerr_eq]

lemma cd_cut [SecondAPI] {g : E → V 3 → Mat 4 4} {p : E × V 3}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (he : ∀ r y, (g r y).IsSymm) (hs : Sliced (g p.1 p.2)) :
    ContDiffAt ℝ ∞ (fun q => cut (g q.1) q.2) p := by
  have hg' : ContDiffAt ℝ ∞ (Function.uncurry g) (p.1, sp (tx 0 p.2)) := by
    rw [sp_tx]
    exact hg
  have := hg'.comp (p.1, tx 0 p.2) (contDiffAt_fst.prodMk contDiffAt_snd.sp)
  rw [← stationary_tx (g p.1)] at hs
  exact cd_sliceData (g := fun r => stationary (g r)) this (fun _ _ => he ..) hs

lemma cut_fst (g : V 3 → Mat 4 4) (x : V 3) (i j : Fin 3) :
    (cut g x).1 i j = g x i.succ j.succ := by
  change stationary g (tx 0 x) i.succ j.succ = _
  rw [stationary_tx]

def W (g : V 3 → Mat 4 4) (x : V 3) (i j : Fin 3) : ℝ :=
  pd i (fun y => g y j.succ 0) x +
  pd j (fun y => g y i.succ 0) x

def H (g : V 3 → Mat 4 4) (x : V 3) (i j l : Fin 3) : ℝ :=
  pd i (fun y => g y j.succ l.succ) x +
  pd j (fun y => g y i.succ l.succ) x -
  pd l (fun y => g y i.succ j.succ) x

lemma cut_snd [SecondAPI] {g : V 3 → Mat 4 4} {x : V 3}
    (hg : DifferentiableAt ℝ g x) (hs : Sliced (g x)) (i j : Fin 3) :
    (cut g x).2 i j =
      sliceLapse (g x) * (2⁻¹ * ((g x)⁻¹ 0 0 * W g x i j +
        ∑ l : Fin 3, (g x)⁻¹ 0 l.succ * H g x i j l)) := by
  have hg' : DifferentiableAt ℝ g (sp (tx 0 x)) := by rwa [sp_tx]
  have d0 : pd 0 (stationary g) (tx 0 x) = 0 := by
    rw [stationary, pd_comp hg' (differentiable_sp _), pd_sp, sp_single_zero, map_zero]
  have d (l : Fin 3) : pd l.succ (stationary g) (tx 0 x) = pd l g x := by
    rw [stationary, pd_comp hg' (differentiable_sp _), pd_sp, sp_single_succ, sp_tx]
    rfl
  rw [← stationary_tx g] at hs
  rw [cut, second_eq hs, Coord.christ, Fin.sum_univ_succ]
  simp only [d, d0, Matrix.zero_apply, sub_zero, stationary_tx, W, H, pd_matrix_elem hg]

/-! ### Component formulas -/

namespace Shape

variable (S : Shape) (d : V 3)

def leaned : Mat 4 4 := pull S.metric (shear d)

lemma leaned_time : S.leaned d 0 0 = -1 + S.drag := by
  rw [leaned, pull_apply, shear_col_zero, S.bil_metric]
  simp

lemma leaned_cross (i : Fin 3) :
    S.leaned d i.succ 0 = -d i + S.drag * (d i - S.θ i) := by
  rw [leaned, pull_apply, shear_col_succ, shear_col_zero, S.bil_metric]
  simp

lemma leaned_space (i j : Fin 3) :
    S.leaned d i.succ j.succ =
      -(d i * d j) + S.σ * (1 : Mat 3 3) i j +
      (S.σ / S.Δ - S.σ) * S.n i * S.n j +
      S.θ i * S.θ j +
      S.drag * ((d i - S.θ i) * (d j - S.θ j)) := by
  rw [leaned, pull_apply, shear_col_succ, shear_col_succ, S.bil_metric]
  rw [single_dotProduct]
  simp only [dotProduct_single, mul_one, one_mul, Pi.single_apply, Matrix.one_apply, mul_assoc]

end Shape

lemma sheet_leaned (m : ℝ) (z a : V 3) (t : ℝ) (v x : V 3) :
    sheet m z a t v x = (shape m a (x - z)).leaned (t^3 • bank v x) := by
  rw [sheet, kerr_eq, sp_tx]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Tail
