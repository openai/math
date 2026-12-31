module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Rank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Clock action on toric metrics

Turns spacetime pullback by radial and affine shifts of time and
azimuth into pointwise action on components. Applicable to
`HarborClock.cap` and also horizon versions with different
near-horizon conventions. In particular this avoids unbounded
shifts and their derivatives with respect to parameters when
estimating effects of changing clocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith

open Ax
open scoped Matrix _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable (A B : ℝ)

/-- Clock action on coordinates. -/
def wind (t z : ℝ → ℝ) (p : V 4) : V 4 :=
  rot (B * p 0 + z (srad p)) (tx (A * p 0 + t (srad p)) (sp p))

/-- Frame representing its Jacobian up to an axial rotation.
Final two arguments are radial derivatives. -/
def coframe (p : V 4) (T Z : ℝ) : Mat 4 4 :=
  1 + Matrix.vecMulVec dt ((A - 1) • dt + T • dr p) +
    Matrix.vecMulVec (axis p) (B • dt + Z • dr p)

variable (p : V 4) (T Z : ℝ)

lemma coframe_mulVec (v : V 4) :
    coframe A B p T Z *ᵥ v =
      v + ((A - 1) * v 0 + T * (dr p ⬝ᵥ v)) • dt +
        (B * v 0 + Z * (dr p ⬝ᵥ v)) • axis p := by
  simp only [coframe, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, add_dotProduct,
    smul_dotProduct, dt_dotProduct, smul_eq_mul, Matrix.one_mulVec, op_smul_eq_smul]

lemma coframe_time (v : V 4) :
    (coframe A B p T Z *ᵥ v) 0 = A * v 0 + T * (dr p ⬝ᵥ v) := by
  simp [coframe_mulVec, axis, dt]
  rarith

lemma coframe_radial (v : V 4) :
    dr p ⬝ᵥ coframe A B p T Z *ᵥ v = dr p ⬝ᵥ v := by
  have e : dr p ⬝ᵥ axis p = 0 := by
    simp [dotProduct, Fin.sum_univ_four, axis, dr]
    change -((srad p)⁻¹ * p 1 * p 2) + (srad p)⁻¹ * p 2 * p 1 = 0
    rarith
  rw [coframe_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    e, dotProduct_comm _ dt, dt_dotProduct]
  simp [dr]

lemma coframe_ne (h : A ≠ 0) : (coframe A B p T Z).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,e⟩
  have r : dr p ⬝ᵥ v = 0 := by rw [← coframe_radial A B p T Z, e, dotProduct_zero]
  have c := coframe_time A B p T Z v
  rw [e, r, mul_zero, add_zero] at c
  have vt := (mul_eq_zero.mp c.symm).resolve_left h
  exact hv (by simpa [coframe_mulVec, vt, r] using e)

lemma coframe_shift (t : ℝ) :
    coframe A B (shiftT t p) T Z = coframe A B p T Z := by
  have h : dr (shiftT t p) = dr p := by rw [dr, srad_shiftT, sp_shiftT]; rfl
  rw [coframe, h]; rfl

private lemma dr_rot (z : ℝ) (v : V 4) :
    dr (rot z p) ⬝ᵥ rot z v = dr p ⬝ᵥ v := by
  simp only [dr, srad_rot, dotProduct, Fin.sum_univ_four, tx_zero, zero_mul, zero_add]
  let c := Real.cos z
  let s := Real.sin z
  let r := (srad p)⁻¹
  change
    r * (c*p 1 - s*p 2) * (c*v 1 - s*v 2) +
    r * (s*p 1 + c*p 2) * (s*v 1 + c*v 2) +
    r * p 3 * v 3 =
    r * p 1 * v 1 + r * p 2 * v 2 + r * p 3 * v 3
  have eq : s^2 + c^2 = 1 := Real.sin_sq_add_cos_sq z
  rarith [eq * (r * (p 1 * v 1 + p 2 * v 2))]

lemma coframe_rot (z : ℝ) :
    coframe A B (rot z p) T Z * rotM z = rotM z * coframe A B p T Z := by
  have t : rot z dt = dt := by simp [rot, dt]
  have y : rot z (axis p) = axis (rot z p) := by
    simp only [rot, axis, vec4_0, vec4_1, vec4_2, vec4_3]
    congr 1 <;> rarith
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, rotM_mulVec, coframe_mulVec, dr_rot,
    ← Matrix.mulVec_mulVec, coframe_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, rotM_mulVec, t, y]
  rfl

variable {n : ℕ∞ω}

/-- Joint smoothness at positive radii. -/
lemma cd_coframe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a b t z : E → ℝ} {q : E → V 4}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (hq : ContDiffAt ℝ n q x) (hr : 0 < srad (q x))
    (ht : ContDiffAt ℝ n t x) (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun x => coframe (a x) (b x) (q x) (t x) (z x)) x := by
  have h := (contDiffAt_dr hr).comp x hq
  have row₁ := ((ha.sub (contDiffAt_const (c := 1))).smul (contDiffAt_const (c := dt))).add
    (ht.smul h)
  have row₂ := (hb.smul (contDiffAt_const (c := dt))).add (hz.smul h)
  exact contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp row₁ j))).add
      ((contDiffAt_pi.mp (contDiff_axis.contDiffAt.comp x hq) i).mul (contDiffAt_pi.mp row₂ j))

/-! ## Coordinate changes -/

lemma srad_wind (t z : ℝ → ℝ) : srad (wind A B t z p) = srad p := by
  rw [wind, srad_rot, srad, sp_tx]

variable {p T Z} {t z : ℝ → ℝ}

lemma cd_wind (hp : 0 < srad p)
    (ht : ContDiffAt ℝ n t (srad p)) (hz : ContDiffAt ℝ n z (srad p)) :
    ContDiffAt ℝ n (wind A B t z) p := by
  let f (q : ℝ × V 4) := rot q.1 q.2
  have cf : ContDiff ℝ n f := contDiff_rot contDiff_fst contDiff_snd
  have c : ContDiffAt ℝ n (fun p : V 4 => p 0) p := (contDiff_apply ..).contDiffAt
  exact cf.contDiffAt.comp (f := fun p =>
    (B * p 0 + z (srad p), tx (A * p 0 + t (srad p)) (sp p))) p
    (((contDiffAt_const.mul c).add (hz.comp p (contDiffAt_srad hp))).prodMk
      (((contDiffAt_const.mul c).add (ht.comp p (contDiffAt_srad hp))).tx contDiff_sp.contDiffAt))

private lemma deriv_wind {p : ℝ → V 4} {x : ℝ} {v : V 4} (hd : HasDerivAt p v x)
    (hp : 0 < srad (p x)) (ht : HasDerivAt t T (srad (p x))) (hz : HasDerivAt z Z (srad (p x))) :
    HasDerivAt (fun s => wind A B t z (p s))
      (rot (B * p x 0 + z (srad (p x))) (coframe A B (p x) T Z *ᵥ v)) x := by
  have r := ((contDiffAt_srad hp).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hd
  rw [fderiv_srad hp] at r
  have d := hasDerivAt_pi.mp hd
  have h := ((d 0).const_mul B).add (hz.comp x r)
  rw [coframe_mulVec, hasDerivAt_pi]
  intro i
  fin_cases i
  · refine (((d 0).const_mul A).add (ht.comp x r)).congr_deriv ?_
    simp [rot, axis, dt]; rarith
  · refine ((h.cos.mul (d 1)).sub (h.sin.mul (d 2))).congr_deriv ?_
    simp [rot, axis, dt]; rarith
  · refine ((h.sin.mul (d 1)).add (h.cos.mul (d 2))).congr_deriv ?_
    simp [rot, axis, dt]; rarith
  · refine (d 3).congr_deriv ?_
    simp [rot, axis, dt]

lemma jac_wind (hp : 0 < srad p)
    (ht : ContDiffAt ℝ 1 t (srad p)) (hz : ContDiffAt ℝ 1 z (srad p)) :
    jacmat (wind A B t z) p =
      rotM (B * p 0 + z (srad p)) * coframe A B p (deriv t (srad p)) (deriv z (srad p)) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : V 4) = v
  rw [← Matrix.mulVec_mulVec, rotM_mulVec, jacmat_mulVec]
  let q (s : ℝ) := p + s • v
  have e : q 0 = p := by simp [q]
  have h : HasDerivAt q v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  rw [← e] at hp ht hz ⊢
  exact ((((cd_wind A B hp ht hz).differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt 0 h).unique
    (deriv_wind A B h hp (ht.differentiableAt one_ne_zero).hasDerivAt
      (hz.differentiableAt one_ne_zero).hasDerivAt)

lemma wind_ne (ha : A ≠ 0) (hp : 0 < srad p)
    (ht : ContDiffAt ℝ 1 t (srad p)) (hz : ContDiffAt ℝ 1 z (srad p)) :
    (jacmat (wind A B t z) p).det ≠ 0 := by
  rw [jac_wind A B hp ht hz, Matrix.det_mul, det_rotM, one_mul]
  exact coframe_ne A B p _ _ ha

lemma pull_wind (k : Rank) (hp : 0 < srad p)
    (ht : ContDiffAt ℝ 1 t (srad p)) (hz : ContDiffAt ℝ 1 z (srad p))
    {g : V 4 → k.R}
    (hs : ∀ q, srad q = srad p → StationaryAt g q)
    (ha : ∀ z, k.pull (rotM z) (g (rot z p)) = g p) :
    k.pull (jacmat (wind A B t z) p) (g (wind A B t z p)) =
      k.pull (coframe A B p (deriv t (srad p)) (deriv z (srad p))) (g p) := by
  let c := B * p 0 + z (srad p)
  have e : wind A B t z p = shiftT (A * p 0 + t (srad p) - p 0) (rot c p) := by
    rw [wind, ← rot_shiftT, shiftT, add_sub_cancel]
  rw [jac_wind A B hp ht hz, Rank.pull_mul, e, hs _ (srad_rot ..)]
  rw [show B * p 0 + z (srad p) = c from rfl, ha]

variable {g : V 4 → Mat 4 4}

lemma toric_iff : ToricAt g p ↔
    StationaryAt g p ∧ ∀ z, Rank.m.pull (rotM z) (g (rot z p)) = g p := by
  have e (z) (G : Mat 4 4) : rotM z * G * (rotM z)ᵀ = Rank.m.pull (rotM z)ᵀ G := by
    rw [Rank.pull_m, Matrix.transpose_transpose]
  constructor
  · intro h
    refine ⟨h.time, fun z => ?_⟩
    rw [h.axial z, e, ← Rank.pull_mul, transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero,
      Rank.pull_one]
  · intro h
    refine ⟨h.1, fun z => ?_⟩
    rw [e, ← h.2 z, ← Rank.pull_mul, transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero,
      Rank.pull_one]

lemma pull_wind_m (hp : 0 < srad p)
    (ht : ContDiffAt ℝ 1 t (srad p)) (hz : ContDiffAt ℝ 1 z (srad p))
    (hg : ∀ q, srad q = srad p → ToricAt g q) :
    Rank.m.pull (jacmat (wind A B t z) p) (g (wind A B t z p)) =
      Rank.m.pull (coframe A B p (deriv t (srad p)) (deriv z (srad p))) (g p) :=
  pull_wind A B .m hp ht hz (fun q h => (hg q h).time) (toric_iff.mp (hg p rfl)).2

lemma toric_coframe (hg : ToricAt g p) {k : V 4 → Mat 4 4}
    (h : ∀ q, srad q = srad p → k q = Rank.m.pull (coframe A B q T Z) (g q)) :
    ToricAt k p := by
  rw [toric_iff] at *
  constructor
  · intro t
    rw [h _ (srad_shiftT ..), h p rfl, coframe_shift, hg.1]
  · intro z
    rw [h _ (srad_rot ..), h p rfl, ← Rank.pull_mul, coframe_rot, Rank.pull_mul, hg.2]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart
