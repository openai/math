module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Disk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Projective
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Tractor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoCartanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric

/-!
# Infinitesimal symmetries in the empty model

Here we supply `DiskAPI`, using an ambient calculation (adding an extra
spatial coordinate for AdS to the ambient space used for the boundary).
The main infinitesimal identity is `lie_projective` in `Projective`.
This gives conformal Killing fields for the compact metric. Also
`dz_field`: derivative of height equals height times infinitesimal
scaling rate. We give their expression also in collar coordinates
and identify the generators acting as translations in diamond coordinates.

`CanvasAPI`: Killing fields in launch coordinates. Key step
`field_rigid` (all ten generators distinguished on a time slice of the wall).

`TractorAPI`: same generators represented by adjoint tractor fields.
Key step `embed_genAt` (under ambient trivialization they act by the
original generators).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped RealArith VRing

open scoped _root_.Matrix _root_.ContDiff
open scoped FastInstances
open Real

section Block

/-- Add a single coordinate, first. -/
def widen {n} (a : ℝ) (g : Mat n n) : Mat (n+1) (n+1) :=
  Matrix.of (Fin.cons (tx a 0) (fun i => tx 0 (g i)))

variable {n : ℕ}

lemma dot_tx (a b : ℝ) (x y : V n) :
    tx a x ⬝ᵥ tx b y = a*b + x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succ]

lemma widen_tx (a : ℝ) (g : Mat n n) (b : ℝ) (x : V n) :
    widen a g *ᵥ tx b x = tx (a * b) (g *ᵥ x) := by
  funext i
  cases i using Fin.cases <;> simp [Matrix.mulVec, widen, dot_tx]

lemma widen_mul (a b : ℝ) (f g : Mat n n) :
    widen a f * widen b g = widen (a*b) (f*g) := by
  apply bil_ext
  intro v w
  rw [← tx_sp w, bil, bil, ← Matrix.mulVec_mulVec]
  rw [widen_tx, widen_tx, widen_tx, Matrix.mulVec_mulVec, mul_assoc]

lemma transpose_widen (a : ℝ) (g : Mat n n) :
    (widen a g)ᵀ = widen a gᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

lemma neg_widen (a : ℝ) (g : Mat n n) : -widen a g = widen (-a) (-g) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [widen]

end Block

def sig6 := widen 1 sig

def gen6 (x) := widen 0 (gen x)

lemma gen6_skew (x) : sig6 * gen6 x = -(gen6 x)ᵀ * sig6 := by
  rw [sig6, gen6, transpose_widen, neg_widen, widen_mul, widen_mul, gen_skew,
    neg_zero, zero_mul, one_mul]

lemma sig6_symm : sig6.IsSymm := by
  rw [Matrix.IsSymm, sig6, transpose_widen, sig, Matrix.diagonal_transpose]

lemma bil_sig6 (z w : ℝ) (x y : V 5) :
    bil sig6 (tx z x) (tx w y) =
      z*w + (-(x 0*y 0 + x 1*y 1) + space x ⬝ᵥ space y) := by
  rw [sig6, bil, widen_tx, dot_tx, one_mul, ← bil_sig, bil]

section Differential

def cone (p : V 4) := tx (defZ p) (lift (p 0) (pos p))

lemma smooth_z : ContDiff ℝ ∞ defZ :=
  ((sph.contDiff_factor _).comp contDiff_id.sp).sub contDiff_const

lemma smooth_pos : ContDiff ℝ ∞ pos :=
  ((sph.contDiff_factor _).comp contDiff_id.sp).smul contDiff_id.sp

lemma smooth_cone : ContDiff ℝ ∞ cone :=
  smooth_z.tx (smooth_lift.comp ((contDiff_apply ℝ ℝ 0).prodMk smooth_pos))

def dz (p v : V 4) := -(sph.factor (sp p) ^ 2 * (sp p ⬝ᵥ sp v))

def dp (p v : V 4) := sph.factor (sp p) • sp v + dz p v • sp p

lemma d_factor (p v) :
    HasDerivAt (fun s => sph.factor (sp (testLine p v s))) (dz p v) 0 := by
  have h := (sph.differentiableAt_factor _).hasFDerivAt.comp_hasDerivAt _ (d_test p v).sp
  simpa only [test_zero, sph.fderiv_factor] using! h

lemma d_pos (p v) : HasDerivAt (pos ∘ testLine p v) (dp p v) 0 := by
  simpa only [test_zero] using! (d_factor p v).smul (d_test p v).sp

lemma d_z (p v) : HasDerivAt (defZ ∘ testLine p v) (dz p v) 0 :=
  (d_factor p v).sub_const 1

lemma d₀ (p v : V 4) : HasDerivAt (fun s => testLine p v s 0) (v 0) 0 :=
  hasDerivAt_pi.mp (d_test p v) 0

lemma d_cone (p v) : fderiv ℝ cone p v =
    tx (dz p v) (tx (-sin (p 0) * v 0) (tx (cos (p 0) * v 0) (dp p v))) := by
  apply (deriv_test ((smooth_cone.differentiable (by decide)) p) v).unique
  simpa only [test_zero] using!
    (d_z p v).tx ((d₀ p v).cos.tx ((d₀ p v).sin.tx (d_pos p v)))

lemma factor_mul (x : V 3) : sph.factor x * (1+x ⬝ᵥ x) = 2 :=
  div_mul_cancel₀ _ (sph.one_add_dot_pos x).ne'

lemma spatial_dot (p v w) :
    dz p v * dz p w + dp p v ⬝ᵥ dp p w =
      sph.factor (sp p)^2 * (sp v ⬝ᵥ sp w) := by
  simp only [dp, dz, add_dotProduct, smul_dotProduct, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (sp v) (sp p)]
  rarith [factor_mul (sp p) * (sph.factor (sp p)^3 * (sp p ⬝ᵥ sp v) * (sp p ⬝ᵥ sp w))]

lemma spatial_orth (p v) :
    defZ p * dz p v + pos p ⬝ᵥ dp p v = 0 := by
  simp only [dp, dz, pos, defZ, smul_dotProduct, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  rarith [factor_mul (sp p) * (sph.factor (sp p)^2 * (sp p ⬝ᵥ sp v))]

private lemma time_one (a b : ℝ) (x : V 3) : tx a (tx b x) 1 = b := rfl

lemma cone_pull (p) : pull sig6 (jacmat cone p) = bg p := by
  apply bil_ext
  intro v w
  simp only [bil_pull, jacmat_mulVec, d_cone, bil_sig6, tx_zero, time_one,
    space, sp_tx, bil_bg]
  rarith [spatial_dot p v w, Real.sin_sq_add_cos_sq (p 0) * (v 0 * w 0)]

lemma cone_orth (p v) : bil sig6 (cone p) (fderiv ℝ cone p v) = 0 := by
  rw [d_cone, cone, lift, bil_sig6]
  simp only [tx_zero, time_one, space, sp_tx]
  rarith [spatial_orth p v]

end Differential

section Generator

lemma rate_formula (x p) :
    rate x p = -(sph.factor (sp p) * (x.coeff (p 0) ⬝ᵥ sp p)) := by
  rw [rate, pos, dotProduct_smul, smul_eq_mul]

lemma field_z (x p) : dz p (field x p) = rate x p * defZ p := by
  simp only [dz, field, sp_tx, dotProduct_sub, dotProduct_add,
    dot_cross_self, dotProduct_smul, smul_eq_mul, defZ, rate_formula]
  rw [dotProduct_comm (sp p) (x.coeff _)]
  rarith [factor_mul (sp p) * (sph.factor (sp p) * (x.coeff (p 0) ⬝ᵥ sp p))]

lemma field_pos (x p) :
    dp p (field x p) =
      crossProduct x.2.1 (pos p) + x.coeff (p 0) + rate x p • pos p := by
  rw [dp, field_z, field, pos, LinearMap.map_smul]
  funext i
  simp only [sp_tx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    defZ, rate_formula]
  rarith [factor_mul (sp p) * x.coeff (p 0) i]

lemma field_cos (x p) :
    -sin (p 0) * field x p 0 =
      (-x.1 * sin (p 0) + x.2.2.1 ⬝ᵥ pos p) + rate x p * cos (p 0) := by
  simp only [field, tx_zero, rate, ChargeVec.coeff, ChargeVec.coeff',
    add_dotProduct, smul_dotProduct, smul_eq_mul]
  rarith [Real.sin_sq_add_cos_sq (p 0) * (x.2.2.1 ⬝ᵥ pos p)]

lemma field_sin (x p) :
    cos (p 0) * field x p 0 =
      (x.1 * cos (p 0) + x.2.2.2 ⬝ᵥ pos p) + rate x p * sin (p 0) := by
  simp only [field, tx_zero, rate, ChargeVec.coeff, ChargeVec.coeff',
    add_dotProduct, smul_dotProduct, smul_eq_mul]
  rarith [Real.sin_sq_add_cos_sq (p 0) * (x.2.2.2 ⬝ᵥ pos p)]

lemma field_cone (x p) :
    induced cone (field x) p = gen6 x *ᵥ cone p + rate x p • cone p := by
  rw [induced, d_cone, cone, gen6, widen_tx, gen_mulVec, field_z, field_cos,
    field_sin, field_pos]
  simp only [infAct, lift, tx_zero, time_one, space, sp_tx, ← tx_smul, ← tx_add,
    zero_mul, zero_add, ChargeVec.coeff, add_assoc]

lemma smooth_rate (x) : ContDiff ℝ ∞ (rate x) :=
  (((smooth_coeff x).comp (contDiff_apply ℝ ℝ 0)).dotProduct smooth_pos).neg

lemma isCK_field (x p) :
    ContDiffAt ℝ ∞ (field x) p ∧ lie bg (field x) p = (2 * rate x p) • bg p := by
  have eq : Coord.pullback cone (fun _ => sig6) = bg := funext cone_pull
  simpa only [eq, cone_pull] using
    lie_projective _ _ (gen6_skew x) (smooth_cone.contDiffAt (x := p))
      (smooth_rate x).contDiffAt (by rw [cone_pull]; exact (sliced_bg p).det_ne)
      (cone_orth p) (fun v => (bil_comm sig6_symm _ _).trans (cone_orth p v))
      (Filter.Eventually.of_forall (field_cone x))

lemma dz_field (x p) :
    fderiv ℝ defZ p (field x p) = rate x p * defZ p :=
  ((deriv_test (smooth_z.differentiable (by decide) p) (field x p)).unique
    (d_z p _)).trans (field_z x p)

end Generator

section Diamond

lemma smooth_scale : ContDiff ℝ ∞ scale :=
  (contDiff_apply ℝ ℝ 0).cos.sub (contDiff_pi.mp smooth_pos 2)

private lemma four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

lemma smooth_numer : ContDiff ℝ ∞ numer := by
  apply contDiff_pi.mpr
  apply four
  · exact (contDiff_apply ℝ ℝ 0).sin
  · exact contDiff_pi.mp smooth_pos 0
  · exact contDiff_pi.mp smooth_pos 1
  · exact smooth_z

private lemma d_scale (v p) :
    HasDerivAt (scale ∘ testLine p (field (trans v) p)) (rate (trans v) p * scale p) 0 := by
  have h := (d₀ p (field (trans v) p)).cos.sub
    (hasDerivAt_pi.mp (d_pos p (field (trans v) p)) 2)
  simp only [test_zero, field_cos, field_pos] at h
  convert! h using 1
  simp [trans, ChargeVec.coeff, cross_apply, scale, dotProduct, Fin.sum_univ_three]
  ring

private lemma d_numer_aux (p v) :
    HasDerivAt (numer ∘ testLine p v)
      ![cos (p 0) * v 0, dp p v 0, dp p v 1, dz p v] 0 := by
  apply hasDerivAt_pi.mpr
  apply four
  · simpa only [test_zero] using! (d₀ p v).sin
  · exact hasDerivAt_pi.mp (d_pos p v) 0
  · exact hasDerivAt_pi.mp (d_pos p v) 1
  · exact d_z p v

private lemma d_numer (v p) :
    HasDerivAt (numer ∘ testLine p (field (trans v) p))
      (rate (trans v) p • numer p + scale p • ![v 0, v 1, v 2, 0]) 0 := by
  convert d_numer_aux p (field (trans v) p) using 1
  rw [field_sin, field_pos, field_z]
  apply funext
  apply four <;>
    simp [trans, ChargeVec.coeff, cross_apply, scale, numer, dotProduct, Fin.sum_univ_three] <;> ring

lemma dcoord (v) {p} (hp : scale p ≠ 0) :
    fderiv ℝ (fun y => (scale y)⁻¹ • numer y) p (field (trans v) p) =
      ![v 0, v 1, v 2, 0] := by
  have c : DifferentiableAt ℝ (fun y => (scale y)⁻¹ • numer y) p :=
    ((smooth_scale.differentiable (by decide) p).inv hp).smul
      (smooth_numer.differentiable (by decide) p)
  have hn : (scale ∘ testLine p (field (trans v) p)) 0 ≠ 0 := by
    simpa only [Function.comp_apply, test_zero]
  rw [(deriv_test c _).unique (((d_scale v p).inv hn).smul (d_numer v p))]
  funext i
  simp only [Pi.inv_apply, Function.comp_apply, test_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

end Diamond

section Collar

open Collar

lemma block_vec (a b : ℝ) (u v w : V 3) (M : Mat 3 3) :
    block a u v M *ᵥ tx b w = tx (a*b + u ⬝ᵥ w) (b • v + M *ᵥ w) := by
  funext i
  cases i using Fin.cases
  · exact dot_tx _ _ _ _
  · rw [Matrix.mulVec, block_succ, tx_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm b]
    exact dot_tx _ _ _ _

lemma frame_vec (y : ℝ) (w : V 3) (b : ℝ) (v : V 3) :
    frame y w *ᵥ tx b v = tx (w ⬝ᵥ v)
      ((b * slope y) • w + Collar.rad y • (v - (w ⬝ᵥ v) • w)) := by
  rw [frame, block_vec, smul_smul, zero_mul, zero_add, Collar.proj, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, nn, Matrix.vecMulVec_mulVec]
  rw [show MulOpposite.op (w ⬝ᵥ v) • w = (w ⬝ᵥ v) • w from funext fun i => mul_comm ..]

def rho (y : ℝ) := (1 - y^2/4)/co y

lemma w_slide (x y t) {w : V 3} (hw : w ⬝ᵥ w = 1) :
    w ⬝ᵥ slide x y t w = x.1 + rho y * (x.coeff' t ⬝ᵥ w) := by
  simp only [slide, dotProduct_add, dotProduct_smul, dot_cross_self, hw,
    smul_eq_mul, depth, rho]
  rw [dotProduct_comm w]
  ring

lemma field_pt (x) {y : ℝ} (hy : |y| < 2) {w : V 3} (hw : w ⬝ᵥ w = 1) (t) :
    field x (pt y t w) = frame y w *ᵥ tx (y * depth x t w) (slide x y t w) := by
  let r := Collar.rad y
  have hy' := abs_lt.mp hy
  have hpos : 0 < 2 + y := by rarith [hy'.1]
  have hdiff : 0 < 1 - y^2/4 := by rarith [hy'.1 * hy'.2]
  have e₁ : r * (rho y)⁻¹ = (1+r^2)/2 := by
    have : 0 < 4 - y^2 := by rarith [hdiff]
    unfold r Collar.rad rho co
    field_simp
    ring
  have e₂ : y * slope y + (1+r^2)/2 = r^2 := by
    unfold r Collar.rad Collar.slope
    field_simp
    ring
  have norm : (r • w) ⬝ᵥ (r • w) = r^2 := by
    rw [smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, mul_one, sq]
  have e₃ : sph.factor (r • w) * r = rho y := by
    have hn : 0 < rho y := by unfold rho co; positivity
    apply mul_right_cancel₀ (inv_ne_zero hn.ne')
    rw [mul_assoc, e₁, mul_inv_cancel₀ hn.ne', sph.factor, norm]
    field_simp
  rw [frame_vec, w_slide _ _ _ hw, show pt y t w = tx t (r • w) from rfl]
  simp only [field, pos, tx_zero, sp_tx, norm, smul_smul, e₃, dotProduct_smul,
    smul_eq_mul, LinearMap.map_smul]
  congr 1
  funext i
  simp only [slide, depth, show (1-y^2/4)/co y = rho y from rfl,
    show Collar.rad y = r from rfl, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rarith [e₁ * (x.coeff t i - (x.coeff t ⬝ᵥ w) * w i), e₂ * ((x.coeff t ⬝ᵥ w) * w i)]

end Collar

theorem mkDiskAPI : DiskAPI where
  contDiff_field _ := contDiff_iff_contDiffAt.mpr fun p => (isCK_field _ p).1
  contDiff_rate := smooth_rate
  field_period b p := by
    simp [field, pos, sp_add, ChargeVec.coeff, ChargeVec.coeff']
  rate_period b p := by
    simp [rate, pos, sp_add, ChargeVec.coeff]
  dz_field := dz_field
  lie_field b p := (isCK_field b p).2
  field_pt := field_pt
  slide_even _ _ _ _ := by simp [slide, Collar.co]
  dscale v p :=
    (deriv_test (smooth_scale.differentiable (by decide) p) _).unique (d_scale v p)
  dnumer v p :=
    (deriv_test (smooth_numer.differentiable (by decide) p) _).unique (d_numer v p)
  dcoord := dcoord

section Rigidity

open ChargeVec

lemma linear_field (p) : IsLinearMap ℝ (fun x => field x p) := by
  constructor
  · intro x y
    simp only [field, coeff, coeff', Prod.fst_add, Prod.snd_add, smul_add,
      map_add, LinearMap.add_apply, add_dotProduct, ← tx_add]
    congr 1
    · rarith
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rarith
  · intro r x
    simp only [field, coeff, coeff', Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, smul_dotProduct, map_smul, LinearMap.smul_apply,
      ← tx_smul, smul_eq_mul]
    congr 1
    · rarith
    · funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rarith

private lemma vanishes_radial (v : V 3)
    (h : ∀ n : V 3, n ⬝ᵥ n = 1 → v = (v ⬝ᵥ n) • n) : v = 0 := by
  funext i
  obtain ⟨j,hj⟩ := exists_ne i
  rw [h (Pi.single j 1) (by simp)]
  simp [hj.symm]

lemma field_rigid (x : ChargeVec)
    (h : ∀ n : V 3, n ⬝ᵥ n = 1 → field x (tx 0 n) = 0) : x = 0 := by
  rcases x with ⟨a,b,u,v⟩
  have test (n : V 3) (hn : n ⬝ᵥ n = 1) :
      a + v ⬝ᵥ n = 0 ∧ crossProduct b n + u = (u ⬝ᵥ n) • n := by
    have e := h n hn
    norm_num [field, coeff, coeff', pos, sph.factor, hn] at e
    exact ⟨congrFun e 0, sub_eq_zero.mp (by simpa using congrArg sp e)⟩
  have zero (n : V 3) (hn : n ⬝ᵥ n = 1) :
      a = 0 ∧ v ⬝ᵥ n = 0 ∧ crossProduct b n = 0 := by
    obtain ⟨e,f⟩ := test n hn
    obtain ⟨g,k⟩ := test (-n) (by simpa using hn)
    rw [dotProduct_neg] at g
    rw [map_neg, dotProduct_neg, neg_smul_neg] at k
    refine ⟨by rarith [e,g], by rarith [e,g], ?_⟩
    exact neg_eq_self.mp (add_right_cancel (k.trans f.symm))
  refine Prod.ext (zero (Pi.single 0 1) (by simp)).1 (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply vanishes_radial b
    intro n hn
    have e := cross_cross_eq_smul_sub_smul b n n
    rw [(zero n hn).2.2, hn, one_smul, map_zero, LinearMap.zero_apply] at e
    exact (sub_eq_zero.mp e.symm).symm
  · apply vanishes_radial u
    intro n hn
    simpa only [(zero n hn).2.2, zero_add] using (test n hn).2
  · change v = 0
    funext i
    simpa only [dotProduct_single, mul_one, Pi.zero_apply] using (zero (Pi.single i 1) (by simp)).2.1

end Rigidity

section Launch
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

theorem of_stereo (F : V 4 → V 4)
    (cd : ∀ {p}, rad (sp p) < π → ContDiffAt ℝ ∞ F p)
    (hd : ∀ {p}, rad (sp p) < π → (jacmat F p).det ≠ 0)
    (hg : ∀ {p}, rad (sp p) < π → Coord.pullback F bg p = Canvas.emptyMetric p)
    (hz : ∀ {p}, rad (sp p) < π → defZ (F p) = Canvas.factor 1 p)
    (he : ∀ n : V 3, n ⬝ᵥ n = 1 →
      ∃ p : V 4, p 0 = 0 ∧ rad (sp p) = π / 2 ∧ F p = tx 0 n) :
    CanvasAPI := by
  let e : V 10 ≃ₗ[ℝ] ChargeVec := LinearEquiv.ofFinrankEq _ _ (by
    simp [ChargeVec, V, Module.finrank_prod])
  let Y (b) (p) := (jacmat F p)⁻¹ *ᵥ field (e b) (F p)
  have lin : IsLinearMap ℝ Y := by
    constructor
    · intro x y; funext p
      simp only [Pi.add_apply, Y, map_add]
      rw [(linear_field _).map_add, Matrix.mulVec_add]
    · intro r x; funext p
      simp only [Pi.smul_apply, Y, map_smul]
      rw [(linear_field _).map_smul, Matrix.mulVec_smul]
  have acts (b) {p} (hp : rad (sp p) < π) :
      fderiv ℝ F p (Y b p) = field (e b) (F p) := by
    dsimp only [Y]
    rw [← jacmat_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd hp)), Matrix.one_mulVec]
  refine ⟨lin.mk' _, fun b => rate (e b) ∘ F, ?_, ?_⟩
  · intro b p hp
    change ContDiffAt ℝ ∞ (Y b) p ∧ _ ∧ lie _ (Y b) p = _ ∧
      fderiv ℝ _ p (Y b p) = _
    have cf := cd hp
    have cx := (isCK_field (e b) (F p)).1
    have cy : ContDiffAt ℝ ∞ (Y b) p :=
      ((cf.jacmat (by decide)).matrix_inv (hd hp)).matrix_mulVec (cx.comp _ cf)
    have near : ∀ᶠ q in 𝓝 p, rad (sp q) < π :=
      (continuous_rad.comp continuous_id.sp).continuousAt.eventually (gt_mem_nhds hp)
    have gg : Coord.pullback F bg =ᶠ[𝓝 p] Canvas.emptyMetric := near.mono fun _ => @hg _
    have zz : defZ ∘ F =ᶠ[𝓝 p] Canvas.factor 1 := near.mono fun _ => @hz _
    have yy : induced F (Y b) =ᶠ[𝓝 p] field (e b) ∘ F :=
      near.mono fun _ h => acts b h
    refine ⟨cy, (smooth_rate _).contDiffAt.comp _ cf, ?_, ?_⟩
    · rw [← lie_congr gg, lie_pullback cf (contDiff_bg ∞).contDiffAt
        (cy.differentiableAt (by decide)) (cx.differentiableAt (by decide)) yy,
        (isCK_field _ _).2, smul_pull, ← hg hp]
      rfl
    · rw [← zz.fderiv_eq, fderiv_comp _ (smooth_z.differentiable (by decide) _)
        (cf.differentiableAt (by decide)), ContinuousLinearMap.comp_apply, acts b hp,
        dz_field, hz hp]
      rfl
  · intro b hb
    apply e.injective
    rw [map_zero]
    apply field_rigid
    intro n hn
    obtain ⟨p,a,c,d⟩ := he n hn
    have hp : rad (sp p) < π := by rw [c]; rarith [Real.pi_pos]
    rw [← d, ← acts b hp, show Y b p = 0 from hb p a c, map_zero]

end Launch

section Tractor

open CEFE ESU
open scoped FastInstances.Normed

/-- Infinitesimal ambient action, fixing last axis. -/
def ambientAct (x : ChargeVec) (z : Ambient) : Ambient :=
  let (a,b,u,v) := x
  let y := imQ z.2
  (arr2 (-a * z.1 1 + dot u y) (a * z.1 0 + dot v y),
    packQ (cross3 b y + z.1 0 • u + z.1 1 • v) 0)

lemma pack (q : S3) : dot (imQ q.1) (imQ q.1) + reQ q.1 * reQ q.1 = 1 := by
  simpa only [dot, sum3_eq, dotProduct] using (dot_Q q.1 q.1).symm.trans q.2

lemma embed_genAt (x p I) :
    embed p ((genAt x p).act I) = ambientAct x (embed p I) := by
  simp only [embed, S3.basisAt, genAt, mulQ, dotProduct, Fin.sum_univ_three]
  vring_mod [pack p.2, Real.sin_sq_add_cos_sq p.1, I, x]

lemma compact_e (a b p) : (genAt (a, b, 0, 0) p).e = compactField a b p := by
  simp only [genAt, dotProduct, Fin.sum_univ_three]
  vring

lemma compact_rot (a b p) :
    genAt (a, b, 0, 0) p =
      (∑ i, compactField a b p i • ESU.A₀ i) + rotSlot b := by
  simp only [genAt, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]
  vring

lemma gen_linear (p) : IsLinearMap ℝ (fun x => genAt x p) := by
  constructor
  · intro a b
    simp only [genAt, dotProduct, Fin.sum_univ_three]
    vring_mod [a,b]
  · intro r a
    simp only [genAt, dotProduct, Fin.sum_univ_three]
    vring_mod [a]

lemma gen_inversion (x p) :
    genAt x (inversion p) = genAt (theta x) (mirror p) := by
  simp only [genAt, dotProduct, Fin.sum_univ_three]
  vring_mod [x]

variable [GeoCart]

lemma gen_stab (x p) : (genAt x p).act (ESU.I₀ p) = 0 := by
  apply (embed_bijective p).1
  rw [embed_genAt, embed_I₀, (embed_linear p).map_zero]
  vring

lemma par_gen (x p) : par p (genAt x p) = genAt x basePt := by
  apply GeoCart.act_injective
  funext I
  obtain ⟨J, rfl⟩ := (parT p).surjective I
  apply (embed_bijective basePt).1
  rw [par_act, embed_parT, embed_genAt, embed_genAt, embed_parT]

lemma gen_smooth (x p) : CmAt ESU ∞ (genAt x) p := by
  have : genAt x = fun q => (par q).symm (genAt x basePt) := by
    funext q
    rw [← par_gen x q, LinearEquiv.symm_apply_apply]
  rw [this]
  exact cm_par_symm (genAt x basePt) p

lemma gen_parallel (x p i) :
    Ederiv i (genAt x) p + (ESU.A₀ i).br (genAt x p) = 0 := by
  change Action.connDiff₀ _ _ _ = _
  apply (par p).injective
  rw [← Ed_par ((gen_smooth x p).of_le (by decide)), map_zero]
  simp [par_gen, Ed, Ederiv, frD, mderiv, Function.comp_def]

lemma gen_mirror (x p) :
    Reflection.turnAlg p.2 (genAt x (mirror p)) = genAt x p := by
  change Reflection.turnAlg p.2 (genAt x (Reflection.wall.map p)) = _
  apply (par p).injective
  rw [par_turnAlg .wall, par_gen, par_gen]
  exact parRef_wall (gen_stab x _)

end Tractor

section Equator
open ESU

private def includeQ : V 3 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => packQ v 0
      map_add' := by intros; vring
      map_smul' := by intros; vring }

lemma cd_equator (k) : Cd S2 S3 k S3.equator := by
  rw [sph.cd_iff_incl]
  exact (cd_flat_iff.mpr includeQ.contDiff).comp (sph.cd_incl k)

lemma jac_equator (q v) :
    jac S2 S3 S3.equator q *ᵥ v =
      sph.coframe (S3.equator q) *ᵥ packQ (sph.frame q *ᵥ v) 0 := by
  rw [← sph.coframe_frame (S3.equator q) (jac _ _ _ _ *ᵥ _), sph.frame,
    Matrix.mulVec_mulVec v, ← jac_comp q (sph.cd_incl 1 _) (cd_equator 1 _),
    show sph.incl ∘ S3.equator = includeQ ∘ sph.incl from rfl,
    jac_comp q ((cd_flat_iff.mpr includeQ.contDiff) _) (sph.cd_incl 1 _),
    ← Matrix.mulVec_mulVec, jac_flat_mulVec, includeQ.fderiv]
  rfl

lemma jac_boundary (q v) :
    jac cyl ESU boundary q *ᵥ v =
      vecT (v 0) (jac S2 S3 S3.equator q.2 *ᵥ sp v) := by
  have h : Cd cyl S2 1 Prod.snd := cd_snd (sph.reg _ _)
  have j := jac_prodMk (cd_fst reg_line q) (((cd_equator 1).comp h) q)
  change jac cyl ESU boundary q = _ at j
  rw [j, jac_comp q (cd_equator 1 _) (h q), jac_fst, jac_snd, vstack_mulVec,
    ← Matrix.mulVec_mulVec, fstMat_mulVec, sndMat_mulVec,
    show ((vprod 1 2).symm v).2 = sp v from by funext i; fin_cases i <;> rfl]
  funext i
  fin_cases i <;> rfl

lemma frame_mulVec (p t v) :
    frame p *ᵥ vecT t v = vecT t (sph.coframe p.2 *ᵥ S3.basisAt p.2 v) := by
  have b (m) : spatialBlock m *ᵥ vecT t v = vecT t (m *ᵥ v) := by
    unfold Matrix.mulVec
    simp only [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    vring
  rw [frame, b, S3.frame, ← Matrix.mulVec_mulVec]
  congr 2
  unfold Matrix.mulVec
  simp only [S3.basisAt, mulQ, dotProduct, Fin.sum_univ_three]
  change @Eq (V 4) _ _
  vring

lemma wall_gen (x q) :
    jac cyl ESU boundary q *ᵥ ckv x q =
      ESU.frame (boundary q) *ᵥ (genAt x (boundary q)).e := by
  simp only [jac_boundary, jac_equator, space_ckv, genAt, CEFE.TAlg.e, boundary,
    frame_mulVec]
  congr 1
  congr 1
  have h := q.2.2
  simp only [factor, S3.basisAt, mulQ, dotProduct, Fin.sum_univ_three] at *
  change @Eq (V 4) _ _
  vring_mod [h, x]

end Equator

theorem mkTractorAPI [GeoCart] : TractorAPI where
  smooth := gen_smooth
  linear := gen_linear
  parallel := gen_parallel
  stab := gen_stab
  wall := wall_gen
  compact_e := compact_e
  compact := compact_rot
  inversion x p := by rw [gen_inversion, gen_mirror]
  mirror := gen_mirror

theorem mkCanvasAPI : CanvasAPI := by
  refine of_stereo polarToDisk
    (fun hp => contDiffAt_polarToDisk (mem_polarToDisk.mpr hp))
    (fun hp => det_polarToDisk_ne (mem_polarToDisk.mpr hp))
    (fun hp => pullback_polarToDisk (mem_polarToDisk.mpr hp)) ?_ ?_
  · intro p hp
    rw [Canvas.factor, one_mul, defZ_polarToDisk (mem_polarToDisk.mpr hp)]
  · intro n hn
    have h := rad_eq_one.mpr hn
    exact ⟨tx 0 ((π/2) • n), tx_zero ..,
      by rw [sp_tx, rad_smul, h, mul_one, abs_of_pos pi_div_two_pos],
      polarToDisk_tx_wall 0 h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KV.mkDiskAPI SmoothBranching.ADS.KV.mkTractorAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KV.mkCanvasAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV
