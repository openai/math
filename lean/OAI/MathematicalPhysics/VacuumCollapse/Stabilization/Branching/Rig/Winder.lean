module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RigNPolygonDance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Winder

/-!
# Constructing a cavity clock

To conserve frequency to first order we want a timelike vector field `Y`
whose Lie derivative of the **physical** metric vanishes on null vectors
at central points. We also want exact normalization on this line.
This is achieved by a simple affine extension: choose a suitable derivative,
observing only a constraint in the central direction; add a linear correction;
and, away from the line, blend with an ordinary timelike field.
-/

set_option autoImplicit false

noncomputable section
section
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix SmoothBranching.Cyl SmoothBranching.Bichar Real
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Choosing a derivative -/

def e : V 4 := Pi.single 0 1

section
variable (G D : Mat 4 4) (B : V 4 →L[ℝ] V 4)

/-- Infinitesimal conformal linear transformation of `G` sending `e` to `p`. -/
def tilt (p v : V 4) : V 4 :=
  (bil G e e)⁻¹ •
    (bil G v e • p - bil G v p • e + bil G e p • v)

lemma tilt_e (h : bil G e e ≠ 0) (p) : tilt G p e = p := by
  rw [tilt, sub_add_cancel, inv_smul_smul₀ h]

lemma tilt_null {v} (hn : bil G v v = 0) (p) : bil G v (tilt G p v) = 0 := by
  rw [tilt, bil_smul_right, bil_add_right, bil_sub_right,
    bil_smul_right, bil_smul_right, bil_smul_right, hn]
  ring

lemma tilt_add (p x y) : tilt G p (x + y) = tilt G p x + tilt G p y := by
  rw [tilt, tilt, tilt, bil_add_left, bil_add_left, add_smul, add_smul, ← smul_add,
    smul_add (bil G e p)]
  congr 1; abel

lemma tilt_smul (r : ℝ) (p x) : tilt G p (r • x) = r • tilt G p x := by
  rw [tilt, tilt, bil_smul_left, bil_smul_left, mul_smul, mul_smul,
    smul_comm _ r x, ← smul_sub, ← smul_add, smul_comm _ r]

/-- Excess of an initial choice of derivative (`B`) over a canonical correct choice. -/
def excess (v : V 4) : V 4 :=
  B v + (2:ℝ)⁻¹ • (G⁻¹ *ᵥ (D *ᵥ v))

lemma excess_add (x y) : excess G D B (x + y) = excess G D B x + excess G D B y := by
  rw [excess, excess, excess, map_add, mulVec_add, mulVec_add, smul_add, add_add_add_comm]

lemma excess_smul (r : ℝ) (x) : excess G D B (r • x) = r • excess G D B x := by
  rw [excess, excess, map_smul, mulVec_smul, mulVec_smul, smul_comm _ r, smul_add]

/-- Correction to derivative `B`, preserving its value on `e`. -/
def adjust (v : V 4) : V 4 :=
  tilt G (excess G D B e) v - excess G D B v

lemma adjust_e (h : bil G e e ≠ 0) : adjust G D B e = 0 := by
  rw [adjust, tilt_e G h, sub_self]

lemma adjust_null (hg : G.det ≠ 0) {v} (hn : bil G v v = 0) :
    bil D v v + 2 * bil G v (B v + adjust G D B v) = 0 := by
  have hd : bil G v (G⁻¹ *ᵥ (D *ᵥ v)) = bil D v v := by
    rw [bil, mulVec_inv_mulVec₀ hg]; rfl
  rw [adjust, bil_add_right, bil_sub_right, tilt_null G hn, excess, bil_add_right,
    bil_smul_right, hd]
  ring

lemma adjust_add (x y) : adjust G D B (x + y) = adjust G D B x + adjust G D B y := by
  rw [adjust, adjust, adjust, tilt_add, excess_add]
  abel

lemma adjust_smul (r : ℝ) (x) : adjust G D B (r • x) = r • adjust G D B x := by
  rw [adjust, adjust, tilt_smul, excess_smul, smul_sub]

end

/-! ## The construction -/

def center (x : V 4) : V 4 := (-rad x) • e

lemma e0 : e 0 = 1 := rfl
lemma vert (t : ℝ) : tx t 0 = t • e := by
  rw [e, ← tx_single_zero, ← tx_smul, mul_one, smul_zero]

lemma central_mem {t} (ht : t < 0) : tx t 0 ∈ X :=
  fun h => ht.ne (congrFun h 0)

lemma center_mem {x} (hx : x ∈ X) : center x ∈ X := by
  rw [center, ← vert]
  exact central_mem (neg_lt_zero.mpr (rad_pos_iff.mpr hx))

lemma rad_central {t} (ht : t < 0) : rad (tx t (0 : V 3)) = -t := by
  have he : rad e = 1 := rad_eq_one.mpr (by rw [e, single_one_dotProduct]; rfl)
  rw [vert, rad_smul, he, mul_one, abs_of_neg ht]

lemma center_central {t} (ht : t < 0) : center (tx t 0) = tx t 0 := by
  rw [center, rad_central ht, neg_neg, vert]

section
variable (g : Met)

/-- Starting field. -/
def T (x : V 4) : V 4 :=
  (rad x / √(-bil (g (center x)) e e)) • e

/-- Desired correction to the derivative. -/
def Q (x : V 4) : V 4 → V 4 :=
  adjust (g (center x)) (fderiv ℝ g x (T g x)) (fderiv ℝ (T g) x)

def raw (x : V 4) : V 4 := T g x + Q g x x

def energy (x : V 4) : ℝ := -(bil (g x) (raw g x) (raw g x) / rad x ^ 2)

def front (x : V 4) : ℝ := raw g x 0 / T g x 0

def weight (x : V 4) : ℝ :=
  smoothTransition (2 * energy g x) * smoothTransition (2 * front g x)

def fallback (x : V 4) : V 4 := rad x • (-((g x)⁻¹ *ᵥ e))

def Y (x : V 4) : V 4 :=
  weight g x • raw g x + (1 - weight g x) • fallback g x

lemma weight_bounds (x) : weight g x ∈ Icc 0 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
   (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
     (smoothTransition.le_one _)⟩

lemma chosen {x} (h : weight g x ≠ 0) :
    0 < energy g x ∧ 0 < front g x := by
  have aux {r : ℝ} (h : smoothTransition (2 * r) ≠ 0) : 0 < r :=
    lt_of_not_ge fun hn =>
      h (smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two hn))
  exact ⟨aux (left_ne_zero_of_mul h), aux (right_ne_zero_of_mul h)⟩

lemma Y_eq_raw {x} (he : 1 < 2 * energy g x) (hf : 1 < 2 * front g x) :
    Y g x = raw g x := by
  rw [Y, weight, smoothTransition.one_of_one_le he.le, smoothTransition.one_of_one_le hf.le,
    one_mul, one_smul, sub_self, zero_smul, add_zero]

lemma T_centered : Centered g (T g) := by
  intro t ht
  rw [T, center_central ht, rad_central ht, vert (-t / _), e, bil_single]

end

structure GoodMet (g : Met) : Prop where
  sliced {x} : x ∈ X → Sliced (g x)
  vert {t} : t < 0 → g (tx t 0) 0 0 < 0

namespace GoodMet

variable {g : Met} (h : GoodMet g) {x : V 4} {t : ℝ}
include h

lemma energy_center (hx : x ∈ X) : bil (g (center x)) e e < 0 := by
  rw [center, ← Winder.vert, e, bil_single]
  exact h.vert (neg_lt_zero.mpr (rad_pos_iff.mpr hx))

lemma sqrt_pos (hx : x ∈ X) : 0 < √(-bil (g (center x)) e e) :=
  Real.sqrt_pos.mpr (neg_pos.mpr (h.energy_center hx))

lemma T_pos (hx : x ∈ X) : 0 < T g x 0 := by
  rw [T, Pi.smul_apply, e0, smul_eq_mul, mul_one]
  exact div_pos (rad_pos_iff.mpr hx) (h.sqrt_pos hx)

lemma Q_central (hx : x ∈ X) (t) : Q g x (tx t 0) = 0 := by
  rw [Q, Winder.vert, adjust_smul, adjust_e _ _ _ (h.energy_center hx).ne, smul_zero]

lemma raw_central (ht : t < 0) : raw g (tx t 0) = T g (tx t 0) := by
  rw [raw, h.Q_central (central_mem ht), add_zero]

lemma raw_line (v : V 4) {u : ℝ} (hx : tx t 0 + u • v ∈ X) :
    raw g (tx t 0 + u • v) = T g (tx t 0 + u • v) + u • Q g (tx t 0 + u • v) v := by
  rw [raw]
  generalize hy : tx t 0 + u • v = y at *
  have he := h.Q_central hx t
  have hstep : Q g y (tx t 0 + u • v) = u • Q g y v := by
    unfold Q at he ⊢
    rw [adjust_add, he, zero_add, adjust_smul]
  rw [hy] at hstep
  rw [hstep]

lemma energy_central (ht : t < 0) : energy g (tx t 0) = 1 := by
  have hx := central_mem ht
  have hneg : bil (g (tx t 0)) e e < 0 := by
    simpa only [center_central ht] using h.energy_center hx
  rw [energy, h.raw_central ht, T, bil_smul_smul, center_central ht,
    div_pow, Real.sq_sqrt (neg_nonneg.mpr hneg.le), div_neg, neg_mul,
    div_mul_cancel₀ _ hneg.ne, neg_div, neg_neg,
    div_self (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')]

lemma front_central (ht : t < 0) : front g (tx t 0) = 1 := by
  rw [front, h.raw_central ht, div_self (h.T_pos (central_mem ht)).ne']

lemma fallback_time (hx : x ∈ X) : (Cone.ofSlice (g x)).time (fallback g x) := by
  rw [fallback, e, mulVec_single_one]
  exact (h.sliced hx).good.time_smul (rad_pos_iff.mpr hx) (h.sliced hx).inv_col_time

lemma time (hx : x ∈ X) : (Cone.ofSlice (g x)).time (Y g x) := by
  by_cases hw : weight g x = 0
  · rw [Y, hw, zero_smul, zero_add, sub_zero, one_smul]
    exact h.fallback_time hx
  obtain ⟨he, hf⟩ := chosen g hw
  have hr : (Cone.ofSlice (g x)).time (raw g x) :=
    ⟨(show _ < (0:ℝ) * rad x ^ 2 from
        (div_lt_iff₀ (pow_pos (rad_pos_iff.mpr hx) 2)).mp (neg_pos.mp he)).trans_eq (zero_mul _),
      (div_pos_iff_of_pos_right (h.T_pos hx)).mp hf⟩
  exact (h.sliced hx).good.convex_time hr (h.fallback_time hx)
    (weight_bounds g x).1 (sub_nonneg.mpr (weight_bounds g x).2)
    (add_sub_cancel ..)

end GoodMet

/-! ## Echo covariance -/

section
variable {r : ℝ} (hr : 0 < r)
include hr

lemma rad_scale (x : V 4) : rad (r • x) = r * rad x := by
  rw [rad_smul, abs_of_pos hr]

lemma center_scale (x) : center (r • x) = r • center x := by
  rw [center, center, rad_scale hr, smul_smul, mul_neg]

variable {g : Met} (hg : ∀ x, g (r • x) = g x)
include hg

lemma T_scale (x) : T g (r • x) = r • T g x := by
  rw [T, T, rad_scale hr, center_scale hr, hg, smul_smul, mul_div_assoc]

lemma Q_scale (x v) : Q g (r • x) (r • v) = r • Q g x v := by
  have hd : fderiv ℝ g (r • x) (r • T g x) = fderiv ℝ g x (T g x) := by
    rw [map_smul, ← _root_.smul_apply, ← fderiv_comp_smul, funext hg]
  have hb : fderiv ℝ (T g) (r • x) = fderiv ℝ (T g) x := by
    apply smul_right_injective _ hr.ne'
    dsimp only
    rw [← fderiv_comp_smul, funext (T_scale hr hg)]
    exact congrFun (fderiv_const_smul_field r) x
  rw [Q, Q, center_scale hr, hg, T_scale hr hg, hd, hb, adjust_smul]

lemma raw_scale (x) : raw g (r • x) = r • raw g x := by
  rw [raw, raw, T_scale hr hg, Q_scale hr hg, smul_add]

lemma weight_scale (x) : weight g (r • x) = weight g x := by
  have he : energy g (r • x) = energy g x := by
    rw [energy, energy, raw_scale hr hg, hg, rad_scale hr, bil_smul_smul, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]
  have hf : front g (r • x) = front g x := by
    rw [front, front, raw_scale hr hg, T_scale hr hg, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hr.ne']
  rw [weight, weight, he, hf]

lemma Y_scale (x) : Y g (r • x) = r • Y g x := by
  have hb : fallback g (r • x) = r • fallback g x := by
    rw [fallback, fallback, hg, rad_scale hr, smul_smul]
  rw [Y, Y, weight_scale hr hg, raw_scale hr hg, hb, smul_add,
    smul_comm r, smul_comm r]

end

/-! ## Regularity -/

variable {A : Type} {l : Filter A} {x : V 4} {n : ℕ∞ω}

section
variable {g : A → Met} {g₀ : Met}
    {v w : A → V 4 → V 4} {v₀ w₀ : V 4 → V 4}

@[elab_without_expected_type]
lemma reg_bil (hg : TendsCAt n l g g₀ x) (hv : TendsCAt n l v v₀ x) (hw : TendsCAt n l w w₀ x) :
    TendsCAt n l (fun i y => bil (g i y) (v i y) (w i y))
      (fun y => bil (g₀ y) (v₀ y) (w₀ y)) x :=
  (hg.prodMk (hv.prodMk hw)).post
    (contDiffAt_fst.bil contDiffAt_snd.fst contDiffAt_snd.snd)

@[elab_without_expected_type]
lemma reg_mv (hg : TendsCAt n l g g₀ x) (hv : TendsCAt n l v v₀ x) :
    TendsCAt n l (fun i y => g i y *ᵥ v i y) (fun y => g₀ y *ᵥ v₀ y) x :=
  (hg.prodMk hv).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

@[elab_without_expected_type]
lemma reg_tilt (hg : TendsCAt n l g g₀ x) (hw : TendsCAt n l w w₀ x) (hv : TendsCAt n l v v₀ x)
    (hne : bil (g₀ x) e e ≠ 0) :
    TendsCAt n l (fun i y => tilt (g i y) (w i y) (v i y))
      (fun y => tilt (g₀ y) (w₀ y) (v₀ y)) x := by
  have he : TendsCAt n l (fun _ _ => e) (fun _ => e) x := tendsCAt_fixed
  exact ((reg_bil hg he he).inv hne).smul ((((reg_bil hg hv he).smul hw).sub
    ((reg_bil hg hv hw).smul he)).add ((reg_bil hg he hw).smul hv))

end

lemma reg_rad (hx : x ∈ X) : TendsCAt n l (fun _ => rad) rad x :=
  (contDiffAt_rad hx).tendsCAt

lemma reg_e : TendsCAt n l (fun _ _ => e) (fun _ => e) x := tendsCAt_fixed

structure Family (n : ℕ∞ω) (l : Filter A) (g : A → Met) (g₀ : Met) : Prop where
  reg {x : V 4} : x ∈ X → TendsCAt (n+1) l g g₀ x
  met : GoodMet g₀

namespace Family

variable {g : A → Met} {g₀ : Met} (h : Family n l g g₀)
include h

lemma cen (hx : x ∈ X) :
    TendsCAt (n+1) l (fun i y => g i (center y)) (fun y => g₀ (center y)) x :=
  ((reg_rad hx).neg.smul reg_e).andThen (h.reg (center_mem hx))

lemma reg_T (hx : x ∈ X) :
    TendsCAt (n+1) l (fun i => T (g i)) (T g₀) x :=
  ((reg_rad hx).div (((reg_bil (h.cen hx) reg_e reg_e).neg).post
    (contDiffAt_id.sqrt (neg_pos.mpr (h.met.energy_center hx)).ne'))
    (h.met.sqrt_pos hx).ne').smul reg_e

lemma reg_Q (hx : x ∈ X) {v : A → V 4 → V 4} {v₀ : V 4 → V 4} (hv : TendsCAt n l v v₀ x) :
    TendsCAt n l (fun i y => Q (g i) y (v i y)) (fun y => Q g₀ y (v₀ y)) x := by
  have ht := h.reg_T hx
  have hb := ht.fderiv_right (m := n) le_rfl
  have hle : n ≤ n+1 := self_le_add_right ..
  have hd := ((h.reg hx).fderiv_right le_rfl).clm_apply (ht.of_le hle)
  have hc := (h.cen hx).of_le hle
  have hi := hc.post
    (contDiffAt_id.matrix_inv (h.met.sliced (center_mem hx)).det_ne)
  have hk : TendsCAt n l (fun _ _ => (2:ℝ)⁻¹) (fun _ => (2:ℝ)⁻¹) x := tendsCAt_fixed
  have he := (hb.clm_apply reg_e).add (hk.smul (reg_mv hi (reg_mv hd reg_e)))
  have hv' := (hb.clm_apply hv).add (hk.smul (reg_mv hi (reg_mv hd hv)))
  exact (reg_tilt hc he hv (h.met.energy_center hx).ne).sub hv'

lemma reg_raw (hx : x ∈ X) : TendsCAt n l (fun i => raw (g i)) (raw g₀) x :=
  ((h.reg_T hx).of_le (self_le_add_right ..)).add (h.reg_Q hx tendsCAt_id)

lemma reg_energy (hx : x ∈ X) :
    TendsCAt n l (fun i => energy (g i)) (energy g₀) x :=
  ((reg_bil ((h.reg hx).of_le (self_le_add_right ..)) (h.reg_raw hx) (h.reg_raw hx)).div
    ((reg_rad hx).pow 2) (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')).neg

lemma reg_front (hx : x ∈ X) :
    TendsCAt n l (fun i => front (g i)) (front g₀) x :=
  ((h.reg_raw hx).apply 0).div (((h.reg_T hx).of_le (self_le_add_right ..)).apply 0)
    (h.met.T_pos hx).ne'

lemma reg_Y (hn : n ≤ ∞) (hx : x ∈ X) : TendsCAt n l (fun i => Y (g i)) (Y g₀) x := by
  have hb := smoothTransition.contDiff.of_le hn
  have hk : TendsCAt n l (fun _ _ => (2:ℝ)) (fun _ => 2) x := tendsCAt_fixed
  have hw : TendsCAt n l (fun i => weight (g i)) (weight g₀) x :=
    ((hk.mul (h.reg_energy hx)).post hb.contDiffAt).mul
      ((hk.mul (h.reg_front hx)).post hb.contDiffAt)
  have hi := ((h.reg hx).post (contDiffAt_id.matrix_inv (h.met.sliced hx).det_ne)).of_le
    (show n ≤ n+1 from self_le_add_right ..)
  have hf := (reg_rad hx).smul (reg_mv hi reg_e).neg
  exact (hw.smul (h.reg_raw hx)).add (((tendsCAt_fixed (c := (1:ℝ))).sub hw).smul hf)

/-! ## Verification on the center line -/

lemma agrees {t} (ht : t < 0) : Y g₀ =ᶠ[𝓝 (tx t 0)] raw g₀ := by
  have he := (h.reg_energy (central_mem ht)).contDiffAt.continuousAt
  have hf := (h.reg_front (central_mem ht)).contDiffAt.continuousAt
  filter_upwards [(he.tendsto.const_mul 2).eventually (lt_mem_nhds
    (show 1 < 2 * energy g₀ (tx t 0) by rw [h.met.energy_central ht, mul_one]; exact one_lt_two)),
    (hf.tendsto.const_mul 2).eventually (lt_mem_nhds
      (show 1 < 2 * front g₀ (tx t 0) by rw [h.met.front_central ht, mul_one]; exact one_lt_two))]
    with y hy hy'
  exact Y_eq_raw _ hy hy'

lemma deriv (hn : 1 ≤ n) {t} (ht : t < 0) (v) :
    fderiv ℝ (Y g₀) (tx t 0) v = fderiv ℝ (T g₀) (tx t 0) v + Q g₀ (tx t 0) v := by
  rw [(h.agrees ht).fderiv_eq]
  have hx := central_mem ht
  have hT := (h.reg_T hx).contDiffAt.differentiableAt (by simp)
  have hQ := (h.reg_Q hx (tendsCAt_fixed (c := v))).contDiffAt.differentiableAt (zero_lt_one.trans_le hn).ne'
  have hR := (h.reg_raw hx).contDiffAt.differentiableAt (zero_lt_one.trans_le hn).ne'
  let f (u : ℝ) := tx t 0 + u • v
  have h0 : f 0 = tx t 0 := by simp only [f, zero_smul, add_zero]
  rw [← h0] at hx hT hQ hR ⊢
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (tx t 0)
  have hv := (hasDerivAt_id' (0:ℝ)).smul (hQ.hasFDerivAt.comp_hasDerivAt _ hf)
  rw [zero_smul, one_smul, zero_add] at hv
  apply (hR.hasFDerivAt.comp_hasDerivAt _ hf).unique
  apply ((hT.hasFDerivAt.comp_hasDerivAt _ hf).add hv).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt (isOpen_X.mem_nhds hx)] with u hu
  exact h.met.raw_line v hu

lemma value {t} (ht : t < 0) : Y g₀ (tx t 0) = T g₀ (tx t 0) :=
  (h.agrees ht).self_of_nhds.trans (h.met.raw_central ht)

lemma lie (hn : 1 ≤ n) {t} (ht : t < 0) (v) (hv : bil (g₀ (tx t 0)) v v = 0) :
    bil (fderiv ℝ g₀ (tx t 0) (Y g₀ (tx t 0))) v v +
      2 * bil (g₀ (tx t 0)) v (fderiv ℝ (Y g₀) (tx t 0) v) = 0 := by
  rw [h.deriv hn ht, h.value ht, Q, center_central ht]
  exact adjust_null _ _ _ (h.met.sliced (central_mem ht)).det_ne hv

end Family

public theorem provide : ClockAPI := by
  refine ⟨?_⟩
  intro A _ K _ g n p hn _ tracks base vert
  have fam (i) (hi : i ∈ K) : Family n (𝓝[K] i) (fun j => met (g j)) (met (g i)) := by
    refine ⟨?_, fun {x} => (base i hi).2 x, fun {t} => vert i hi t⟩
    intro x hx
    have hh := (tracks i hi x hx).clm EAlg.mat
    rw [Nat.cast_add, Nat.cast_one] at hh
    exact hh
  have h1 : 1 ≤ (n : ℕ∞ω) := by exact_mod_cast ((by decide : 1 ≤ 2).trans hn)
  have hfin : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨fun i => Y (met (g i)), fun i hi _ hx => (fam i hi).reg_Y hfin hx, ?_⟩
  intro i hi
  have h := fam i hi
  refine ⟨⟨fun _ hx => (h.reg_Y hfin hx).contDiffAt, fun _ => h.met.time,
      fun x _ => Y_scale (g := met (g i)) (r := (2:ℝ) ^ (p:ℤ)) (by positivity)
        ((base i hi).1.post EAlg.mat) x,
      fun t ht => ⟨?_, h.lie h1 ht⟩⟩,
    fun t ht => (h.value ht).trans (T_centered _ t ht)⟩
  exact ⟨by rw [Winder.vert 1, one_smul, e, bil_single]; exact vert i hi t ht, zero_lt_one⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Winder.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Winder
