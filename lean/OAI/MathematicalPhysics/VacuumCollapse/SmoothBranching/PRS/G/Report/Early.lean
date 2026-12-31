module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CapWing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The calibrated cuts

All the way up to the first cut of the bent box, we work in the exact
static metric. Use coordinates with radial label `r` and optical variable
`y`; the cut sphere at (y=0) has a round metric, and the angular metric
has pure-trace first variation in (y).

Then we follow the generators out the remaining face using the regular
box backup. All along these cuts, we can therefore also use the ordinary
local theory of dependence on parameters for flows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
section
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

private lemma reg {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x}
    (h : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by decide)

/-! ## Double-null expression -/

abbrev bend (R : ℝ) := Static.bend 1 R

def t (R : ℝ) := Far.t ∘ bend R
def y (R : ℝ) := Far.y ∘ bend R
def ang (R : ℝ) := Static.Raw.ang ∘ bend R

variable {w : CapWing} {R : ℝ} {p z : V 4} {r : ℝ} {n : V 3}

/-- Optical variable and angles, with redundant spatial direction coordinate. -/
def plot (R r : ℝ) (z : V 4) : V 4 :=
  bend R (tx (r * z 0) (r • dir (sp z)))

def lap (R : ℝ) := Static.lap 1 ∘ bend R
def L (R : ℝ) := Static.L 1 ∘ bend R

def Dr (R r : ℝ) (z : V 4) := deriv (fun a => plot R a z) r

public lemma bil_grad {k : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}
    (h : IsMetricAt k g p) (f : V 4 → ℝ) (v : V 4) :
    bil (g p) (gradUp g f p) v = fderiv ℝ f p v := by
  rw [gradUp, bil_raise_left h.isSymm h.det_ne, dotProduct_comm]
  exact (fderiv_apply_eq_sum_pd ..).symm

lemma rad_scaled (h : 0 < r) (hn : n ≠ 0) : rad (r • dir n) = r := by
  rw [rad_smul, abs_of_pos h, rad_dir hn, mul_one]

structure Exact (w : CapWing) (R : ℝ) (p : V 4) : Prop where
  zone : Static.Zone 1 (bend R p)
  metric : w.c.g p = R ^ 2 • Coord.pullback (bend R) (Static.h 1) p
  scale : w.c.Ω =ᶠ[𝓝 p] fun q => R * y R q

lemma bend_plot (R r : ℝ) (z) : bend R (plot R r z) = tx (r * z 0) (r • dir (sp z)) :=
  Static.bend_bend ..

lemma rad_plot (R : ℝ) (hr : 0 < r) (hz : sp z ≠ 0) : rad (sp (plot R r z)) = r := by
  simp only [plot, bend, Static.sp_bend, sp_tx, rad_scaled hr hz]

lemma t_plot (R : ℝ) (hr : 0 < r) (hz : sp z ≠ 0) :
    t R (plot R r z) = -Real.log r := by
  simp only [t, Function.comp_apply, Far.t, bend_plot, sp_tx, rad_scaled hr hz]

lemma y_plot (R : ℝ) (hr : 0 < r) (hz : sp z ≠ 0) :
    y R (plot R r z) = z 0 := by
  change Real.exp (t R (plot R r z)) * _ = _
  rw [t_plot R hr hz, Real.exp_neg, Real.exp_log hr, bend_plot, tx_zero,
    inv_mul_cancel_left₀ hr.ne']

lemma ang_plot (R : ℝ) (hr : 0 < r) (z) :
    ang R (plot R r z) = dir (sp z) := by
  simp only [ang, Function.comp_apply, Static.Raw.ang, bend_plot, sp_tx, dir_smul hr, dir_dir]

section
variable [Static.API]

lemma bend_cd (h : Static.Zone 1 (bend R p)) : ContDiffAt ℝ ∞ (bend R) p :=
  Static.API.bend_cd R (by simpa only [bend, Static.sp_bend] using h.outer)

omit [Static.API] in
lemma d_ang (h : Static.Zone 1 (bend R p)) :
    DifferentiableAt ℝ Static.Raw.ang (bend R p) :=
  (differentiableAt_dir h.sp_ne).comp _ (reg contDiff_sp.contDiffAt)

lemma dy (h : Static.Zone 1 (bend R p)) : DifferentiableAt ℝ (y R) p :=
  (Far.differentiableAt_y h.sp_ne).comp _ (reg (bend_cd h))

lemma dt (h : Static.Zone 1 (bend R p)) : DifferentiableAt ℝ (t R) p :=
  (Far.differentiableAt_t h.sp_ne).comp _ (reg (bend_cd h))

lemma dang (h : Static.Zone 1 (bend R p)) : DifferentiableAt ℝ (ang R) p :=
  (d_ang h).comp _ (reg (bend_cd h))

lemma plot_cd (h : Static.Zone 1 (bend R (plot R r z))) (hz : sp z ≠ 0) :
    ContDiffAt ℝ ∞ (plot R r) z := by
  rw [bend_plot] at h
  apply (Static.API.bend_cd R h.outer).comp z
  exact (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt).tx
    ((contDiffAt_const (c := r)).smul ((contDiffAt_dir hz).comp z contDiff_sp.contDiffAt))

lemma plot_deriv (h : Static.Zone 1 (bend R (plot R r z))) :
    HasDerivAt (fun a => plot R a z) (Dr R r z) r := by
  rw [bend_plot] at h
  apply DifferentiableAt.hasDerivAt
  apply reg
  apply (Static.API.bend_cd R h.outer).comp r
  exact (contDiffAt_id.mul contDiffAt_const).tx (contDiffAt_id.smul contDiffAt_const)

namespace Exact
variable (h : Exact w R p)
include h

lemma dΩ (v) : fderiv ℝ w.c.Ω p v = R * fderiv ℝ (y R) p v := by
  rw [h.scale.fderiv_eq, fderiv_const_mul (dy h.zone)]
  rfl

lemma pairing (u v) :
    bil (w.c.g p) u v = R ^ 2 *
      (lap R p * rad (sp p) *
        (fderiv ℝ (t R) p u * fderiv ℝ (y R) p v +
          fderiv ℝ (y R) p u * fderiv ℝ (t R) p v) +
        L R p ^ 2 * (fderiv ℝ (ang R) p u ⬝ᵥ fderiv ℝ (ang R) p v)) := by
  have db := reg (bend_cd h.zone)
  rw [h.metric, smul_bil, pullback, bil_pull, h.zone.zoneFacts.bil_h, jacmat_mulVec, jacmat_mulVec,
    t, fderiv_comp p (Far.differentiableAt_t h.zone.sp_ne) db,
    y, fderiv_comp p (Far.differentiableAt_y h.zone.sp_ne) db,
    ang, fderiv_comp p (d_ang h.zone) db]
  simp only [ContinuousLinearMap.comp_apply, Far.fderiv_t, Far.fderiv_y, bend,
    Static.sp_bend, lap, L, Function.comp_apply]

end Exact

/-- The radial variation at fixed optical level is dual to a multiple of dΩ. -/
lemma Exact.radial (h : Exact w R (plot R r z)) (hr : 0 < r) (hz : sp z ≠ 0)
    (hg : IsMetricAt ∞ w.c.g (plot R r z)) :
    Dr R r z = (-(R * lap R (plot R r z))) • gradUp w.c.g w.c.Ω (plot R r z) ∧
    fderiv ℝ w.c.Ω (plot R r z) (Dr R r z) = 0 := by
  have d := plot_deriv h.zone
  have ht : fderiv ℝ (t R) (plot R r z) (Dr R r z) = -r⁻¹ :=
    ((dt h.zone).hasFDerivAt.comp_hasDerivAt (l := t R) r d).unique
      ((Real.hasDerivAt_log hr.ne').neg.congr_of_eventuallyEq
        ((lt_mem_nhds hr).mono fun _ hx => t_plot R hx hz))
  have hy : fderiv ℝ (y R) (plot R r z) (Dr R r z) = 0 :=
    ((dy h.zone).hasFDerivAt.comp_hasDerivAt (l := y R) r d).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq
        ((lt_mem_nhds hr).mono fun _ hx => y_plot R hx hz))
  have ha : fderiv ℝ (ang R) (plot R r z) (Dr R r z) = 0 :=
    ((dang h.zone).hasFDerivAt.comp_hasDerivAt (l := ang R) r d).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq
        ((lt_mem_nhds hr).mono fun _ hx => ang_plot R hx z))
  refine ⟨ext_bil_left hg.det_ne fun v => ?_, by rw [h.dΩ, hy, mul_zero]⟩
  rw [bil_smul_left, bil_grad hg, h.dΩ, h.pairing, rad_plot R hr hz, ht, hy, ha, zero_dotProduct]
  field_simp
  ring

lemma Exact.pair_pd (h : Exact w R (plot R r z)) (hr : 0 < r) (hz : sp z ≠ 0)
    (i j) :
    bil (w.c.g (plot R r z)) (pd i (plot R r) z) (pd j (plot R r) z) =
      (R ^ 2 * L R (plot R r z) ^ 2) *
      (fderiv ℝ dir (sp z) (sp (Pi.single i 1)) ⬝ᵥ
        fderiv ℝ dir (sp z) (sp (Pi.single j 1))) := by
  have d := reg (plot_cd h.zone hz)
  have ht : t R ∘ plot R r =ᶠ[𝓝 z] fun _ => -Real.log r :=
    (continuous_sp.continuousAt.eventually_ne hz).mono fun _ hx => t_plot R hr hx
  have ha : ang R ∘ plot R r = dir ∘ sp := funext (ang_plot R hr)
  have e (j : Fin 4) : pd j sp z = sp (Pi.single j 1) :=
    congrArg (fun L => L (Pi.single j 1)) (spCLM 3).fderiv
  rw [h.pairing]
  simp only [← pd_comp (dt h.zone) d, ht.pd_eq, pd_const, zero_mul, mul_zero,
    zero_add, ← pd_comp (dang h.zone) d, ha,
    pd_comp (differentiableAt_dir hz) (reg contDiff_sp.contDiffAt), e, mul_assoc]

lemma Exact.cross (h : Exact w R (plot R r z)) (hr : 0 < r) (hz : sp z ≠ 0) (i) :
    bil (w.c.g (plot R r z)) (pd 0 (plot R r) z) (pd i (plot R r) z) = 0 := by
  rw [h.pair_pd hr hz, sp_single_zero, map_zero, zero_dotProduct, mul_zero]

lemma Exact.normalization (h : Exact w R (plot R r z)) (hr : 0 < r) (hz : sp z ≠ 0) :
    fderiv ℝ w.c.Ω (plot R r z) (pd 0 (plot R r) z) = R := by
  have hy : y R ∘ plot R r =ᶠ[𝓝 z] fun x => x 0 :=
    (continuous_sp.continuousAt.eventually_ne hz).mono fun _ hx => y_plot R hr hx
  rw [h.dΩ, ← pd_comp (dy h.zone) (reg (plot_cd h.zone hz)), hy.pd_eq]
  simp [pd_proj]

end

/-- Screen projector on unit directions. -/
@[expose] public def screen (n : V 3) : Mat 3 3 := 1 - Matrix.vecMulVec n n

public lemma nz (hn : rad n = 1) : n ≠ 0 := rad_pos_iff.mp (hn.symm ▸ zero_lt_one)

public lemma jac_screen (hn : rad n = 1) : jacmat dir n = screen n := by
  ext i j
  change fderiv ℝ dir n (Pi.single j 1) i = _
  rw [fderiv_dir (nz hn), hn, dir_eq hn]
  simp [screen, Matrix.one_apply, Pi.single_apply, mul_comm, Matrix.vecMulVec_apply]

public lemma trace_screen (hn : rad n = 1) : (screen n).trace = 2 := by
  norm_num [screen, rad_eq_one.mp hn]

def arc (i j : Fin 3) (n : V 3) := pd i dir n ⬝ᵥ pd j dir n

lemma arc_eq (hn : rad n = 1) (i j) : arc i j n = screen n i j := by
  simp only [arc, pd, fderiv_dir (nz hn), hn, inv_one, dir_eq hn, one_smul,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, rad_eq_one.mp hn]
  simp [screen, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.one_apply, eq_comm]

lemma d_arc (hn : n ≠ 0) (i j) : DifferentiableAt ℝ (arc i j) n := by
  have h : ContDiffAt ℝ ∞ dir n := contDiffAt_dir hn
  exact reg ((h.pd i le_rfl).dotProduct (h.pd j le_rfl))

/-! ## Shear of a null variation -/

/-- Angular slots `acc`, view the cut either as a section or as part of
the whole spacetime variation. -/
public lemma acc_slice {f : V 4 → V 4} {n : V 3} {u : ℝ}
    (hf : ContDiffAt ℝ 2 f (tx u n)) (g : V 4 → Mat 4 4) (i j : Fin 3) :
    acc g (f ∘ tx u) n i j = acc g f (tx u n) i.succ j.succ := by
  have d := hf.differentiableAt (by decide)
  have e : pd j (f ∘ tx u) =ᶠ[𝓝 n] fun x => pd j.succ f (tx u x) :=
    ((continuousAt_const.tx continuousAt_id).eventually (hf.eventually (by decide))).mono
      fun x dx => pd_tx_right (dx.differentiableAt (by decide)) _
  unfold acc along
  rw [e.pd_eq, e.self_of_nhds, Function.comp_def, pd_tx_right d,
    pd_tx_right ((hf.pd _ (m := 1) le_rfl).differentiableAt one_ne_zero)]

def induced (g : V 4 → Mat 4 4) (f : V 4 → V 4) (i j : Fin 4) (z : V 4) : ℝ :=
  bil (g (f z)) (pd i f z) (pd j f z)

lemma variation [SecondAPI] {g : V 4 → Mat 4 4} {f : V 4 → V 4}
    (hf : ContDiffAt ℝ 2 f z) (hg : IsMetricAt 1 g (f z))
    (cross : ∀ i, induced g f 0 i =ᶠ[𝓝 z] fun _ => 0) (i j) :
    pd 0 (induced g f i j) z = -2 * bil (g (f z)) (pd 0 f z) (acc g f z i j) := by
  have d := hf.differentiableAt (by decide)
  have d' k := (hf.pd k (m := 1) le_rfl).differentiableAt one_ne_zero
  have e a b c : pd a (induced g f b c) z =
      bil (g (f z)) (acc g f z a b) (pd c f z) +
      bil (g (f z)) (pd b f z) (acc g f z a c) :=
    pd_bil_along hg d (d' b) (d' c) a
  have h := e i 0 j
  have k := e j 0 i
  rw [(cross j).pd_eq, pd_const, acc_symm hg hf i 0] at h
  rw [(cross i).pd_eq, pd_const, acc_symm hg hf j 0, acc_symm hg hf j i] at k
  rw [e, bil_comm hg.isSymm (pd i f z)]
  linarith

def coeff (R r : ℝ) (z : V 4) := R ^ 2 * L R (plot R r z) ^ 2

section
variable [Static.API]

lemma d_coeff (h : Static.Zone 1 (bend R (plot R r z))) (hz : sp z ≠ 0) :
    DifferentiableAt ℝ (coeff R r) z :=
  reg (contDiffAt_const.mul
    (((h.zoneFacts.L_smooth.cd.comp _ (bend_cd h)).comp z (plot_cd h hz)).pow _))

lemma Exact.induced_eq (h : Exact w R (plot R r z)) (hr : 0 < r) (hz : sp z ≠ 0) (i j : Fin 3) :
    induced w.c.g (plot R r) i.succ j.succ z = coeff R r z * arc i j (sp z) := by
  rw [induced, h.pair_pd hr hz, sp_single_succ, sp_single_succ]
  rfl

lemma variation_plot [SecondAPI] (hr : 0 < r) (hz : sp z ≠ 0)
    (h : ∀ᶠ p in 𝓝 (plot R r z), Exact w R p)
    (hg : IsMetricAt ∞ w.c.g (plot R r z)) (i j : Fin 3) :
    -bil (w.c.g (plot R r z)) (pd 0 (plot R r) z) (acc w.c.g (plot R r) z i.succ j.succ) =
      (pd 0 (coeff R r) z / 2) * arc i j (sp z) := by
  have zone := h.self_of_nhds.zone
  have hf := plot_cd zone hz
  have hs := (hf.continuousAt.eventually h).and (continuous_sp.continuousAt.eventually_ne hz)
  have e := variation (hf.of_le (by decide)) (hg.of_le (by decide))
    (fun k => hs.mono fun _ hx => hx.1.cross hr hx.2 k) i.succ j.succ
  have he : induced w.c.g (plot R r) i.succ j.succ =ᶠ[𝓝 z] coeff R r * (arc i j ∘ sp) :=
    hs.mono fun _ hx => hx.1.induced_eq hr hx.2 i j
  have d : DifferentiableAt ℝ sp z := reg contDiff_sp.contDiffAt
  have zero : pd 0 sp z = 0 := by
    change fderiv ℝ (spCLM 3) z _ = _
    rw [ContinuousLinearMap.fderiv, spCLM_apply, sp_single_zero]
  have da := d_arc hz i j
  rw [he.pd_eq, pd_mul (d_coeff zone hz) (da.comp z d), pd_comp da d, zero, map_zero,
    mul_zero, add_zero, Function.comp_apply] at e
  linarith only [e]

end

/-! ## Range and regularity of retarded time -/

@[expose] public def ret (r : ℝ) := -Static.Raw.star 1 (Static.Raw.areal 1 r)

@[expose] public def rho := Function.invFunOn ret (Ioi 20000)

def alpha (r : ℝ) := Static.Raw.alpha (2 * 1 / r)

lemma one_le_alpha (hr : 20000 < r) : 1 ≤ alpha r := by
  have rp : 0 < r := by linarith
  have a : 0 ≤ 2 * 1 / r / 4 := by positivity
  have b : 2 * 1 / r ≤ 1 := (div_le_iff₀ rp).mpr (by linarith)
  rw [alpha, Static.Raw.alpha, le_div_iff₀ (by linarith), one_mul]
  exact le_trans (sub_le_self _ a) (one_le_pow₀ (le_add_of_nonneg_right a))

lemma alpha_ne (hr : 20000 < r) : alpha r ≠ 0 :=
  (zero_lt_one.trans_le (one_le_alpha hr)).ne'

section
variable [Static.API]

lemma ret_deriv (hr : 20000 < r) : HasStrictDerivAt ret (-alpha r) r := by
  let e : V 3 := Pi.single 0 1
  have he : rad e = 1 := rad_eq_one.mpr (by simp [e])
  let x := fun r : ℝ => r • e
  have hx {r} (h : 0 < r) : rad (x r) = r := by
    rw [rad_smul, abs_of_pos h, he, mul_one]
  have hp : 0 < r := by linarith
  have HO : Static.Outer 1 (x r) := ⟨zero_le_one, by rw [hx hp, mul_one]; exact hr⟩
  have heq : ret =ᶠ[𝓝 r] Static.ret 1 ∘ x := (lt_mem_nhds hp).mono fun y hy => by
    rw [Function.comp_apply, Static.ret, hx hy]
    rfl
  have dx : HasDerivAt x e r := by simpa using (hasDerivAt_id' r).smul_const e
  have cd := HO.outerFacts.ret_smooth.cd
  have cd' := (cd.comp r (contDiffAt_id.smul contDiffAt_const)).congr_of_eventuallyEq heq
  have hder := (((reg cd).hasFDerivAt.comp_hasDerivAt r dx).congr_of_eventuallyEq heq).deriv
  have hd : dir (x r) = e := (dir_smul hp e).trans (dir_eq he)
  rw [HO.outerFacts.d_ret, hd, rad_eq_one.mp he, mul_one, Static.z, hx hp] at hder
  rw [alpha, ← hder]
  exact cd'.hasStrictDerivAt (by decide)

lemma ret_cont {s} (hr : 20000 < r) : ContinuousOn ret (Icc r s) :=
  fun _ hx => (ret_deriv (hr.trans_le hx.1)).hasDerivAt.continuousAt.continuousWithinAt

lemma ret_bound {s} (hr : 20000 < r) (hs : r < s) : ret s ≤ ret r - (s - r) := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope ret (fun x => -alpha x) hs (ret_cont hr)
    (fun _ hx => (ret_deriv (hr.trans hx.1)).hasDerivAt)
  have h : (ret s - ret r) / (s - r) ≤ -1 := by
    rw [← e, neg_le_neg_iff]
    exact one_le_alpha (hr.trans hc.1)
  rw [div_le_iff₀ (sub_pos.mpr hs)] at h
  linarith

public lemma ret_anti : StrictAntiOn ret (Ioi 20000) := fun _ hr _ _ h =>
  (ret_bound hr h).trans_lt (sub_lt_self _ (sub_pos.mpr h))

public lemma rho_ret (hr : 20000 < r) : rho (ret r) = r :=
  ret_anti.injOn.leftInvOn_invFunOn hr

public lemma rho_spec (hr : 20000 < r) {u} (hu : u ≤ ret r) :
    r ≤ rho u ∧ ret (rho u) = u := by
  let s := r + (ret r - u + 1)
  have hs : r < s := by unfold s; linarith
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' hs.le (ret_cont hr)
    ⟨(ret_bound hr hs).trans (by unfold s; linarith), hu⟩
  rw [rho_ret (hr.trans_le hx.1)]
  exact ⟨hx.1, rfl⟩

lemma rho_deriv (hr : 20000 < r) : HasDerivAt rho (-alpha r)⁻¹ (ret r) :=
  ((ret_deriv hr).to_local_left_inverse (neg_ne_zero.mpr (alpha_ne hr))
    ((lt_mem_nhds hr).mono fun _ hx => rho_ret hx)).hasDerivAt

end

/-! ## The calibration -/

/-- Cut in the early region, at retarded time `ret r`. -/
@[expose] public def ringCut (R r : ℝ) (n : V 3) : V 4 :=
  let x := r • dir n
  tx (Static.B 1 R x) x

public lemma sp_ringCut (R r : ℝ) (n) : sp (ringCut R r n) = r • dir n :=
  sp_tx ..

public lemma rad_ringCut (R : ℝ) (hr : 0 < r) (hn : n ≠ 0) : rad (sp (ringCut R r n)) = r := by
  rw [sp_ringCut, rad_scaled hr hn]

lemma ringCut_plot (R r : ℝ) : ringCut R r = plot R r ∘ tx 0 := funext fun n => by
  simp [ringCut, plot, bend, Static.bend]

/-- Recovered leg equations around the face by the through-agreement. -/
public structure Album (w : CapWing) (R : ℝ) : Prop extends w.Sound R where
  backup {p : V 4} : p ∈ w.face R → ∃ l : NP.Leg, ∀ᶠ q in 𝓝 p,
    l.Equations ∞ q ∧ w.c.g q = l.g q ∧ w.c.Ω q = l.Ω q

structure Sync (w : CapWing) (l : NP.Leg) (p : V 4) : Prop where
  eqs : l.Equations ∞ p
  g : w.c.g =ᶠ[𝓝 p] l.g
  Ω : w.c.Ω =ᶠ[𝓝 p] l.Ω

variable {l : NP.Leg}

lemma Album.sync (h : Album w R) (hp : p ∈ w.face R) : ∃ l, ∀ᶠ q in 𝓝 p, Sync w l q := by
  obtain ⟨l, hl⟩ := h.backup hp
  exact ⟨l, hl.eventually_nhds.mono fun _ hq =>
    ⟨hq.self_of_nhds.1, hq.mono fun _ hx => hx.2.1, hq.mono fun _ hx => hx.2.2⟩⟩

lemma Sync.metric (h : Sync w l p) : IsMetricAt ∞ w.c.g p where
  contDiffAt := h.eqs.metric.contDiffAt.congr_of_eventuallyEq h.g
  eventually_isSymm := by
    filter_upwards [h.eqs.metric.eventually_isSymm, h.g] with _ hx e
    rwa [e]
  det_ne := by rw [h.g.self_of_nhds]; exact h.eqs.metric.det_ne

public lemma Album.metric (h : Album w R) (hp : p ∈ w.face R) : IsMetricAt ∞ w.c.g p := by
  obtain ⟨_, hl⟩ := h.sync hp
  exact hl.self_of_nhds.metric

public lemma Album.cd (h : Album w R) (hp : p ∈ w.face R) : ContDiffAt ℝ ∞ w.c.Ω p := by
  obtain ⟨_, hl⟩ := h.sync hp
  exact hl.self_of_nhds.eqs.cdΩ.congr_of_eventuallyEq hl.self_of_nhds.Ω

public lemma grad_congr {p : V 4} {g g' : V 4 → Mat 4 4} {f f' : V 4 → ℝ}
    (hg : g p = g' p) (hf : f =ᶠ[𝓝 p] f') : gradUp g f p = gradUp g' f' p := by
  simp only [gradUp, hg, hf.pd_eq]

lemma Sync.norm (h : Sync w l p) :
    fderiv ℝ w.c.Ω p (gradUp w.c.g w.c.Ω p) = 2 * l.s p * w.c.Ω p := by
  rw [grad_congr h.g.self_of_nhds h.Ω, h.Ω.fderiv_eq, h.Ω.self_of_nhds]
  exact h.eqs.norm

lemma Exact.s_zero_off [Static.API] (h : Exact w R (plot R r z))
    (hR : 0 < R) (hr : 0 < r) (hz : sp z ≠ 0) (hz' : z 0 ≠ 0)
    (hs : Sync w l (plot R r z)) : l.s (plot R r z) = 0 := by
  obtain ⟨d, e⟩ := h.radial hr hz hs.metric
  have pos : 0 < lap R (plot R r z) :=
    lt_trans (by norm_num) h.zone.zoneFacts.lap_lower
  rw [d, map_smul, smul_eq_mul, hs.norm, h.scale.self_of_nhds] at e
  simpa [y_plot R hr hz, hR.ne', hz', pos.ne'] using e

namespace Album
variable (h : Album w R)
include h

public lemma pos : 0 < R := lt_trans (by norm_num) h.radius
public lemma far : 20000 < 10 * R := by linarith only [h.radius]
public lemma pos10 : 0 < 10 * R := mul_pos (by norm_num) h.pos

public lemma target (hr : 10 * R ≤ r) (hn : n ≠ 0) :
    ringCut R r n ∈ w.face R ∧ ringCut R r n 0 ≤ 0 ∧ ringCut R r n ≠ w.v := by
  have h' := h.early (p := ringCut R r n)
  rw [rad_ringCut R (h.pos10.trans_le hr) hn, sp_ringCut] at h'
  obtain ⟨a, b⟩ := h'.mpr ⟨hr, rfl⟩
  exact ⟨a, b, fun e => (b.trans_lt h.shape.time_pos).ne (congrFun e 0)⟩

lemma outer (hr : 10 * R ≤ r) (hn : n ≠ 0) : Static.Outer 1 (r • dir n) :=
  ⟨zero_le_one, by rw [mul_one, rad_scaled (h.pos10.trans_le hr) hn]; exact h.far.trans_le hr⟩

omit h in
lemma bend_zero (R r : ℝ) (n) : bend R (ringCut R r n) 0 = 0 := by
  rw [bend, Static.bend_zero, sp_ringCut]; exact sub_self _

lemma zone (hr : 10 * R ≤ r) (hn : n ≠ 0) : Static.Zone 1 (bend R (ringCut R r n)) := by
  rw [Static.Zone, bend_zero, bend, Static.sp_bend, sp_ringCut]
  exact ⟨h.outer hr hn, by norm_num⟩

lemma wedge (hr : 10 * R ≤ r) (hn : n ≠ 0) : ringCut R r n ∈ CapWing.wedge R := by
  have ht := h.target hr hn
  refine ⟨?_, ht.2.1, h.depth_nonneg ht.1.1, (bend_zero ..).ge⟩
  rw [rad_ringCut R (h.pos10.trans_le hr) hn]
  linarith only [hr, h.pos]

variable [Static.API]

public lemma nonneg (hr : 10 * R ≤ r) (hn : n ≠ 0) :
    0 ≤ ringCut R r n 0 ↔ r ≤ 10 * R := by
  have e := (h.outer hr hn).outerFacts.B_nonneg R
  rw [rad_scaled (h.pos10.trans_le hr) hn] at e
  exact e

public lemma rim (hn : n ≠ 0) :
    ringCut R (10 * R) n = tx 0 ((10 * R) • dir n) :=
  congrArg (fun t => tx t _) (le_antisymm (h.target le_rfl hn).2.1
    ((h.nonneg le_rfl hn).mpr le_rfl))

lemma exact_through (hr : 10 * R ≤ r) (hn : n ≠ 0) :
    ∀ᶠ p in 𝓝 (ringCut R r n), Exact w R p := by
  have hz := h.zone hr hn
  have hwt : ∀ᶠ p in 𝓝 (ringCut R r n), Quiet.edgeWeight R (y R p) = R := by
    have h0 : R * y R (ringCut R r n) < 1 / 4 := by
      rw [y, Function.comp_apply, Far.y, bend_zero]
      norm_num
    filter_upwards [(continuousAt_const.mul (dy hz).continuousAt).eventually (gt_mem_nhds h0)]
      with p hp
    change R * y R p < _ at hp
    have hlt : 4 * (R * y R p) - 1 ≤ 0 := by linarith only [hp]
    simp [Quiet.edgeWeight, Real.smoothTransition.zero_of_nonpos hlt]
  filter_upwards [(bend_cd hz).continuousAt.eventually hz.eventually,
    ((h.edge (h.wedge hr hn)).and hwt).eventually_nhds] with p hp he
  refine ⟨hp, ?_, he.mono fun q hq => ?_⟩
  · rw [he.self_of_nhds.1.1]
    exact congrArg (fun r => r ^ 2 • _) he.self_of_nhds.2
  · exact hq.1.2.trans (congrArg (· * y R q) hq.2)

lemma through (hr : 10 * R ≤ r) (hn : n ≠ 0) :
    ∀ᶠ p in 𝓝 (plot R r (tx 0 n)), Exact w R p := by
  simpa only [ringCut_plot, Function.comp_apply] using h.exact_through hr hn

omit [Static.API] in
lemma plot_face (hr : 10 * R ≤ r) (hn : n ≠ 0) :
    plot R r (tx 0 n) ∈ w.face R := by
  simpa only [ringCut_plot, Function.comp_apply] using (h.target hr hn).1

public lemma hessian_zero (hr : 10 * R ≤ r) (hn : n ≠ 0) :
    hessian w.c.g w.c.Ω (ringCut R r n) = 0 := by
  rw [ringCut_plot, Function.comp_apply]
  have hf := h.plot_face hr hn
  have he := h.through hr hn
  obtain ⟨l, hl⟩ := h.sync hf
  have s := hl.self_of_nhds
  have hz (a : ℝ) : sp (tx a n) ≠ 0 := by rwa [sp_tx]
  have hcont : Tendsto (fun a => plot R r (tx a n)) (𝓝[≠] 0) (𝓝 (plot R r (tx 0 n))) :=
    (plot_cd he.self_of_nhds.zone (hz 0)).continuousAt.tendsto.comp
      (continuousAt_id.tx continuousAt_const).continuousWithinAt
  have hzero : l.s (plot R r (tx 0 n)) = 0 := by
    refine tendsto_nhds_unique (s.eqs.cds.continuousAt.tendsto.comp hcont)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hcont.eventually he, hcont.eventually hl, self_mem_nhdsWithin] with a h1 h2 h3
    exact (h1.s_zero_off h.pos (h.pos10.trans_le hr) (hz a) h3 h2).symm
  rw [hessian_congr s.g s.Ω, s.eqs.hess, hzero, ← s.Ω.self_of_nhds, hf.2, zero_smul,
    zero_smul, sub_self]

omit [Static.API] in
lemma alpha_cut (hr : 10 * R ≤ r) (hn : n ≠ 0) :
    lap R (ringCut R r n) = alpha r := by
  rw [lap, Function.comp_apply, Static.lap, bend_zero]
  simp [Static.z, bend, rad_ringCut R (h.pos10.trans_le hr) hn, alpha]

public lemma velocity (hr : 10 * R ≤ r) (hn : n ≠ 0) :
    HasDerivAt (fun u => ringCut R (rho u) n)
      (R • gradUp w.c.g w.c.Ω (ringCut R r n)) (ret r) := by
  simp only [ringCut_plot, Function.comp_apply]
  have he := (h.through hr hn).self_of_nhds
  have d := (he.radial (h.pos10.trans_le hr) (by rwa [sp_tx]) (h.metric (h.plot_face hr hn))).1
  have hf := h.far.trans_le hr
  have hd : HasDerivAt (fun a => plot R a (tx 0 n)) (Dr R r (tx 0 n)) (rho (ret r)) := by
    rw [rho_ret hf]
    exact plot_deriv he.zone
  have e := hd.scomp (ret r) (rho_deriv hf)
  have hα := h.alpha_cut hr hn
  rw [ringCut_plot, Function.comp_apply] at hα
  have hR : (-alpha r)⁻¹ * -(R * alpha r) = R := by field_simp [alpha_ne hf]
  rw [d, hα, smul_smul, hR] at e
  exact e

lemma pd_ringCut (hr : 10 * R ≤ r) (hn : n ≠ 0) (i) :
    pd i (ringCut R r) n = pd i.succ (plot R r) (tx 0 n) := by
  rw [ringCut_plot]
  exact pd_tx_right (reg (plot_cd (h.through hr hn).self_of_nhds.zone (by rwa [sp_tx]))) _

public lemma round (hr : 10 * R ≤ r) (hn : rad n = 1) :
    R⁻¹ ^ 2 • pullback (ringCut R r) w.c.g n = screen n := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, pullback, pull_apply]
  change _ * bil _ (pd i _ n) (pd j _ n) = _
  rw [h.pd_ringCut hr (nz hn), h.pd_ringCut hr (nz hn), ringCut_plot, Function.comp_apply]
  have e := (h.through hr (nz hn)).self_of_nhds.induced_eq (h.pos10.trans_le hr)
    (by rw [sp_tx]; exact nz hn) i j
  have hL : L R (ringCut R r n) = 1 :=
    (h.zone hr (nz hn)).zoneFacts.L_scri (bend_zero ..)
  rw [ringCut_plot, Function.comp_apply] at hL
  rw [induced, coeff, hL, sp_tx, arc_eq hn] at e
  rw [e]
  field_simp [h.pos.ne']

public lemma transverse [SecondAPI] (hr : 10 * R ≤ r) (hn : rad n = 1) :
    ∃ v : V 4, bil (w.c.g (ringCut R r n)) v v = 0 ∧
      (∀ i, bil (w.c.g (ringCut R r n)) v (pd i (ringCut R r) n) = 0) ∧
      R⁻¹ * fderiv ℝ w.c.Ω (ringCut R r n) v = 1 ∧
      ∃ c : ℝ, second w.c.g (ringCut R r) n v = c • screen n := by
  have rp := h.pos10.trans_le hr
  have hz : sp (tx 0 n) ≠ 0 := by rw [sp_tx]; exact nz hn
  have he := h.through hr (nz hn)
  have e := he.self_of_nhds
  refine ⟨pd 0 (plot R r) (tx 0 n), ?_, ?_, ?_, ?_⟩
  · rw [ringCut_plot]
    exact e.cross rp hz 0
  · intro i
    rw [h.pd_ringCut hr (nz hn), ringCut_plot]
    exact e.cross rp hz i.succ
  · rw [ringCut_plot, Function.comp_apply, e.normalization rp hz, inv_mul_cancel₀ h.pos.ne']
  · have cd := plot_cd e.zone hz
    refine ⟨pd 0 (coeff R r) (tx 0 n) / 2, ?_⟩
    ext i j
    rw [second, Matrix.of_apply, Matrix.smul_apply, ringCut_plot, Function.comp_apply,
      acc_slice (cd.of_le (by decide)),
      variation_plot rp hz he (h.metric (h.plot_face hr (nz hn))),
      sp_tx, arc_eq hn, smul_eq_mul]

end Album
end

open _root_.Set _root_.Filter Coord
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Regular operations on families

We work with paths through the spacetime fields, depending in turn
continuously on an external parameter; that's the bookkeeping in
`Stage`. In particular, this allows us to evaluate the constructions
under just ordinary smooth convergence, by taking constant paths.
-/

@[expose] public section

structure Stage where
  I : Type
  base : I
  l : Filter I

namespace Stage

structure Ix (S : Stage) where
  i : S.I
  t : ℝ

def o (S : Stage) : S.Ix := ⟨S.base, 0⟩

variable {E F G A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

def Varies (S : Stage) (f : S.Ix → E → F) (x : E) : Prop :=
  TendsCAt ∞ S.l (fun i (p : E × ℝ) => f ⟨i, p.2⟩ p.1)
    (fun p => f ⟨S.base, p.2⟩ p.1) (x, 0)

namespace Varies

variable {S : Stage} {f : S.Ix → E → F} {x : E}

lemma toTends (h : S.Varies f x) :
    TendsCAt ∞ S.l (fun i (p : E × ℝ) => f ⟨i, p.2⟩ p.1)
      (fun p => f ⟨S.base, p.2⟩ p.1) (x, 0) := h

lemma of_tends {f : S.I → E → F} (h : TendsCAt ∞ S.l f (f S.base) x) :
    S.Varies (fun z => f z.i) x :=
  h.fst'

lemma slice (h : S.Varies f x) :
    TendsCAt ∞ S.l (fun i => f ⟨i, 0⟩) (f S.o) x :=
  (tendsCAt_id.prodMk tendsCAt_fixed).andThen h.toTends

lemma cd (h : S.Varies f x) : ContDiffAt ℝ ∞ (f S.o) x := h.slice.contDiffAt

lemma fix {f : E → F} (h : ContDiffAt ℝ ∞ f x) : S.Varies (fun _ => f) x :=
  of_tends h.tendsCAt

lemma const {c : F} : S.Varies (fun _ _ => c) x := fix contDiffAt_const

lemma id : S.Varies (fun _ a => a) x := fix contDiffAt_id

lemma pair {g : S.Ix → E → G} (hf : S.Varies f x) (hg : S.Varies g x) :
    S.Varies (fun i a => (f i a, g i a)) x :=
  hf.toTends.prodMk hg.toTends

@[elab_without_expected_type]
lemma andThen {g : S.Ix → F → G} (hf : S.Varies f x) (hg : S.Varies g (f S.o x)) :
    S.Varies (fun i a => g i (f i a)) x :=
  (hf.toTends.prodMk tendsCAt_snd).andThen hg.toTends

lemma post {g : F → G} (hf : S.Varies f x) (hg : ContDiffAt ℝ ∞ g (f S.o x)) :
    S.Varies (fun i a => g (f i a)) x :=
  hf.andThen (fix hg)

lemma fst {f : S.Ix → E → F × G} (hf : S.Varies f x) :
    S.Varies (fun i a => (f i a).1) x := hf.toTends.fst

lemma snd {f : S.Ix → E → F × G} (hf : S.Varies f x) :
    S.Varies (fun i a => (f i a).2) x := hf.toTends.snd

lemma D (hf : S.Varies f x) : S.Varies (fun i => fderiv ℝ (f i)) x :=
  hf.toTends.fderiv1 le_rfl

lemma clm {L : S.Ix → E → F →L[ℝ] G} (hL : S.Varies L x) (hf : S.Varies f x) :
    S.Varies (fun i a => L i a (f i a)) x :=
  hL.toTends.clm_apply hf.toTends

lemma sum {α : Type} [Fintype α] {f : α → S.Ix → E → F}
    (h : ∀ j, S.Varies (f j) x) :
    S.Varies (fun i a => ∑ j, f j i a) x :=
  TendsCAt.sum fun j _ => (h j).toTends

variable {m n k : ℕ}

lemma pd {x : V n} {f : S.Ix → V n → F} (h : S.Varies f x) (j) :
    S.Varies (fun i => SmoothBranching.pd j (f i)) x :=
  h.D.clm const

lemma app {f : S.Ix → E → Fin n → F} (hf : S.Varies f x) (j) :
    S.Varies (fun i a => f i a j) x :=
  hf.toTends.apply j

lemma pi {f : S.Ix → E → Fin n → F}
    (h : ∀ j, S.Varies (fun i a => f i a j) x) : S.Varies f x :=
  TendsCAt.pi fun j => (h j).toTends

lemma neg (hf : S.Varies f x) : S.Varies (fun i a => -f i a) x :=
  hf.toTends.neg

lemma smul {r : S.Ix → E → ℝ} (hr : S.Varies r x) (hf : S.Varies f x) :
    S.Varies (fun i a => r i a • f i a) x :=
  hr.toTends.smul hf.toTends

lemma add {g : S.Ix → E → F} (hf : S.Varies f x) (hg : S.Varies g x) :
    S.Varies (fun i a => f i a + g i a) x :=
  hf.toTends.add hg.toTends

lemma sub {g : S.Ix → E → F} (hf : S.Varies f x) (hg : S.Varies g x) :
    S.Varies (fun i a => f i a - g i a) x :=
  hf.toTends.sub hg.toTends

variable {r s : S.Ix → E → ℝ}

lemma mul (hr : S.Varies r x) (hs : S.Varies s x) :
    S.Varies (fun i a => r i a * s i a) x :=
  hr.toTends.mul hs.toTends

lemma pow (hr : S.Varies r x) (k : ℕ) : S.Varies (fun i a => r i a ^ k) x :=
  hr.toTends.pow k

lemma inv (hr : S.Varies r x) (h : r S.o x ≠ 0) : S.Varies (fun i a => (r i a)⁻¹) x :=
  hr.toTends.inv h

lemma div (hr : S.Varies r x) (hs : S.Varies s x) (h : s S.o x ≠ 0) :
    S.Varies (fun i a => r i a / s i a) x :=
  hr.toTends.div hs.toTends h

variable {M : S.Ix → E → Mat m n} {N : S.Ix → E → Mat n k} {H : S.Ix → E → Mat n n}

lemma elem (h : S.Varies M x) (j k) : S.Varies (fun i a => M i a j k) x :=
  h.toTends.matrix_elem _ _

lemma mat (h : ∀ j k, S.Varies (fun i a => M i a j k) x) : S.Varies M x :=
  (pi fun j => pi fun k => h j k)

lemma tr (h : S.Varies H x) : S.Varies (fun i a => (H i a).trace) x :=
  sum fun _ => h.elem _ _

lemma mm (h : S.Varies M x) (h' : S.Varies N x) : S.Varies (fun i a => M i a * N i a) x :=
  (h.pair h').post (contDiffAt_fst.matrix_mul contDiffAt_snd)

lemma mv (h : S.Varies M x) {v : S.Ix → E → V n} (hv : S.Varies v x) :
    S.Varies (fun i a => M i a *ᵥ v i a) x :=
  (h.pair hv).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

lemma mi (h : S.Varies H x) (hd : (H S.o x).det ≠ 0) :
    S.Varies (fun i a => (H i a)⁻¹) x :=
  h.post (contDiffAt_id.matrix_inv hd)

/-- Follow a regular family of ODEs from regular launch data.
Only the local trajectory at the reference parameters is needed. -/
lemma solve [CompleteSpace E] [CompleteSpace F]
    {v : S.Ix → E → ℝ × F → F} {launch : S.Ix → E → ℝ × F × ℝ}
    (hi : S.Varies launch x)
    (hl : launch S.o x ∈ (odeC (v S.o x)).flowSet)
    (hv : ∀ u ∈ uIcc (launch S.o x).1 (launch S.o x).2.2,
      S.Varies (fun i => Function.uncurry (v i))
        (x, u, (odeC (v S.o x)).flow (launch S.o x).1 (launch S.o x).2.1 u)) :
    S.Varies (fun i a => (odeC (v i a)).flowMap (launch i a)) x ∧
    ∀ᶠ z in S.l ×ˢ 𝓝 (x, (0 : ℝ)),
      launch ⟨z.1, z.2.2⟩ z.2.1 ∈ (odeC (v ⟨z.1, z.2.2⟩ z.2.1)).flowSet := by
  let w i (p : E × ℝ) := v ⟨i, p.2⟩ p.1
  let a : E × ℝ := (x, 0)
  let P := launch S.o x
  let path := (odeC (w S.base a)).flow P.1 P.2.1
  have h (u) (hu : u ∈ uIcc P.1 P.2.2) :
      TendsCAt ∞ S.l (fun i => Function.uncurry (w i)) (Function.uncurry (w S.base))
        (a, u, path u) :=
    (((tendsCAt_fst (p := (a, u, path u))).fst.prodMk tendsCAt_snd).prodMk tendsCAt_fst.snd).andThen
      (hv u hu).toTends
  have d {i} {q : (E × ℝ) × ℝ × F} (hd : ContDiffAt ℝ 1 (Function.uncurry (w i)) q) :
      q.2 ∈ (odeC (w i q.1)).domain :=
    hd.comp (f := fun y => (q.1, y)) q.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hk : 1 ≤ (∞ : ℕ∞ω) := by decide
  let D i b := (odeC (w i b)).domain
  obtain ⟨ht, he, -⟩ := tendsCAt_flowMap_param (v := w S.base) (w := w) (a := a)
    (D := D S.base) (D' := D) hl
    (.of_forall fun _ => odeC_good _) (.of_forall fun _ => odeC_good _) hk (by decide)
    (fun u hu => (((h u hu).contDiffAt.of_le hk).eventually (by decide)).mono fun _ => d)
    (fun u hu => ((h u hu).eventually_contDiffAt hk (by decide)).mono fun _ => d)
    h
  have hg := tendsCAt_id.prodMk hi.toTends
  exact ⟨hg.andThen ht, (tendsto_fst.prodMk hg.tendsto).eventually he⟩

end Varies
end Stage
end

@[expose] public section

open ADS Stage

/-- RHS of the calibration flow. -/
def rhs (c : Cartan.Cap) (z : ℝ × V 4 × ℝ) : V 4 × ℝ :=
  let p := z.2.1
  (z.2.2⁻¹ • gradUp c.g c.Ω p,
    -((c.g p)⁻¹ * hessian c.g c.Ω p).trace / 4)

namespace Stage.Varies
variable {S : Stage} {p : V 4} {g : S.Ix → V 4 → Mat 4 4} {f : S.Ix → V 4 → ℝ}

lemma grad (hg : S.Varies g p) (hf : S.Varies f p) (hd : (g S.o p).det ≠ 0) :
    S.Varies (fun i => gradUp (g i) (f i)) p :=
  (hg.mi hd).mv (pi fun _ => hf.pd _)

lemma Γ (hg : S.Varies g p) (hd : (g S.o p).det ≠ 0) :
    S.Varies (fun i => christ (g i)) p :=
  hg.toTends.christ_slice le_rfl hd

lemma hess (hg : S.Varies g p) (hf : S.Varies f p) (hd : (g S.o p).det ≠ 0) :
    S.Varies (fun i => hessian (g i) (f i)) p := by
  unfold hessian
  apply mat
  intro j k
  simp only [Matrix.of_apply]
  exact ((hf.pd k).pd j).sub (sum fun a => ((((hg.Γ hd).app a).app j).app k).mul (hf.pd a))

lemma gen {c : S.Ix → Cartan.Cap} {z : ℝ × V 4 × ℝ}
    (hg : S.Varies (fun i => (c i).g) z.2.1)
    (hf : S.Varies (fun i => (c i).Ω) z.2.1)
    (hd : ((c S.o).g z.2.1).det ≠ 0) (h : z.2.2 ≠ 0) :
    S.Varies (fun i => rhs (c i)) z := by
  have j := (Varies.id (S := S) (x := z)).snd
  exact ((j.snd.inv h).smul (j.fst.andThen (hg.grad hf hd))).pair
    (j.fst.andThen ((((hg.mi hd).mm (hg.hess hf hd)).tr.neg).div
      (const (c := (4 : ℝ))) (by norm_num)))

lemma space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : S.Ix → E → V 4} {x : E} (h : S.Varies f x) :
    S.Varies (fun i a => sp (f i a)) x :=
  h.post contDiff_sp.contDiffAt

lemma pack {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : S.Ix → E → ℝ} {f : S.Ix → E → V 3} {x : E}
    (ht : S.Varies t x) (hf : S.Varies f x) :
    S.Varies (fun i a => tx (t i a) (f i a)) x :=
  (ht.pair hf).post (contDiffAt_fst.tx contDiffAt_snd)

end Stage.Varies

/-! ## Coverage, uniqueness and dependence of the cuts -/

abbrev fullCap (w : CapWing) (R : ℝ) : Box := ⟨w.area R, R, w.c, w.v, 0, 0⟩
def first (R : ℝ) := ret (10 * R)

/-- Generator calibration, with strict interior of the static part disjoint
from the bent cuts. No higher measurement claims yet. -/
structure Plate (w : CapWing) (R : ℝ) : Prop extends Album w R where
  life (u) {n} : n ≠ 0 →
    (fullCap w R).gen.Lives (first R) ((fullCap w R).rim n) u
  maps (u) {n} : n ≠ 0 →
    (fullCap w R).cut u n ∈ w.face R ∧ (fullCap w R).cut u n ≠ w.v
  scale_pos (u) {n} : n ≠ 0 → 0 < (fullCap w R).scale u n
  exact_cut {u n} : u ≤ first R → n ≠ 0 →
    (fullCap w R).cut u n = ringCut R (rho u) n ∧ (fullCap w R).scale u n = R⁻¹
  bent_cut {u n} : n ≠ 0 → ((fullCap w R).cut u n ∈ w.K ↔ first R ≤ u)
  covers {p} : p ∈ w.face R → p ≠ w.v → ∃ u n, n ≠ 0 ∧ (fullCap w R).cut u n = p
  unique {u v x y} : x ≠ 0 → y ≠ 0 →
    (fullCap w R).cut u x = (fullCap w R).cut v y → u = v ∧ dir x = dir y
  sphere (u) {n} : rad n = 1 →
    (fullCap w R).scale u n ^ 2 • pullback ((fullCap w R).cut u) w.c.g n = screen n

def shoot (b : Box) (u) (n) := (b.cut u n, b.scale u n)
def Hits (b : Box) (u) (n) := b.gen.Lives b.early (b.rim n) u

lemma good (b : Box) : b.gen.Good := odeC_good (rhs b.c)

variable {b : Box} {u : ℝ} {n : V 3}

lemma slope (h : Hits b u n) :
    HasDerivAt (fun t => shoot b t n) (rhs b.c (u, shoot b u n)) u :=
  ((good b).sol_flow _ _ u h).2.hasDerivAt
    (((good b).isOpen_life _ _).mem_nhds h)

variable {R : ℝ} {w : CapWing}

/-- Same fields through a reference ray imply the same calibration flow.
A one-way comparison, on a finite interval. -/
lemma transfer (b b' : Box) (u) (n) (h : Hits b u n) (hR : b.R = b'.R)
    (he : ∀ t ∈ uIcc b.early u,
      b.c.g =ᶠ[𝓝 (b.cut t n)] b'.c.g ∧
      b.c.Ω =ᶠ[𝓝 (b.cut t n)] b'.c.Ω) :
    Hits b' u n ∧ shoot b' u n = shoot b u n := by
  have start : b'.early = b.early := by simp only [Box.early, hR]
  have rim : b'.rim n = shoot b b.early n := by
    change _ = b.gen.flow ..
    rw [Evolution.flow_self]
    simp only [Box.rim, hR]
  have hs : b'.gen.Sol (fun t => shoot b t n) (uIcc b.early u) := by
    intro t ht
    have agrees : rhs b'.c =ᶠ[𝓝 (t, shoot b t n)] rhs b.c := by
      have cont : Tendsto (fun z => z.2.1) (𝓝 (t, shoot b t n)) (𝓝 (b.cut t n)) :=
        continuous_snd.fst.continuousAt
      filter_upwards [cont.eventually (he t ht).1.eventually_nhds,
        cont.eventually (he t ht).2.eventually_nhds] with z hg hf
      simp only [rhs, grad_congr hg.self_of_nhds hf, hessian_congr hg hf, hg.self_of_nhds]
    have ht' := (good b).uIcc_life h ht
    have cd : ContDiffAt ℝ 1 (rhs b.c) (t, shoot b t n) := (good b).finish ht'
    refine ⟨cd.congr_of_eventuallyEq agrees, ?_⟩
    change HasDerivWithinAt _ (rhs b'.c _) _ _
    rw [agrees.self_of_nhds]
    exact (slope ht').hasDerivWithinAt
  change b'.gen.Lives .. ∧ b'.gen.flow .. = _
  rw [start, rim]
  exact ⟨(good b').lives_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc,
    (good b').eq_of_sol isPreconnected_uIcc hs left_mem_uIcc right_mem_uIcc⟩

/-- Empty parameters. -/
def trivialStage : Stage := ⟨Unit, (), ⊥⟩

lemma Album.rhs_cd (h : Album w R) (u c) {p} (hp : p ∈ w.face R) (hc : c ≠ 0) :
    ContDiffAt ℝ ∞ (rhs w.c) (u, p, c) :=
  (Varies.gen (z := (u, p, c)) (c := fun _ : trivialStage.Ix => w.c)
    (Varies.fix (h.metric hp).contDiffAt) (Varies.fix (h.cd hp)) (h.metric hp).det_ne hc).cd

structure Parent (w : CapWing) (R : ℝ) (b : Box) : Prop extends Album w R where
  radius_eq : b.R = R
  K : b.K = w.K
  Ω : b.c.Ω = w.c.Ω
  metric_eq {p} : p ∈ w.face R → b.c.g =ᶠ[𝓝 p] w.c.g
  calibration : b.PastCalibration
end

open ADS

variable {R : ℝ} {w : CapWing} {b : Box} {u : ℝ} {n : V 3}

namespace Album
variable (h : Album w R)
include h

lemma regular {p} (hp : p ∈ w.face R) : fderiv ℝ w.c.Ω p ≠ 0 ↔ p ≠ w.v := by
  refine ⟨fun hne e => hne (e.symm ▸ h.shape.crit), fun hne he => ?_⟩
  have ha := (h.outflow hp hne).1
  have ef : (fun i => pd i w.c.Ω p) = 0 := by ext; simp [pd, he]
  rw [gradUp, ef, Matrix.mulVec_zero] at ha
  exact (lt_irrefl _ ha)

variable [Static.API]

lemma early_flow (hu : u ≤ first R) (hn : n ≠ 0) :
    Hits (fullCap w R) u n ∧
    shoot (fullCap w R) u n = (ringCut R (rho u) n, R⁻¹) := by
  let γ t := (ringCut R (rho t) n, R⁻¹)
  have init : γ (first R) = (fullCap w R).rim n := by
    dsimp only [γ, first]
    rw [rho_ret h.far, h.rim hn]
    rfl
  have hs : (fullCap w R).gen.Sol γ (Iic (first R)) := by
    intro t ht
    obtain ⟨hr, ht'⟩ := rho_spec h.far ht
    refine ⟨(h.rhs_cd t _ (h.target hr hn).1 (inv_ne_zero h.pos.ne')).of_le
      (show 1 ≤ ∞ by decide), ?_⟩
    have d := h.velocity hr hn
    rw [ht'] at d
    change HasDerivWithinAt γ (rhs w.c (t, γ t)) _ _
    simp only [rhs, γ, h.hessian_zero hr hn, mul_zero, Matrix.trace_zero,
      neg_zero, zero_div, inv_inv]
    exact (d.prodMk (hasDerivAt_const ..)).hasDerivWithinAt
  change (fullCap w R).gen.Lives (first R) _ u ∧ (fullCap w R).gen.flow (first R) _ u = _
  rw [← init]
  exact ⟨(good _).lives_of_sol isPreconnected_Iic hs self_mem_Iic hu,
    (good _).eq_of_sol isPreconnected_Iic hs self_mem_Iic hu⟩

lemma exact_cut (hu : u ≤ first R) (hn : n ≠ 0) :
    (fullCap w R).cut u n = ringCut R (rho u) n ∧ (fullCap w R).scale u n = R⁻¹ :=
  Prod.mk.inj (h.early_flow hu hn).2

public lemma at_radius {y} (hy : 10 * R ≤ rad y) :
    (fullCap w R).cut (ret (rad y)) (dir y) = tx (Static.B 1 R y) y := by
  have hy0 := rad_pos_iff.mp (h.pos10.trans_le hy)
  have hr := h.far.trans_le hy
  rw [(h.exact_cut (ret_anti.antitoneOn h.far hr hy) (by simpa using hy0)).1, rho_ret hr]
  simp [ringCut]

public lemma early_germ (hu : u ≤ first R) (hn : n ≠ 0) :
    (fullCap w R).cut u =ᶠ[𝓝 n] ringCut R (rho u) :=
  (eventually_ne_nhds hn).mono fun _ hx => (h.exact_cut hu hx).1

lemma not_bent (hu : u < first R) (hn : n ≠ 0) :
    (fullCap w R).cut u n ∉ w.K := by
  obtain ⟨hr, e⟩ := rho_spec h.far hu.le
  rw [(h.exact_cut hu.le hn).1, h.bent, h.nonneg hr hn]
  rintro ⟨-, hk⟩
  exact hu.ne (e.symm.trans (congrArg ret (hk.antisymm hr)))

lemma inverse (hu : u ≤ first R) (hn : n ≠ 0) :
    let y := sp ((fullCap w R).cut u n)
    10 * R ≤ rad y ∧ ret (rad y) = u ∧ dir y = dir n := by
  obtain ⟨hr, e⟩ := rho_spec h.far hu
  have hp := h.pos10.trans_le hr
  dsimp only
  rw [(h.exact_cut hu hn).1, sp_ringCut, rad_scaled hp hn, dir_smul hp, dir_dir]
  exact ⟨hr, e, rfl⟩

end Album

public lemma pull_congr {g g' : V 4 → Mat 4 4} {f f' : V 3 → V 4} {x : V 3}
    (hg : g (f x) = g' (f x)) (hf : f =ᶠ[𝓝 x] f') :
    pullback f g x = pullback f' g' x := by
  rw [pullback, pullback, hg, hf.self_of_nhds, hf.jacmat_eq]

/-! ### The regular backup, after the bend -/

namespace Parent
variable (h : Parent w R b)
include h

lemma edge_eq : b.early = first R := by
  rw [Box.early, h.radius_eq]
  rfl

lemma runs (hu : first R ≤ u) (hn : n ≠ 0) : b.Runs u n :=
  h.calibration.runs hn (by rwa [h.edge_eq])

lemma end_mem (hu : first R ≤ u) (hn : n ≠ 0) : b.cut u n ∈ w.K := by
  have hr := h.runs hu hn
  rw [← h.K]
  exact hr.2.2 _ (right_mem_Icc.mpr hr.1)

lemma face (hu : first R ≤ u) (hn : n ≠ 0) :
    b.cut u n ∈ w.face R ∧ b.cut u n ≠ w.v ∧ 0 < b.scale u n := by
  obtain ⟨hf, hr, hp⟩ := h.calibration.onScri hn (h.runs hu hn)
  rw [h.Ω] at hf hr
  have hm : b.cut u n ∈ w.face R := ⟨Or.inl (h.end_mem hu hn), hf⟩
  exact ⟨hm, (h.regular hm).mp hr, hp⟩

lemma late (hu : first R ≤ u) (hn : n ≠ 0) :
    Hits (fullCap w R) u n ∧ (fullCap w R).cut u n = b.cut u n ∧
      (fullCap w R).scale u n = b.scale u n := by
  obtain ⟨hm, e⟩ := transfer b (fullCap w R) u n (h.runs hu hn).2.1 h.radius_eq (by
    rw [h.edge_eq, uIcc_of_le hu]
    exact fun _ ht => ⟨h.metric_eq (h.face ht.1 hn).1, Eventually.of_forall (congrFun h.Ω)⟩)
  exact ⟨hm, Prod.mk.inj e⟩

variable [Static.API]

lemma trajectory (u) (hn : n ≠ 0) :
    Hits (fullCap w R) u n ∧
    ((fullCap w R).cut u n ∈ w.face R ∧ (fullCap w R).cut u n ≠ w.v) ∧
    0 < (fullCap w R).scale u n := by
  rcases le_total u (first R) with hu | hu
  · rw [(h.exact_cut hu hn).1, (h.exact_cut hu hn).2]
    obtain ⟨m, -, ne⟩ := h.target (rho_spec h.far hu).1 hn
    exact ⟨(h.early_flow hu hn).1, ⟨m, ne⟩, inv_pos.mpr h.pos⟩
  · obtain ⟨hm, e, e'⟩ := h.late hu hn
    rw [e, e']
    obtain ⟨m, ne, hp⟩ := h.face hu hn
    exact ⟨hm, ⟨m, ne⟩, hp⟩

lemma in_K (hn : n ≠ 0) : (fullCap w R).cut u n ∈ w.K ↔ first R ≤ u := by
  refine ⟨fun hm => le_of_not_gt (fun hu => h.not_bent hu hn hm), fun hu => ?_⟩
  rw [(h.late hu hn).2.1]
  exact h.end_mem hu hn

public lemma plate : Plate w R where
  toAlbum := h.toAlbum
  life u _ hn := (h.trajectory u hn).1
  maps u _ hn := (h.trajectory u hn).2.1
  scale_pos u _ hn := (h.trajectory u hn).2.2
  exact_cut := h.exact_cut
  bent_cut := h.in_K
  covers {p} hp hne := by
    rcases le_total (p 0) 0 with ht | ht
    · obtain ⟨m, e⟩ := h.early.mp ⟨hp, ht⟩
      have hn := rad_pos_iff.mp (h.pos10.trans_le m)
      refine ⟨_, _, show dir (sp p) ≠ 0 by simpa using hn, (h.at_radius m).trans ?_⟩
      rw [← e, tx_sp]
    · have hm : p ∈ b.K := by rw [h.K]; exact h.bent.mpr ⟨hp.1, ht⟩
      obtain ⟨u, n, hn, hr, e⟩ := h.calibration.cover hm (by rw [h.Ω]; exact hp.2)
        (by rw [h.Ω]; exact (h.regular hp).mpr hne)
      exact ⟨u, n, hn, (h.late (h.edge_eq ▸ hr.1) hn).2.1.trans e⟩
  unique {u v x y} hx hy e := by
    have ht : first R ≤ u ↔ first R ≤ v := by rw [← h.in_K hx, e, h.in_K hy]
    by_cases hu : first R ≤ u
    · have hv := ht.mp hu
      rw [(h.late hu hx).2.1, (h.late hv hy).2.1] at e
      exact h.calibration.unique hx (h.runs hu hx) hy (h.runs hv hy) e
    · have a := h.inverse (le_of_not_ge hu) hx
      have b' := h.inverse (le_of_not_ge (ht.not.mp hu)) hy
      rw [e] at a
      exact ⟨a.2.1.symm.trans b'.2.1, a.2.2.symm.trans b'.2.2⟩
  sphere u {n} hn := by
    rcases le_total u (first R) with hu | hu
    · rw [(h.exact_cut hu (nz hn)).2, pull_congr rfl (h.early_germ hu (nz hn))]
      exact h.round (rho_spec h.far hu).1 hn
    · have hg := (h.metric_eq (h.face hu (nz hn)).1).self_of_nhds
      have he : b.cut u =ᶠ[𝓝 n] (fullCap w R).cut u :=
        (eventually_ne_nhds (nz hn)).mono fun _ hx => (h.late hu hx).2.1.symm
      rw [(h.late hu (nz hn)).2.2, ← pull_congr hg he]
      exact h.calibration.round hn (h.runs hu (nz hn))

end Parent

/-! ## Regular propagation along the cuts -/

@[expose] public section
open Stage

/-- Smooth path family input. Only reference point itself
needs a calibrated completion. -/
structure Story (S : Stage) (w : S.Ix → CapWing) (R : ℝ) : Prop extends Plate (w S.o) R where
  reg_g {p} : p ∈ (w S.o).face R → S.Varies (fun i => (w i).c.g) p
  reg_Ω {p} : p ∈ (w S.o).face R → S.Varies (fun i => (w i).c.Ω) p

lemma Plate.fixed (h : Plate w R) : Story trivialStage (fun _ => w) R where
  toPlate := h
  reg_g hp := Varies.fix (h.metric hp).contDiffAt
  reg_Ω hp := Varies.fix (h.cd hp)

def cut (w : CapWing) (R : ℝ) (z : V 4) := (fullCap w R).cut (z 0) (sp z)
def scale (w : CapWing) (R : ℝ) (z : V 4) := (fullCap w R).scale (z 0) (sp z)

namespace Story
variable {S : Stage} {w : S.Ix → CapWing} (h : Story S w R) {z : V 4}
include h

lemma reg_shoot (hz : sp z ≠ 0) :
    S.Varies (fun i p => (cut (w i) R p, scale (w i) R p)) z := by
  let b i := fullCap (w i) R
  let launch (i : S.Ix) (p : V 4) := ((b i).early, (b i).rim (sp p), p 0)
  have hr : S.Varies launch z := by
    have j := Varies.id (S := S) (x := z)
    have d := j.space.post (contDiffAt_dir hz)
    have r := (Varies.const (c := (0 : ℝ))).pack ((Varies.const (c := 10 * R)).smul d)
    exact (Varies.const (c := first R)).pair ((r.pair (Varies.const (c := R⁻¹))).pair (j.app 0))
  refine (hr.solve (v := fun i _ => rhs (w i).c) (h.life _ hz) ?_).1
  intro u _
  have hp := (h.maps u hz).1
  exact (Varies.id (x := (z, u, shoot (b S.o) u (sp z)))).snd.andThen
    (Varies.gen (c := fun i => (w i).c)
      (h.reg_g hp) (h.reg_Ω hp) (h.metric hp).det_ne (h.scale_pos u hz).ne')

lemma reg_cut (hz : sp z ≠ 0) : S.Varies (fun i => cut (w i) R) z :=
  (h.reg_shoot hz).fst

lemma reg_scale (hz : sp z ≠ 0) : S.Varies (fun i => scale (w i) R) z :=
  (h.reg_shoot hz).snd

end Story

lemma cut_tx (w : CapWing) (R u : ℝ) (n : V 3) :
    cut w R (tx u n) = (fullCap w R).cut u n := by rw [cut, tx_zero, sp_tx]

lemma scale_tx (w : CapWing) (R u : ℝ) (n : V 3) :
    scale w R (tx u n) = (fullCap w R).scale u n := by rw [scale, tx_zero, sp_tx]

lemma cut_dir (b : Box) (u n) : b.cut u (dir n) = b.cut u n := by
  simp [Box.cut, Box.rim]

lemma scale_dir (b : Box) (u n) : b.scale u (dir n) = b.scale u n := by
  simp [Box.scale, Box.rim]

namespace Plate
variable (h : Plate w R) {z : V 4}
include h

lemma cd_cut (hz : sp z ≠ 0) : ContDiffAt ℝ ∞ (cut w R) z :=
  (h.fixed.reg_cut hz).cd

lemma cd_scale (hz : sp z ≠ 0) : ContDiffAt ℝ ∞ (scale w R) z :=
  (h.fixed.reg_scale hz).cd

lemma cd_cut₂ (u) (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (fullCap w R).cut) (u, n) := by
  rw [show Function.uncurry (fullCap w R).cut = cut w R ∘ Function.uncurry tx
    from funext fun _ => (cut_tx ..).symm]
  exact (h.cd_cut (by rwa [Function.uncurry_apply_pair, sp_tx])).comp _
    (contDiffAt_fst.tx contDiffAt_snd)

lemma cd_scale₂ (u) (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (fullCap w R).scale) (u, n) := by
  rw [show Function.uncurry (fullCap w R).scale = scale w R ∘ Function.uncurry tx
    from funext fun _ => (scale_tx ..).symm]
  exact (h.cd_scale (by rwa [Function.uncurry_apply_pair, sp_tx])).comp _
    (contDiffAt_fst.tx contDiffAt_snd)

lemma cd_ring (u) (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ ((fullCap w R).cut u) n :=
  (h.cd_cut₂ u hn).comp (f := fun n => (u, n)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma pd_cut (u) (hn : n ≠ 0) (i) :
    pd i ((fullCap w R).cut u) n = pd i.succ (cut w R) (tx u n) := by
  rw [← pd_tx_right (reg (h.cd_cut (by rwa [sp_tx])))]
  simp only [cut_tx]

lemma velocity (u) (hn : n ≠ 0) :
    pd 0 (cut w R) (tx u n) = ((fullCap w R).scale u n)⁻¹ •
      gradUp w.c.g w.c.Ω ((fullCap w R).cut u n) := by
  have hd := hasDerivAt_tx_left (reg (h.cd_cut (z := tx u n) (by rwa [sp_tx])))
  simp only [cut_tx] at hd
  exact hd.unique (slope (b := fullCap w R) (h.life u hn)).fst

end Plate
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
