module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Paced motion

To use damping in chamber time, we implement a *paced* ray motion on
the punctured phase space. It agrees with chamber time on outer
regions, and radial change differs from travel duration by a bounded
amount on outward rays.

In the first part momentum is not projectivized; then we project,
and show a ray-by-ray criterion for long-time estimates.

We show completeness and finite-time regularity under the local
compactness hypothesis `Modeled Base`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
set_option autoImplicit false

section
open Bichar hiding domain
open Driver Cyl Ultra Real _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {g : Fabric} {z : Pt} {r : ℝ}

structure Basic (g : Fabric) : Prop where
  base : Base g
  cd : ∀ x ∈ X, ContDiffAt ℝ 2 g x

def pace (g : Fabric) (z : Pt) : ℝ :=
  (Timer.form z.1 (rad z.1 • tang (met g z.1) z.2))⁻¹

def jump (g : Fabric) (z : Pt) : ℝ := pace g z * rad z.1

def vf (g : Fabric) (z : Pt) : Pt :=
  jump g z • (tang (met g z.1) z.2, force (met g) z.1 z.2)

structure Dom (z : Pt) : Prop where
  x : z.1 ≠ 0
  p : z.2 ≠ 0

theorem dom {z : Pt} (hz : z ∈ domain) : Dom z := ⟨hz.1, hz.2⟩
theorem open_domain : IsOpen domain := isOpen_X.prod isOpen_compl_singleton
theorem shell_dom (hz : z ∈ shell) : Dom z :=
  ⟨hz.1, rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.2.1)⟩

namespace Dom
variable (hz : Dom z)
include hz

theorem mem : z ∈ domain := ⟨hz.x, hz.p⟩
theorem rx : 0 < rad z.1 := rad_pos_iff.mpr hz.x
theorem rp : 0 < rad z.2 := rad_pos_iff.mpr hz.p
theorem eventually : ∀ᶠ y in 𝓝 z, Dom y :=
  (open_domain.eventually_mem hz.mem).mono fun _ => dom

theorem scale (hr : 0 < r) : Dom (scale r z) := ⟨smul_ne_zero hr.ne' hz.x, hz.p⟩
theorem scaleP (hr : 0 < r) : Dom (scaleP r z) := ⟨hz.x, smul_ne_zero hr.ne' hz.p⟩

end Dom

namespace Basic
variable (h : Basic g)
include h

theorem sliced (hz : Dom z) : Sliced (met g z.1) := h.base.good _ hz.x
theorem regular {x : V 4} (hx : x ∈ X) : Regular (met g) x :=
  ⟨contDiffAt_met (h.cd x hx), (isOpen_X.eventually_mem hx).mono h.base.good⟩

private theorem drive (hz : Dom z) (hr : 0 < r) :
    Timer.Forward g z.1 (r • tang (met g z.1) z.2) :=
  ⟨h.base, hz.x, (tang_causal (h.sliced hz) hz.p).smul hr.le, smul_ne_zero hr.ne' (by
    intro e; simpa using congrFun e 0)⟩

theorem pace_pos (hz : Dom z) : 0 < pace g z :=
  inv_pos.mpr (h.drive hz hz.rx).form_pos

theorem jump_pos (hz : Dom z) : 0 < jump g z :=
  mul_pos (h.pace_pos hz) hz.rx

theorem forward (hz : Dom z) : Timer.Forward g z.1 (vf g z).1 :=
  h.drive hz (h.jump_pos hz)

theorem unit (hz : Dom z) : Timer.form z.1 (vf g z).1 = 1 := by
  rw [vf, Prod.smul_fst, jump, mul_smul, map_smul, smul_eq_mul, pace]
  exact inv_mul_cancel₀ (h.drive hz hz.rx).form_pos.ne'

variable {ι : Type*} {l : Filter ι} {gi : ι → Fabric} {n : ℕ∞ω}

theorem tends_tang (hz : Dom z) (ht : TendsCAt n l gi g z.1) :
    TendsCAt n l (fun i (z : Pt) => tang (met (gi i) z.1) z.2)
      (fun z => tang (met g z.1) z.2) z :=
  ((tendsCAt_fst.andThen (tendsCAt_met ht)).prodMk tendsCAt_snd).post
    (cd_tang (h.sliced hz) hz.p)

theorem tends_pace (hz : Dom z) (hn : n ≤ ∞) (ht : TendsCAt n l gi g z.1) :
    TendsCAt n l (fun i => pace (gi i)) (pace g) z :=
  ((tendsCAt_fst.post ((Timer.cd_form hz.x).of_le hn)).clm_apply
    ((tendsCAt_fst.post (contDiffAt_rad hz.x)).smul (h.tends_tang hz ht))).inv
    (h.drive hz hz.rx).form_pos.ne'

theorem tends_vf (hz : Dom z) (hn : n ≤ ∞) (ht : TendsCAt (n + 1) l gi g z.1) :
    TendsCAt n l (fun i => vf (gi i)) (vf g) z := by
  have ht' := ht.of_le (le_self_add (a := n))
  suffices hf : TendsCAt n l (fun i (z : Pt) => force (met (gi i)) z.1 z.2)
      (fun z => force (met g) z.1 z.2) z by
    have hJ := (h.tends_pace hz hn ht').mul (tendsCAt_fst.post (contDiffAt_rad hz.x))
    have h' := hJ.smul ((h.tends_tang hz ht').prodMk hf)
    exact h'
  let s (z : Pt) := (z.1 0, sp z.1, z.2)
  have hs : ContDiff ℝ n s :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).prodMk
      ((contDiff_sp.comp contDiff_fst).prodMk contDiff_snd)
  have hf := tends_field (gi := fun i => met (gi i)) (g := met g) (l := l) (n := n)
    (s := (s z).1) (e := (s z).2)
    (by simpa [s] using tendsCAt_met ht) (by simpa [s] using h.sliced hz) hz.p
  have e := ((hs.contDiffAt (x := z)).tendsCAt.andThen hf).snd
  simpa only [s, Bichar.field, tx_sp] using e

theorem cd_pace (hz : Dom z) (hn : n ≤ ∞) (ht : ContDiffAt ℝ n g z.1) :
    ContDiffAt ℝ n (pace g) z :=
  (h.tends_pace (l := pure ()) hz hn ht.tendsCAt).contDiffAt

theorem cd_vf (hz : Dom z) (hn : n ≤ ∞) (ht : ContDiffAt ℝ (n + 1) g z.1) :
    ContDiffAt ℝ n (vf g) z :=
  (h.tends_vf (l := pure ()) hz hn ht.tendsCAt).contDiffAt

theorem cd1_vf (hz : Dom z) : ContDiffAt ℝ 1 (vf g) z :=
  h.cd_vf hz (by simp) (h.cd _ hz.x)

end Basic

/-! ## Scaling laws -/

theorem pace_scaleP (hr : 0 < r) (g : Fabric) (z : Pt) :
    pace g (scaleP r z) = pace g z := by
  simp [pace, scaleP, tang_smul _ _ hr]

theorem vf_scaleP (hr : 0 < r) (g : Fabric) (z : Pt) :
    vf g (scaleP r z) = scaleP r (vf g z) := by
  rw [vf, jump, pace_scaleP hr]
  apply Prod.ext
  · simp [scaleP, vf, jump, tang_smul _ _ hr]
  · simp [scaleP, vf, jump, force_smul _ _ _ hr.le, smul_comm _ r]

def dya (j : ℤ) : ℝ := 2 ^ j
theorem dpos (j : ℤ) : 0 < dya j := by unfold dya; positivity
theorem dneg (j : ℤ) : dya (-j) = (dya j)⁻¹ := zpow_neg _ _

theorem rad_scale {n : ℕ} (hr : 0 < r) (x : V n) :
    rad (r • x) = r * rad x := by rw [rad_smul, abs_of_pos hr]

theorem met_scale (g : Fabric) (j : ℤ) (x : V 4) :
    met g (dya j • x) = met (recenter j g) x := rfl

theorem pace_scale (g : Fabric) (j : ℤ) (hz : Dom z) :
    pace g (scale (dya j) z) = pace (recenter j g) z := by
  rw [pace, scale_apply, rad_scale (dpos j), mul_smul,
    Timer.form_scale hz.x (dpos j)]
  rfl

theorem force_scale (g : Fabric) (j : ℤ) (x : V 4) (p : V 3) :
    dya j • force (met g) (dya j • x) p = force (met (recenter j g)) x p := by
  rw [force, force, smul_neg, ← sp_smul]
  congr 2
  ext i
  simp only [Pi.smul_apply, grad, pd]
  simp_rw [← met_scale]
  conv_rhs =>
    rw [fderiv_comp_smul (dya j) (f := fun y => ham (met g y) p)]
  rfl

theorem vf_scale (g : Fabric) (j : ℤ) (hz : Dom z) :
    vf g (scale (dya j) z) = scale (dya j) (vf (recenter j g) z) := by
  simp only [vf, jump, pace_scale _ _ hz]
  simp only [scale_apply, rad_scale (dpos j), met_scale]
  rw [mul_left_comm _ (dya j), mul_smul]
  apply Prod.ext
  · rfl
  · simp only [Prod.smul_snd]
    rw [smul_comm, force_scale]

theorem Basic.shift (h : Basic g) (j : ℤ) : Basic (recenter j g) :=
  ⟨h.base.recenter j, fun _ hx => (h.cd _ (smul_ne_zero (dpos j).ne' hx)).comp _
    (contDiffAt_id.const_smul _)⟩

/-! ## Bounds -/

def dirRatio (G : Mat 4 4) (p : V 3) : ℝ :=
  rad (wav G p) / (-aff G p)

def lenRatio (G : Mat 4 4) (p : V 3) : ℝ :=
  ell (wav G p) - ell p

def speed (g : Fabric) (z : Pt) : ℝ :=
  max 1 (max (max (pace g z) (pace g z)⁻¹)
    (max (max |fderiv ℝ ell z.1 (vf g z).1| |fderiv ℝ ell z.2 (vf g z).2|)
      (max (dirRatio (met g z.1) z.2) |lenRatio (met g z.1) z.2|)))

def Limit (g : Fabric) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ ⦃z⦄, Dom z → speed g z ≤ C

structure Strong (g : Fabric) : Prop extends Basic g where
  bounded : ∃ C, Limit g C

theorem fderiv_ell_scale {n : ℕ} (hr : 0 < r) {x : V n} (hx : x ≠ 0) (v : V n) :
    fderiv ℝ ell (r • x) (r • v) = fderiv ℝ ell x v := by
  have e : (fun y => ell (r • y)) =ᶠ[𝓝 x] fun y => log r + ell y :=
    (eventually_ne_nhds hx).mono fun _ hy => Timer.ell_scale hy hr
  rw [map_smul, ← smul_apply, ← fderiv_comp_smul,
      e.fderiv_eq, fderiv_const_add]

theorem speed_scale (g : Fabric) (j : ℤ) (hz : Dom z) :
    speed g (scale (dya j) z) = speed (recenter j g) z := by
  rw [speed, pace_scale g j hz, vf_scale g j hz, scale_apply, scale_apply,
    fderiv_ell_scale (dpos j) hz.x]
  rfl

theorem Basic.speed_scaleP (h : Basic g) (hr : 0 < r) (hz : Dom z) :
    speed g (scaleP r z) = speed g z := by
  have hn := (wav_spec (h.sliced hz) hz.p).ne
  rw [speed, speed, pace_scaleP hr, vf_scaleP hr]
  simp only [scaleP, fderiv_ell_scale hr hz.p, dirRatio, lenRatio, wav_smul _ _ hr.le,
    aff_smul _ _ hr.le, Timer.ell_scale hn hr, Timer.ell_scale hz.p hr, add_sub_add_left_eq_sub,
    rad_scale hr, ← mul_neg, mul_div_mul_left _ _ hr.ne']

variable {C : ℝ}

theorem Limit.shift (h : Limit g C) (j : ℤ) : Limit (recenter j g) C :=
  ⟨h.1, fun _ hz => by rw [← speed_scale _ _ hz]; exact h.2 (hz.scale (dpos j))⟩

theorem Limit.pos (h : Limit g C) : 0 < C := zero_lt_one.trans_le h.1

theorem Limit.bounds (h : Limit g C) (hz : Dom z) :
    ((pace g z ≤ C ∧ (pace g z)⁻¹ ≤ C) ∧
    (|fderiv ℝ ell z.1 (vf g z).1| ≤ C ∧ |fderiv ℝ ell z.2 (vf g z).2| ≤ C) ∧
    (dirRatio (met g z.1) z.2 ≤ C ∧ |lenRatio (met g z.1) z.2| ≤ C)) := by
  have e := h.2 hz
  simp only [speed, max_le_iff] at e
  exact e.2

theorem Strong.shift (h : Strong g) (j : ℤ) : Strong (recenter j g) :=
  ⟨h.toBasic.shift j, h.bounded.imp fun _ hl => hl.shift j⟩

private theorem tendsto_dell {n : ℕ} {x v : V n} {xi vi : Hy (V n)}
    (hx : x ≠ 0) (hx' : Tendsto (@xi) uf (𝓝 x)) (hv : Tendsto (@vi) uf (𝓝 v)) :
    Near (𝓝 (fderiv ℝ ell x v)) (fderiv ℝ ell xi vi) := by
  have hc := (contDiffAt_ell (m := 1) hx).continuousAt_fderiv (by simp)
  have hc' : ContinuousAt (fun y => fderiv ℝ ell y.1 y.2) (x, v) :=
    (hc.comp continuousAt_fst).clm_apply continuousAt_snd
  exact hc'.tendsto.comp (hx'.prodMk_nhds hv)

theorem Basic.near_speed {gi : Hy Fabric} {zi : Hy Pt} (h : Basic g)
    (ht : TendsCOn 2 uf (@gi) g X) (hz : Dom z) (hz' : Near (𝓝 z) zi) :
    Near (𝓝 (speed g z)) (speed gi zi) := by
  have hm := ht _ hz.x
  have hp := (h.tends_pace hz (by decide) hm).tendsto_apply hz'.tendsto
  have hv := (h.tends_vf (n := 1) hz (by simp) hm).tendsto_apply hz'.tendsto
  have hx := hz'.tendsto.fst_nhds
  have hy := hz'.tendsto.snd_nhds
  have h₁ := (tendsto_dell hz.x hx hv.fst_nhds).tendsto.abs.max
    (tendsto_dell hz.p hy hv.snd_nhds).tendsto.abs
  have hd := ((tendsCAt_met hm).tendsto_apply hx).prodMk_nhds hy
  have hs := h.sliced hz
  have hw := (cd_wav (n := 1) hs hz.p).continuousAt.tendsto.comp hd
  have ha := (cd_aff (n := 1) hs hz.p).continuousAt.tendsto.comp hd
  have h₂ := (continuous_rad.continuousAt.tendsto.comp hw).div ha.neg
    (neg_ne_zero.mpr (aff_neg hs hz.p).ne)
  have h₃ := ((contDiffAt_ell (m := 1) (wav_spec hs hz.p).ne).continuousAt.tendsto.comp hw).sub
    ((contDiffAt_ell (m := 1) hz.p).continuousAt.tendsto.comp hy)
  exact tendsto_const_nhds.max ((hp.max (hp.inv₀ (h.pace_pos hz).ne')).max
    (h₁.max (h₂.max h₃.abs)))

/-! ## Uniform speed limit by compactness -/

theorem isCompact_rad_Icc {n : ℕ} (a b : ℝ) : IsCompact {x : V n | rad x ∈ Icc a b} :=
  (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    fun _ hx => hx.2

theorem Dom.unitP (hz : Dom z) : Driver.scaleP (rad z.2)⁻¹ z ∈ shell := by
  have hr := hz.rp
  refine ⟨hz.x, ?_⟩
  change rad ((rad z.2)⁻¹ • z.2) ∈ Icc (1 / 4) 2
  rw [rad_scale (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  norm_num

theorem center {zi : Hy Pt} (hz : Ev (zi ∈ shell)) :
    ∃ (j : Hy ℤ) (yi : Hy Pt) (y : Pt), y ∈ shell ∧ Near (𝓝 y) yi ∧
      Ev (zi = scale (dya j) yi ∧ yi ∈ shell) := by
  obtain ⟨j, x, hx, hx'⟩ := dy_center (x := zi.1) (hz.mono fun h => h.1)
  obtain ⟨p, hp, hp'⟩ := (isCompact_rad_Icc (1 / 4) 2).ultrafilter_le_nhds'
    (ultra.map (fun _ : UIdx => zi.2)) (hz.mono fun h => h.2)
  refine ⟨-j, (dy j zi.1, zi.2), (x, p), ⟨hx, hp⟩, hx'.tendsto.prodMk_nhds hp', hz.mono fun h => ?_⟩
  exact ⟨Prod.ext (dy_neg_dy ..).symm rfl, smul_ne_zero (dpos _).ne' h.1, h.2⟩

section
variable [TransferAPI] {gi : Hy Fabric}

theorem ev_basic (h : Modeled Base gi) : Ev (Basic gi) :=
  h.ev_base.mono fun hi => ⟨hi.1, hi.2⟩

theorem ev_limit (h : Modeled Base gi) :
    ∃ C > 0, Ev (Strong gi ∧ Limit gi C) := by
  have hb := ev_basic h
  suffices hh : ∃ n : ℕ, Ev (∀ z ∈ shell, speed gi z ≤ n) by
    obtain ⟨n, hn⟩ := hh
    refine ⟨max 1 n, by positivity, (hb.and hn).mono fun ⟨hi, hni⟩ => ?_⟩
    have hl : Limit gi (max 1 n) :=
      ⟨le_max_left .., fun _ hz => (hi.speed_scaleP (inv_pos.mpr hz.rp) hz).symm.le.trans
        ((hni _ hz.unitP).trans (le_max_right ..))⟩
    exact ⟨⟨hi, _, hl⟩, hl⟩
  apply uniformize
  · exact Ev.of_forall fun _ _ _ h h' hz => (h' hz).trans (Nat.cast_le.mpr h)
  intro zi
  by_cases hz : Ev (zi ∈ shell)
  swap; · exact ⟨0, ev_imp.mpr fun h => (hz h).elim⟩
  obtain ⟨j, yi, y, hy, hy', he⟩ := center hz
  obtain ⟨g, hg, ht⟩ := h j
  have hg' : Basic g := ⟨hg, fun _ hx => (ht _ hx).contDiffAt⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (speed g y)
  refine ⟨n, ?_⟩
  filter_upwards [he, (hg'.near_speed ht (shell_dom hy) hy').ev (ge_mem_nhds hn)]
    with i hi hi' _
  rw [hi.1, speed_scale _ _ (shell_dom hi.2)]
  exact hi'

theorem ev_strong (h : Modeled Base gi) : Ev (Strong gi) := by
  obtain ⟨_, _, hh⟩ := ev_limit h
  exact hh.left

theorem strong_of_model (h : Modeled Base gi) (j : Hy ℤ)
    (hg : Base g) (ht : TendsCOn 2 uf (fun _ => recenter j gi) g X) : Strong g := by
  obtain ⟨C, _, hh⟩ := ev_limit h
  have b : Basic g := ⟨hg, fun _ hx => (ht _ hx).contDiffAt⟩
  refine ⟨b, C, ev_const.mp (hh.mono fun q => q.2.1), fun z hz => ?_⟩
  exact le_of_tendsto (b.near_speed ht hz tendsto_const_nhds).tendsto
    (hh.mono fun q => (q.2.shift j).2 hz)

theorem Basic.modeled {p : ℕ} (hg : Basic g) (hp : 0 < p) (he : Echo p g)
    {P : Fabric → Prop} (hs : StableRecenter P) (hP : P g) : Modeled P g :=
  Modeled.of_echo hs hP hp he (Ev.of_forall he) (fun x hx => (hg.cd x hx).tendsCAt)

theorem Basic.strong {p : ℕ} (hg : Basic g) (hp : 0 < p) (he : Echo p g) : Strong g :=
  ev_const.mp (ev_strong (hg.modeled hp he stableBase hg.base))

end

/-! ## Motion -/

def motion (g : Fabric) : Evolution Pt :=
  ode (Prod.snd ⁻¹' domain) (fun z => vf g z.2)

def ψ (g : Fabric) (t : ℝ) (z : Pt) : Pt := (motion g).flow 0 z t

theorem ψ_zero (g : Fabric) (z : Pt) : ψ g 0 z = z := (motion g).flow_self 0 z

theorem Basic.good (h : Basic g) : (motion g).Good :=
  ode_good (open_domain.preimage continuous_snd) fun _ hz =>
    OdeAt.of_contDiffAt ((h.cd1_vf (dom hz)).comp _ contDiffAt_snd)

variable {t : ℝ}

private theorem ellDeriv {n : ℕ} {c : ℝ → V n} {v : V n}
    (h : HasDerivAt c v t) (hc : c t ≠ 0) :
    HasDerivAt (fun u => ell (c u)) (fderiv ℝ ell (c t) v) t :=
  ((contDiffAt_ell (m := 1) hc).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h

private theorem mvt (f f' : ℝ → ℝ)
    (hf : ∀ u ∈ uIcc 0 t, HasDerivAt f (f' u) u ∧ |f' u| ≤ C) :
    |f t - f 0| ≤ C * |t| := by
  simpa [Real.norm_eq_abs] using (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hu => (hf _ hu).1.hasDerivWithinAt)
    (C := C) (fun _ hu => by rw [Real.norm_eq_abs]; exact (hf _ hu).2)
    left_mem_uIcc right_mem_uIcc

private theorem Basic.radial (h : Basic g) (hl : Limit g C)
    (ht : (motion g).Lives 0 z t) :
    |ell (ψ g t z).1 - ell z.1| ≤ C * |t| ∧
    |ell (ψ g t z).2 - ell z.2| ≤ C * |t| := by
  let c (u : ℝ) := ψ g u z
  have hd (u : ℝ) (hu : u ∈ uIcc 0 t) :
      HasDerivAt c (vf g (c u)) u ∧ Dom (c u) :=
    ⟨h.good.hasDerivAt (h.good.uIcc_life ht hu), dom (h.good.finish (h.good.uIcc_life ht hu))⟩
  constructor
  · have hh := mvt (fun u => ell (c u).1)
      (fun u => fderiv ℝ ell (c u).1 (vf g (c u)).1) (C := C) (t := t)
      (fun u hu => ⟨ellDeriv (deriv_fst (hd u hu).1) (hd u hu).2.x,
        (hl.bounds (hd u hu).2).2.1.1⟩)
    simpa [c, ψ_zero] using hh
  · have hh := mvt (fun u => ell (c u).2)
      (fun u => fderiv ℝ ell (c u).2 (vf g (c u)).2) (C := C) (t := t)
      (fun u hu => ⟨ellDeriv (deriv_snd (hd u hu).1) (hd u hu).2.p,
        (hl.bounds (hd u hu).2).2.1.2⟩)
    simpa [c, ψ_zero] using hh

private theorem band {n : ℕ} (a d : ℝ) :
    ∃ K : Set (V n), IsCompact K ∧ (∀ x ∈ K, x ≠ 0) ∧
      ∀ ⦃x : V n⦄, x ≠ 0 → |ell x - a| ≤ d → x ∈ K := by
  refine ⟨_, isCompact_rad_Icc (exp (a - d)) (exp (a + d)),
    fun _ hx => rad_pos_iff.mp ((exp_pos _).trans_le hx.1), fun x hx h => ?_⟩
  change rad x ∈ Icc _ _
  rw [← exp_ell hx]
  rw [abs_le] at h
  exact ⟨exp_le_exp.mpr (by linarith), exp_le_exp.mpr (by linarith)⟩

namespace Strong

variable (h : Strong g)
include h

theorem lives (hz : Dom z) (t : ℝ) : (motion g).Lives 0 z t := by
  obtain ⟨C, hl⟩ := h.bounded
  obtain ⟨K, hK, hK', hK''⟩ := band (n := 4) (ell z.1) (C * |t|)
  obtain ⟨L, hL, hL', hL''⟩ := band (n := 3) (ell z.2) (C * |t|)
  refine h.good.subset_life_of_isCompact isPreconnected_uIcc left_mem_uIcc
    hz.mem (hK.prod hL) ?_ ?_ right_mem_uIcc
  · exact fun _ hw => ⟨hK' _ hw.2.1, hL' _ hw.2.2⟩
  · intro u hu ht
    have hm : |u| ≤ |t| :=
      abs_le.mpr (uIcc_subset_Icc (abs_le.mp (by simp))
        (abs_le.mp le_rfl) hu)
    have hm' := mul_le_mul_of_nonneg_left hm hl.pos.le
    have hd := dom (h.good.finish ht)
    have hr := h.toBasic.radial hl ht
    exact ⟨hK'' hd.x (hr.1.trans hm'), hL'' hd.p (hr.2.trans hm')⟩

theorem radial (hl : Limit g C) (hz : Dom z) (t : ℝ) :
    |ell (ψ g t z).1 - ell z.1| ≤ C * |t| ∧
    |ell (ψ g t z).2 - ell z.2| ≤ C * |t| :=
  h.toBasic.radial hl (h.lives hz t)

theorem ψ_dom (hz : Dom z) (t : ℝ) : Dom (ψ g t z) :=
  dom (h.good.finish (h.lives hz t))

theorem ψ_deriv (hz : Dom z) (t : ℝ) :
    HasDerivAt (fun u => ψ g u z) (vf g (ψ g t z)) t :=
  h.good.hasDerivAt (h.lives hz t)

theorem paced (hz : Dom z) : Timer.Paced g (fun t => (ψ g t z).1) :=
  fun t => ⟨_, deriv_fst (h.ψ_deriv hz t), h.forward (h.ψ_dom hz t), h.unit (h.ψ_dom hz t)⟩

theorem ψ_unique (c : ℝ → Pt) (he : c 0 = z)
    (hc : ∀ t, Dom (c t) ∧ HasDerivAt c (vf g (c t)) t)
    (t : ℝ) : ψ g t z = c t := by
  rw [← he]
  exact h.good.eq_of_sol isPreconnected_univ
    (γ := c) (fun u _ => ⟨(hc u).1.mem, (hc u).2.hasDerivWithinAt⟩)
    (mem_univ 0) (mem_univ t)

theorem ψ_add (hz : Dom z) (t s : ℝ) :
    ψ g (t + s) z = ψ g t (ψ g s z) :=
  (h.ψ_unique (fun u => ψ g (u + s) z) (by simp)
    (fun u => ⟨h.ψ_dom hz _, (h.ψ_deriv hz _).comp_add_const u s⟩) t).symm

theorem ψ_scale (hz : Dom z) (j : ℤ) (t : ℝ) :
    ψ g t (scale (dya j) z) = scale (dya j) (ψ (recenter j g) t z) := by
  refine h.ψ_unique (fun u => scale (dya j) (ψ (recenter j g) u z))
    (by rw [ψ_zero]) (fun u => ?_) t
  have hd := (h.shift j).ψ_dom hz u
  refine ⟨hd.scale (dpos j), ?_⟩
  rw [vf_scale g j hd]
  exact (scale _).hasFDerivAt.comp_hasDerivAt u ((h.shift j).ψ_deriv hz u)

theorem ψ_scaleP (hz : Dom z) (hr : 0 < r) (t : ℝ) :
    ψ g t (scaleP r z) = scaleP r (ψ g t z) := by
  refine h.ψ_unique (fun u => scaleP r (ψ g u z))
    (by rw [ψ_zero]) (fun u => ?_) t
  refine ⟨(h.ψ_dom hz u).scaleP hr, ?_⟩
  rw [vf_scaleP hr]
  exact (deriv_fst (h.ψ_deriv hz u)).prodMk ((deriv_snd (h.ψ_deriv hz u)).const_smul r)

open Function

private theorem tends_ψ' {gi : Hy Fabric} {n : ℕ∞ω}
    (hi : Ev (Basic gi)) (hn : 1 ≤ n) (hn' : n ≤ ∞)
    (ht : TendsCOn (n + 1) uf (@gi) g X)
    (hz : Dom z) (t : ℝ) :
    TendsCAt n uf (fun _ => uncurry (ψ gi)) (uncurry (ψ g)) (t, z) := by
  have hg : Ev ((motion gi).Good) := hi.mono fun h => h.good
  unfold motion at hg
  have he := (h.good.tendsCAt_flowMap (h.lives hz t) hg hn
    (hn'.trans_lt (by simp)).ne
    (fun u _ => tendsto_snd.eventually (h.good.isOpen_domain.eventually_mem
      (h.good.finish (h.lives hz u))))
    (fun u _ =>
      (tendsCAt_snd (p := (u, ψ g u z))).andThen
        (h.tends_vf (h.ψ_dom hz u) hn' (ht _ (h.ψ_dom hz u).x)))).1
  exact ((tendsCAt_fixed (x := (t, z)) (c := (0 : ℝ))).prodMk
    (tendsCAt_snd.prodMk tendsCAt_fst)).andThen he

theorem tends_ψ {gi : Hy Fabric}
    (hi : Ev (Basic gi)) (ht : TendsCOn 2 uf (@gi) g X)
    (hz : Dom z) (t : ℝ) :
    TendsCAt 1 uf (fun _ => uncurry (ψ gi)) (uncurry (ψ g)) (t, z) :=
  h.tends_ψ' hi le_rfl (by simp) ht hz t

theorem cd1_ψ (hz : Dom z) (t : ℝ) :
    ContDiffAt ℝ 1 (uncurry (ψ g)) (t, z) :=
  (h.tends_ψ (Ev.of_forall h.toBasic) (fun _ hx => (h.cd _ hx).tendsCAt) hz t).contDiffAt

theorem cd_ψ {n : ℕ∞ω} (hn : n ≤ ∞) (hc : ∀ x ∈ X, ContDiffAt ℝ (n + 1) g x)
    (hz : Dom z) (t : ℝ) : ContDiffAt ℝ n (uncurry (ψ g)) (t, z) := by
  rcases le_total n 1 with hle | hle
  · exact (h.cd1_ψ hz t).of_le hle
  exact (h.tends_ψ' (Ev.of_forall h.toBasic) hle hn
    (fun _ hx => (hc _ hx).tendsCAt) hz t).contDiffAt

end Strong

/-! ## Reparametrization in physical slice time -/

open Function

private theorem inv_aux {f d : ℝ → ℝ} (hd : ∀ u, HasDerivAt f (d u) u) (hp : ∀ u, 0 < d u) :
    LeftInverse (invFun f) f ∧ ∀ u, HasDerivAt (invFun f) (d u)⁻¹ (f u) := by
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (hd _).continuousAt
  have hm : StrictMono f := strictMono_of_deriv_pos fun u => by rw [(hd u).deriv]; exact hp u
  have hi := leftInverse_invFun hm.injective
  refine ⟨hi, fun u => ?_⟩
  have he : ∀ᶠ y in 𝓝 (f u), f (invFun f y) = y := by
    obtain ⟨a, ha⟩ := exists_lt u
    obtain ⟨b, hb⟩ := exists_gt u
    filter_upwards [Icc_mem_nhds (hm ha) (hm hb)] with y hy
    obtain ⟨v, -, rfl⟩ := intermediate_value_Icc (ha.trans hb).le hc.continuousOn hy
    rw [hi v]
  refine HasDerivAt.of_local_left_inverse ?_ (by rw [hi u]; exact hd u) (hp u).ne' he
  rw [ContinuousAt, hi u]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [he, lt_mem_nhds (hm ha)] with y hy hy' using
      hm.lt_iff_lt.mp (by rw [hy]; exact hy')
  · filter_upwards [he, gt_mem_nhds (hm hb)] with y hy hy' using
      hm.lt_iff_lt.mp (by rw [hy]; exact hy')

def phase (z : Pt) : Phase := (sp z.1, z.2)

namespace Strong

variable (h : Strong g)
include h

theorem deriv_time (hz : Dom z) (t : ℝ) :
    HasDerivAt (fun s => (ψ g s z).1 0) (jump g (ψ g t z)) t := by
  have hd := hasDerivAt_pi.mp (deriv_fst (h.ψ_deriv hz t)) 0
  simpa [vf] using hd

theorem through (hz : Dom z) {U : Set (V 4)}
    (hm : ∀ s ∈ uIcc 0 t, (ψ g s z).1 ∈ U) :
    Through (met g) U (z.1 0) (phase z) ((ψ g t z).1 0) ∧
      ray (met g) (z.1 0) (phase z) ((ψ g t z).1 0) = phase (ψ g t z) := by
  let f (s : ℝ) := (ψ g s z).1 0
  let c (u : ℝ) := ψ g (invFun f u) z
  obtain ⟨he, hd⟩ := inv_aux (f := f) (h.deriv_time hz) fun s =>
    h.jump_pos (h.ψ_dom hz s)
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (h.deriv_time hz _).continuousAt
  have e (s : ℝ) : c (f s) = ψ g s z := by simp [c, he s]
  have ex (s : ℝ) : tx (f s) (phase (c (f s))).1 = (ψ g s z).1 := by rw [e]; exact tx_sp _
  rw [show z.1 0 = f 0 from by simp [f, ψ_zero]]
  change Through _ _ _ _ (f t) ∧ ray _ _ _ (f t) = _
  rw [← e t]
  refine followsThrough (c := fun u => phase (c u)) ?_ (by rw [e, ψ_zero]) ?_
  · intro u hu
    obtain ⟨s, -, rfl⟩ := intermediate_value_uIcc hc.continuousOn hu
    have hm := h.ψ_dom hz s
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Regular _ (tx _ (phase (c (f s))).1)
      rw [ex]
      exact h.regular hm.x
    · change (c (f s)).2 ≠ 0
      rw [e]
      exact hm.p
    have hc := (h.ψ_deriv hz _).scomp (f s) (hd s)
    rw [he s, vf, inv_smul_smul₀ (h.jump_pos hm).ne'] at hc
    apply HasDerivAt.hasDerivWithinAt
    simp only [Bichar.field, ex]
    rw [e]
    exact ((spCLM 3).hasFDerivAt.comp_hasDerivAt _ (deriv_fst hc)).prodMk
      (deriv_snd hc)
  · intro u hu
    obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hc.continuousOn hu
    rw [ex]
    exact hm s hs

end Strong

end

/-!
# Long-time estimates: a physical ray criterion

We project the paced motion to preserve momentum radius. Along this
flow we use a cost analogous to the chamber one, with frequency measured
relative to the cylindrical scaling and with optional charge for
cylindrical flow derivatives (projected motion).

Thanks to the finite-block argument, the strict estimates reduce to
checking each fixed half-ray separately in each limiting model.
We prepare both the frequency estimate used in the escape and
Hamiltonian bounds, and that used with derivatives in the gas estimates.
-/

open Driver Cyl Ultra Real _root_.Set _root_.Filter Function
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {g : Fabric} {z : Pt} {r : ℝ}

/-! ## Projection -/

def project (r : ℝ) (z : Pt) : Pt := scaleP (r / rad z.2) z

def φ (g : Fabric) (t : ℝ) (z : Pt) := project (rad z.2) (ψ g t z)

theorem Dom.project (hz : Dom z) (hr : 0 < r) : Dom (project r z) :=
  hz.scaleP (div_pos hr hz.rp)

theorem project_rad (hz : Dom z) (hr : 0 < r) : rad (project r z).2 = r := by
  simp [project, scaleP, rad_scale (div_pos hr hz.rp), div_mul_cancel₀ _ hz.rp.ne']

theorem project_self (hz : Dom z) : project (rad z.2) z = z := by
  simp [project, scaleP, div_self hz.rp.ne']

theorem project_mul (a b : ℝ) (z : Pt) : project (a * b) z = scaleP a (project b z) := by
  simp [project, scaleP, mul_div_assoc, mul_smul]

theorem project_scaleP (a : ℝ) (z : Pt) (hr : 0 < r) : project a (scaleP r z) = project a z := by
  simp only [project, scaleP, rad_scale hr, smul_smul]
  rw [mul_comm r, ← div_div, div_mul_cancel₀ _ hr.ne']

theorem φ_zero (g : Fabric) (hz : Dom z) : φ g 0 z = z := by
  rw [φ, ψ_zero, project_self hz]

namespace Strong

variable (h : Strong g)
include h

theorem φ_dom (hz : Dom z) (t : ℝ) : Dom (φ g t z) :=
  (h.ψ_dom hz t).project hz.rp

theorem φ_rad (hz : Dom z) (t : ℝ) : rad (φ g t z).2 = rad z.2 :=
  project_rad (h.ψ_dom hz t) hz.rp

theorem φ_shell (hz : z ∈ shell) (t : ℝ) : φ g t z ∈ shell :=
  ⟨(h.φ_dom (shell_dom hz) t).x, show rad (φ g t z).2 ∈ Icc _ _ from by
    rw [h.φ_rad (shell_dom hz)]; exact hz.2⟩

theorem φ_scale (hz : Dom z) (j : ℤ) (t : ℝ) :
    φ g t (scale (dya j) z) = scale (dya j) (φ (recenter j g) t z) := by
  rw [φ, h.ψ_scale hz]
  rfl

theorem φ_scaleP (hz : Dom z) (hr : 0 < r) (t : ℝ) :
    φ g t (scaleP r z) = scaleP r (φ g t z) := by
  rw [φ, h.ψ_scaleP hz hr, project_scaleP _ _ hr]
  change project (rad (r • z.2)) _ = _
  rw [rad_scale hr, project_mul]; rfl

theorem φ_add (hz : Dom z) (t s : ℝ) : φ g (t + s) z = φ g t (φ g s z) := by
  have a := h.ψ_dom hz s
  have r := div_pos hz.rp a.rp
  rw [φ, φ, h.φ_rad hz, h.ψ_add hz]
  rw [show ψ g t (φ g s z) = _ from h.ψ_scaleP a r t, project_scaleP _ _ r]

theorem φ_back (hz : Dom z) (t : ℝ) : φ g (-t) (φ g t z) = z := by
  rw [← h.φ_add hz, neg_add_cancel, φ_zero _ hz]

end Strong

theorem cd_project {m : ℕ∞ω} (r : ℝ) (hz : Dom z) :
    ContDiffAt ℝ m (uncurry project) (r, z) :=
  have c : ContDiffAt ℝ m (fun y : ℝ × Pt => y.2.2) (r, z) := contDiffAt_snd.snd
  have d := (contDiffAt_rad hz.p).comp (f := fun y : ℝ × Pt => y.2.2) (r, z) c
  contDiffAt_snd.fst.prodMk ((contDiffAt_fst.div d hz.rp.ne').smul c)

private theorem cd_in {m : ℕ∞ω} (t : ℝ) (hz : Dom z) :
    ContDiffAt ℝ m (fun y => rad y.2.2) (t, z) :=
  (contDiffAt_rad hz.p).comp (f := fun y : ℝ × Pt => y.2.2) (t, z) contDiffAt_snd.snd

namespace Strong

variable (h : Strong g)
include h

theorem tends_φ {gi : Hy Fabric} (hi : Ev (Basic gi)) (ht : TendsCOn 2 uf (@gi) g X)
    (hz : Dom z) (t : ℝ) :
    TendsCAt 1 uf (fun _ => uncurry (φ gi)) (uncurry (φ g)) (t, z) :=
  (((cd_in t hz).tendsCAt).prodMk (h.tends_ψ hi ht hz t)).post (cd_project _ (h.ψ_dom hz t))

theorem cd_φ {n : ℕ∞ω} (hn : n ≤ ∞) (hc : ∀ x ∈ X, ContDiffAt ℝ (n + 1) g x)
    (hz : Dom z) (t : ℝ) : ContDiffAt ℝ n (uncurry (φ g)) (t, z) :=
  (cd_project _ (h.ψ_dom hz t)).comp (f := fun y : ℝ × Pt => (rad y.2.2, ψ g y.1 y.2)) (t, z)
    ((cd_in t hz).prodMk (h.cd_ψ hn hc hz t))

theorem cd1_φ (hz : Dom z) (t : ℝ) : ContDiffAt ℝ 1 (φ g t) z :=
  (h.cd_φ (n := 1) (by simp) h.cd hz t).comp _ (contDiffAt_const.prodMk contDiffAt_id)

end Strong

/-! ## Frequency change -/

def q (z : Pt) := ell z.1 + ell z.2

def Δ (g : Fabric) (t : ℝ) (z : Pt) := q (ψ g t z) - q z

theorem cd_q {n : ℕ∞ω} (hz : Dom z) : ContDiffAt ℝ n q z :=
  ((contDiffAt_ell hz.x).comp _ contDiffAt_fst).add
    ((contDiffAt_ell hz.p).comp _ contDiffAt_snd)

theorem q_scale (hz : Dom z) (hr : 0 < r) :
    q (scale r z) = log r + q z := by
  rw [q, scale_apply, Timer.ell_scale hz.x hr, add_assoc]; rfl

theorem q_scaleP (hz : Dom z) (hr : 0 < r) :
    q (scaleP r z) = log r + q z := by
  rw [q, scaleP, Timer.ell_scale hz.p hr, add_left_comm]; rfl

theorem Δ_zero (g : Fabric) (z : Pt) : Δ g 0 z = 0 := by rw [Δ, ψ_zero, sub_self]

namespace Strong

variable (h : Strong g)
include h

theorem Δ_scale (hz : Dom z) (j : ℤ) (t : ℝ) :
    Δ g t (scale (dya j) z) = Δ (recenter j g) t z := by
  rw [Δ, h.ψ_scale hz, q_scale ((h.shift j).ψ_dom hz t) (dpos _),
    q_scale hz (dpos _), add_sub_add_left_eq_sub]; rfl

theorem Δ_scaleP (hz : Dom z) (hr : 0 < r) (t : ℝ) : Δ g t (scaleP r z) = Δ g t z := by
  rw [Δ, h.ψ_scaleP hz hr, q_scaleP (h.ψ_dom hz t) hr,
    q_scaleP hz hr, add_sub_add_left_eq_sub]; rfl

theorem Δ_add (hz : Dom z) (t s : ℝ) : Δ g (t + s) z = Δ g s z + Δ g t (φ g s z) := by
  rw [φ, project, h.Δ_scaleP (h.ψ_dom hz s) (div_pos hz.rp (h.ψ_dom hz s).rp)]
  rw [Δ, Δ, Δ, h.ψ_add hz]
  abel

theorem Δ_back (hz : Dom z) (t : ℝ) : Δ g (-t) (φ g t z) = -Δ g t z :=
  eq_neg_of_add_eq_zero_right (by rw [← h.Δ_add hz, neg_add_cancel, Δ_zero])

theorem tends_Δ {gi : Hy Fabric} (hi : Ev (Basic gi)) (ht : TendsCOn 2 uf (@gi) g X)
    (hz : Dom z) (t : ℝ) :
    TendsCAt 1 uf (fun _ => uncurry (Δ gi)) (uncurry (Δ g)) (t, z) :=
  ((h.tends_ψ hi ht hz t).post (cd_q (h.ψ_dom hz t))).sub (tendsCAt_snd.post (cd_q hz))

end Strong

/-! ## Cylindrical derivative -/

def D (g : Fabric) (t : ℝ) (z : Pt) : Pt →L[ℝ] Pt :=
  scale (rad (φ g t z).1)⁻¹ ∘L fderiv ℝ (φ g t) z ∘L scale (rad z.1)

theorem scale_mul (a b : ℝ) (z : Pt) : scale (a * b) z = scale a (scale b z) := by
  simp [scale_apply, mul_smul]

theorem scale_cancel {a : ℝ} (h : a ≠ 0) (z : Pt) : scale a (scale a⁻¹ z) = z := by
  rw [← scale_mul, mul_inv_cancel₀ h, scale_apply, one_smul]

open ContinuousLinearMap in
theorem cont_scale : Continuous scale :=
  (prodL ℝ).continuous.comp ((continuous_id.smul (continuous_const
    (y := fst ℝ (V 4) (V 3)))).prodMk (continuous_const (y := snd ℝ (V 4) (V 3))))

namespace Strong

variable (h : Strong g)
include h

theorem diff (hz : Dom z) (t : ℝ) : DifferentiableAt ℝ (φ g t) z :=
  (h.cd1_φ hz t).differentiableAt one_ne_zero

theorem D_add (hz : Dom z) (t s : ℝ) :
    D g (t + s) z = D g t (φ g s z) ∘L D g s z := by
  have e : φ g (t + s) =ᶠ[𝓝 z] φ g t ∘ φ g s :=
    hz.eventually.mono fun _ hy => h.φ_add hy _ _
  apply ContinuousLinearMap.ext; intro v
  simp only [D, h.φ_add hz, e.fderiv_eq,
    fderiv_comp _ (h.diff (h.φ_dom hz s) t) (h.diff hz s),
    ContinuousLinearMap.comp_apply, scale_cancel (h.φ_dom hz s).rx.ne']

theorem D_scale (hz : Dom z) (j : ℤ) (t : ℝ) :
    D g t (scale (dya j) z) = D (recenter j g) t z := by
  let S := scale (dya j)
  have e : φ g t ∘ S =ᶠ[𝓝 z] S ∘ φ (recenter j g) t :=
    hz.eventually.mono fun _ hy => h.φ_scale hy _ _
  have d := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (h.diff (hz.scale (dpos j)) t) S.differentiableAt,
      fderiv_comp _ S.differentiableAt ((h.shift j).diff hz t), S.fderiv, S.fderiv] at d
  have k (v) : fderiv ℝ (φ g t) (S z) (S v) = S (fderiv ℝ (φ (recenter j g) t) z v) :=
    DFunLike.congr_fun d v
  have r (v : Pt) : rad (scale (dya j) v).1 = dya j * rad v.1 := rad_scale (dpos j) v.1
  unfold S at k
  apply ContinuousLinearMap.ext; intro v
  simp only [D, ContinuousLinearMap.comp_apply, h.φ_scale hz, r]
  rw [scale_mul (dya j), k, ← scale_mul, mul_inv_rev, inv_mul_cancel_right₀ (dpos j).ne']

theorem near_φ {gi : Hy Fabric} {zi : Hy Pt} {ti : Hy ℝ} {t : ℝ}
    (hi : Ev (Basic gi)) (ht : TendsCOn 2 uf (@gi) g X)
    (hz : Dom z) (lz : Near (𝓝 z) zi) (lt : Near (𝓝 t) ti) :
    Near (𝓝 (φ g t z)) (φ gi ti zi) := by
  have e := (h.tends_φ hi ht hz t).tendsto_apply (lt.tendsto.prodMk_nhds lz.tendsto)
  exact e

theorem near_D {gi : Hy Fabric} {zi : Hy Pt} {ti : Hy ℝ} {t : ℝ}
    (hi : Ev (Basic gi)) (ht : TendsCOn 2 uf (@gi) g X)
    (hz : Dom z) (lz : Near (𝓝 z) zi) (lt : Near (𝓝 t) ti) :
    Near (𝓝 (D g t z)) (D gi ti zi) := by
  have b := ((h.tends_φ hi ht hz t).fderiv2 (m := 0) (by simp)).tendsto_apply
    (lt.tendsto.prodMk_nhds lz.tendsto)
  have a := (cont_scale.comp continuous_rad).continuousAt.tendsto.comp lz.tendsto.fst_nhds
  have c := cont_scale.continuousAt.tendsto.comp
    ((continuous_rad.continuousAt.tendsto.comp
      (h.near_φ hi ht hz lz lt).tendsto.fst_nhds).inv₀ (h.φ_dom hz t).rx.ne')
  have cont : Continuous (fun p : (Pt →L[ℝ] Pt) × (Pt →L[ℝ] Pt) × (Pt →L[ℝ] Pt) =>
      p.1 ∘L p.2.1 ∘L p.2.2) :=
    continuous_fst.clm_comp (continuous_snd.fst.clm_comp continuous_snd.snd)
  have l := cont.continuousAt.tendsto.comp (c.prodMk_nhds (b.prodMk_nhds a))
  exact l

end Strong

/-! ## Cost -/

def cost (full : Bool) (g : Fabric) (t : ℝ) (z : Pt) :=
  charge full (Δ g t z) ‖D g t z‖ ‖D g (-t) (φ g t z)‖

variable {full : Bool}

namespace Strong

variable (h : Strong g)
include h

theorem cost_scale (hz : Dom z) (j : ℤ) (t : ℝ) :
    cost full g t (scale (dya j) z) = cost full (recenter j g) t z := by
  rw [cost, h.Δ_scale hz, h.D_scale hz, h.φ_scale hz, h.D_scale ((h.shift j).φ_dom hz t)]
  rfl

theorem cost_back (hz : Dom z) (t : ℝ) :
    cost full g (-t) (φ g t z) = cost full g t z := by
  rw [cost, h.Δ_back hz, h.φ_back hz, neg_neg, charge_rev, cost]

theorem cost_add (hz : Dom z) (t s : ℝ) :
    cost full g (t + s) z ≤ cost full g s z + cost full g t (φ g s z) := by
  refine charge_sub (h.Δ_add hz t s) ?_ ?_ (norm_nonneg _) (norm_nonneg _)
  · rw [h.D_add hz]
    exact ContinuousLinearMap.opNorm_comp_le ..
  · have m := h.φ_dom hz (t + s)
    rw [neg_add_rev, h.D_add m, h.φ_add hz t s, h.φ_back (h.φ_dom hz s)]
    exact ContinuousLinearMap.opNorm_comp_le ..

theorem near_cost {gi : Hy Fabric} {zi : Hy Pt} {ti : Hy ℝ} {t : ℝ}
    (hi : Ev (Basic gi)) (ht : TendsCOn 2 uf (@gi) g X)
    (hz : Dom z) (lz : Near (𝓝 z) zi) (lt : Near (𝓝 t) ti) :
    Near (𝓝 (cost full g t z)) (cost full gi ti zi) := by
  have a := (h.tends_Δ hi ht hz t).tendsto_apply (lt.tendsto.prodMk_nhds lz.tendsto)
  have b := h.near_D hi ht hz lz lt
  have c := h.near_D hi ht (h.φ_dom hz t) (h.near_φ hi ht hz lz lt)
    (show Near (𝓝 (-t)) (-ti) from lt.tendsto.neg)
  exact near_charge a (fun _ => b.tendsto.norm) (fun _ => c.tendsto.norm)

end Strong

/-! ## Ray criterion -/

/-- On each negative half-ray it suffices to beat the target rate once. -/
def Test (full : Bool) (ν : ℝ) (g : Fabric) : Prop :=
  ∀ z ∈ shell, ∃ d : ℝ, 1 ≤ d ∧ cost full g (-d) z - ν * d < -1

def Long (full : Bool) (b C : ℝ) (g : Fabric) : Prop :=
  ∀ z ∈ shell, ∀ t, cost full g t z ≤ C + b * |t|

variable {b C : ℝ}

theorem Long.freq (l : Long full b C g) (h : Strong g) (hz : Dom z) (t : ℝ) :
    |Δ g t z| ≤ C + b * |t| := by
  rw [← h.Δ_scaleP hz (inv_pos.mpr hz.rp)]
  exact (charge_le.mp (l _ hz.unitP t)).1

theorem Long.deriv (l : Long true b C g) (hz : z ∈ shell) (t : ℝ) :
    ‖D g t z‖ ≤ exp (C + b * |t|) :=
  ((charge_le.mp (l _ hz t)).2 rfl).1

private def excess (full : Bool) (ν : ℝ) (g : Fabric) (_a : ℝ) (z : Pt) (s t : ℝ) :=
  cost full g (-(t - s)) (φ g t z) - ν * (t - s)

variable {ν : ℝ}

private theorem Strong.subadd (h : Strong g) (hz : Dom z) (a b : ℝ) :
    SubaddFrom a b (excess full ν g a z) := by
  intro t _ s _
  have c := h.cost_add (full := full) (h.φ_dom hz t) (-(s - a)) (-(t - s))
  rw [← h.φ_add hz, show -(t - s) + t = s by ring,
    show -(s - a) + -(t - s) = -(t - a) by ring] at c
  unfold excess
  linarith only [c]

private theorem windows {gi : Hy Fabric}
    (hi : Ev (Strong gi))
    (models : Modeled (fun g => Strong g ∧ Test full ν g) gi)
    (a : Hy ℝ) (zi : Hy Pt) (b : Hy ℝ) (hz : Ev (zi ∈ shell)) :
    Windows a b (excess full ν gi a zi) := by
  intro t _
  obtain ⟨j, y, z, mem, l, e⟩ := center ((hi.and hz).mono fun h => h.1.φ_shell h.2 t)
  obtain ⟨g, ⟨h, test⟩, ht⟩ := models j
  have n (s : Hy ℝ) (d : ℝ) (k : Near (𝓝 d) (t - s)) :
      Near (𝓝 (cost full g (-d) z - ν * d)) (excess full ν gi a zi s t) := by
    have q := h.near_cost (full := full) (hi.mono fun hi => (hi.shift j).toBasic) ht
      (shell_dom mem) l (show Near (𝓝 (-d)) (-(t - s)) from k.tendsto.neg)
    refine (q.tendsto.sub (k.tendsto.const_mul ν)).congr' ?_
    filter_upwards [hi, e] with i hi e
    change _ = cost full gi _ (φ gi t zi) - _
    rw [e.1, hi.cost_scale (shell_dom e.2)]
  constructor
  · intro s _ d k
    exact ⟨_, (n s d k).ev (ge_mem_nhds (lt_add_one _))⟩
  · obtain ⟨d, hd, dip⟩ := test z mem
    intro _ _
    refine ⟨d, hd, (n (t - d) d ?_).ev (ge_mem_nhds dip)⟩
    simp only [sub_sub_cancel]
    exact tendsto_const_nhds

theorem ev_long [TransferAPI] {gi : Hy Fabric} {P : Fabric → Prop}
    (models : Modeled P gi) (base : ∀ g, P g → Base g) (pos : 0 < ν)
    (test : ∀ (j : Hy ℤ) g, Strong g → P g →
      TendsCOn 2 uf (fun _ => recenter j gi) g X → Test full ν g) :
    ∃ b ∈ Ioo 0 ν, ∃ C > 0, Ev (Long full b C gi) := by
  have hi := ev_strong (models.mono base)
  have m : Modeled (fun g => Strong g ∧ Test full ν g) gi := by
    intro j
    obtain ⟨g, hP, ht⟩ := models j
    have h := strong_of_model (models.mono base) j (base g hP) ht
    exact ⟨g, ⟨h, test j g h hP ht⟩, ht⟩
  obtain ⟨δ, d, C, f⟩ := uniform_of_windows (fun _ z _ => z ∈ shell) (excess full ν gi)
    (fun a z b _ hz =>
      ⟨(hi.and hz).mono fun h => h.1.subadd (shell_dom h.2) a b,
        windows hi m a z b hz⟩)
  obtain ⟨b, lo, up⟩ := exists_between (max_lt pos (sub_lt_self ν d))
  obtain ⟨b0, lower⟩ := max_lt_iff.mp lo
  refine ⟨b, ⟨b0, up⟩, max C 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  filter_upwards [hi, f] with i hi f z hz t
  suffices cost full gi t z - ν * |t| + δ * |t| ≤ C by
    linarith only [this, mul_le_mul_of_nonneg_right lower.le (abs_nonneg t), le_max_left C 1]
  have hz' := shell_dom hz
  rcases le_total 0 t with ht | ht
  · simpa only [excess, sub_zero, hi.cost_back hz', abs_of_nonneg ht] using f 0 z t ht hz
  · simpa only [excess, zero_sub, neg_neg, φ_zero _ hz', abs_of_nonpos ht] using f t z 0 ht hz

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Motion
