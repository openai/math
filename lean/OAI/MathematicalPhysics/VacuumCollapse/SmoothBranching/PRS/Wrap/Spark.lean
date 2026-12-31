module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap.Flash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.BlocksStageMove
import Mathlib.Topology.LocallyConstant.Basic

/-!
# From dark probes to paths

Here we finish `Wrap.API`, from the single-mode solver,
steering probes, eye tests and capless retuning theorem.

Consider station seeds y and small probes tp in the root launch slot, in dark regions
(y.2 and p have pointwise product zero). We want also to change y at second order,
realizing exact CSS gas stations and preserving enough control on the second-order
coefficient in the metric slot. Nearby, solutions of the leading-order problem needn't
have been chosen continuously, but we want continuously varying **exact** solutions
nonetheless.

In the first (abstract) part we give the joint-limit expansion and correction
calculation (`Shots.residual`,
`Shots.actual`) and reduce macroscopic paths to this probe problem
(`Kit.Ready.connect`). The correction itself, via local retractions, is provided
separately; we won't need high differentiability of those retractions.

The second part implements this strategy. With `Wrap.Physical` we show that
ready stations are exact and admit steering solutions (`Ready.exact`,
`Ready.steer`). This gives also weighted density at distinguished stations.
Probe paths and eye tests give all requirements of the abstract part
(`run`), so the desired paths follow (`layout`).

Compare PRS I.E.1, particularly "Available corrections" and the last nonlinear correction
(step from tangent to stationary solution). We don't need exact pole data; we do need to allow
response from a quadratically small component of brightness. We use local paths and connectivity
instead of needing a continuous selection along the whole base path.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render Render.Gas
open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache

section Abstract

section
variable {ι : Type} {l : Filter ι}

/-! ## Joint limits -/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Arriving in a gauge (limit also a member). -/
structure Arr (p : Gauge E) (f : ι → E) (l : Filter ι) (x : E) : Prop where
  val : p.Valid
  mem : p.mem x
  lim : p.Tendsto f l x

namespace Arr

variable {p : Gauge E} {q : Gauge F}
  {f g : ι → E} {x y : E}

theorem const (hp : p.Valid) (hx : p.mem x) : Arr p (fun _ => x) l x :=
  ⟨hp, hx, fun _ h => .of_forall fun _ =>
    sub_self x ▸ hp.zero_of_nonneg h.le⟩

theorem zero (hp : p.Valid) : Arr p (fun _ => 0) l 0 :=
  const hp hp.zero_mem

theorem comp {β : Type} {j : β → ι} {m : Filter β}
    (hf : Arr p f l x) (hj : Tendsto j m l) :
    Arr p (fun b => f (j b)) m x :=
  ⟨hf.val, hf.mem, fun _ h => hj.eventually (hf.lim _ h)⟩

theorem congr (hf : Arr p f l x) (he : f =ᶠ[l] g) :
    Arr p g l x :=
  ⟨hf.val, hf.mem, Gauge.tendsto_around_iff.mp (hf.lim.around.congr' he)⟩

theorem eventually (hf : Arr p f l x) : ∀ᶠ i in l, p.mem (f i) :=
  hf.lim.around.eventually (hf.val.around_mem hf.mem)

theorem bound (hf : Arr p f l x) :
    ∃ C, ∀ᶠ i in l, p (f i) C :=
  let ⟨_, h⟩ := hf.mem
  ⟨_, (hf.lim _ one_pos).mono fun i hi => sub_add_cancel (f i) x ▸ hf.val.add hi h⟩

theorem add (hf : Arr p f l x) (hg : Arr p g l y) :
    Arr p (fun i => f i + g i) l (x + y) :=
  ⟨hf.val, hf.val.add_mem hf.mem hg.mem, hf.lim.add hf.val hg.lim⟩

theorem sub (hf : Arr p f l x) (hg : Arr p g l y) :
    Arr p (fun i => f i - g i) l (x - y) :=
  ⟨hf.val, hf.val.sub_mem hf.mem hg.mem, hf.lim.sub hf.val hg.lim⟩

theorem prod {g : ι → F} {y : F} (hf : Arr p f l x) (hg : Arr q g l y) :
    Arr (p.prod q) (fun i => (f i, g i)) l (x, y) :=
  ⟨hf.val.prod hg.val, (mem_prod hf.val hg.val).mpr ⟨hf.mem, hg.mem⟩,
   hf.lim.prodMk hg.lim⟩

theorem drop {p' : Gauge E} (hf : Arr p f l x) (h : Drop p p') :
    Arr p' f l x :=
  ⟨h.tgt, h.mem hf.mem, h.tendsto hf.lim⟩

theorem map {d : ℕ} {P : E → F} (hf : Arr p f l x)
    (h : p.SmoothNear q d P x) (hd : 1 ≤ d) :
    Arr q (fun i => P (f i)) l (P x) :=
  ⟨h.tgt, h.apply_mem, h.tendsto hd hf.lim⟩

theorem ofSpace {hp : p.Valid} {f : ι → hp.Space} {x : hp.Space}
    (hf : Tendsto f l (𝓝 x)) :
    Arr p (fun i => (f i).val) l x.val :=
  ⟨hp, x.mem, hp.tendsto_iff.mp hf⟩

open Classical in
def lift (hp : p.Valid) (x : E) : hp.Space :=
  if h : p.mem x then ⟨x, h⟩ else 0

theorem lift_val (hp : p.Valid) (hx : p.mem x) :
    (lift hp x).val = x := by
  erw [lift, dite_eq_left hx]; rfl

theorem lift_eq (hf : Arr p f l x) :
    ∀ᶠ i in l, (lift hf.val (f i)).val = f i :=
  hf.eventually.mono fun _ => lift_val _

theorem tendsto (hf : Arr p f l x) :
    Tendsto (fun i => lift hf.val (f i)) l (𝓝 ⟨x, hf.mem⟩) :=
  hf.val.tendsto_iff.mpr (hf.congr (hf.lift_eq.mono fun _ => Eq.symm)).lim

theorem smul {t : ι → ℝ} {a : ℝ} (hf : Arr p f l x)
    (ht : Tendsto t l (𝓝 a)) :
    Arr p (fun i => t i • f i) l (a • x) :=
  (ofSpace (ht.smul hf.tendsto)).congr (hf.lift_eq.mono fun _ => congrArg (_ • ·))

/-! We need the secant property: cube smoothness implies strict differentiability (in
the gauge normed spaces); we can identify limits in a weaker topology (`slope`). -/

open Asymptotics in
-- As HasFDerivWithinAt.lim, with both points moving.
theorem chord {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : E → F} {D : E →L[ℝ] F} {x : E} (h : HasStrictFDerivAt P D x)
    {f g : ι → E} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 x))
    {t : ι → ℝ} {v : E} (hv : Tendsto (fun i => t i • (f i - g i)) l (𝓝 v)) :
    Tendsto (fun i => t i • (P (f i) - P (g i))) l (𝓝 (D v)) := by
  have z := (h.isLittleOTVS.comp_tendsto (hf.prodMk_nhds hg)).smul_left t
  have e := isLittleOTVS_one.mp (z.trans_isBigOTVS (hv.isBigOTVS_one ℝ))
  simpa only [Function.comp_apply, zero_add, map_smul, ← smul_add, sub_add_cancel]
    using e.add ((D.continuous.tendsto v).comp hv)

theorem strict {P : E → F} (h : p.SmoothNear q 2 P x)
    (hp : p.Separated) (hq : q.Separated) (hc : q.Complete) (hy : p.mem y) :
    ∃ z, ∀ {ι : Type} {l : Filter ι} {f g : ι → E} {t : ι → ℝ},
      Arr p f l x → Arr p g l x → Arr p (fun i => t i • (f i - g i)) l y →
        Arr q (fun i => t i • (P (f i) - P (g i))) l z := by
  let := h.src.normed hp
  let := h.tgt.normed hq
  let := h.tgt.completeSpace hc
  let X : h.src.Space := ⟨x, h.mem⟩
  let Y : h.src.Space := ⟨y, hy⟩
  let Q (u : h.src.Space) := lift h.tgt (P u.val)
  have eq : ∀ᶠ u in 𝓝 X, (Q u).val = P u.val := by
    have ht := h.src.tendsto_iff.mp (tendsto_id (x := 𝓝 X))
    exact (ht.around.eventually h.eventually).mono fun _ hu =>
      lift_val _ hu.apply_mem
  have hs := (h.src.smoothNear_space_iff h.tgt eq).mp h
  have hd : ContDiffAt ℝ 1 Q X := hs.contDiffAt (k := 1) (by decide)
  refine ⟨(fderiv ℝ Q X Y).val, ?_⟩
  intro ι l f g t hf hg hfg
  have hd' : Tendsto (fun i => t i • (lift h.src (f i) - lift h.src (g i))) l (𝓝 Y) := by
    refine h.src.tendsto_iff.mpr (hfg.congr ?_).lim
    filter_upwards [hf.lift_eq, hg.lift_eq] with i hf' hg'
    simp [hf', hg']
  refine (ofSpace (chord (hd.hasStrictFDerivAt one_ne_zero) hf.tendsto hg.tendsto hd')).congr ?_
  filter_upwards [hf.lift_eq, hg.lift_eq, hf.tendsto.eventually eq, hg.tendsto.eventually eq]
    with i hf' hg' e₁ e₂
  simp [e₁, e₂, hf', hg']

theorem slope [TopologicalSpace F] [T2Space F] [Dilate F]
    {P : E → F} (h : p.SmoothNear q 2 P x) (hp : p.Separated) (hq : Solid q)
    {t : ι → ℝ} (hf : Arr p f l x) (hg : Arr p g l x)
    (hfg : Arr p (fun i => t i • (f i - g i)) l y) {z : F}
    (hz : Tendsto (fun a : ℝ => a⁻¹ • (P (x + a • y) - P x)) (𝓝[≠] 0) (𝓝 z)) :
    Arr q (fun i => t i • (P (f i) - P (g i))) l z := by
  obtain ⟨z', he⟩ := strict h hp hq.separated hq.complete hfg.mem
  suffices z = z' from this.symm ▸ he hf hg hfg
  have hx := const (l := 𝓝[≠] (0 : ℝ)) h.src hf.mem
  have hy := const (l := 𝓝[≠] (0 : ℝ)) h.src hfg.mem
  have ha := hx.add (hy.smul (tendsto_id'.mpr nhdsWithin_le_nhds))
  rw [zero_smul, add_zero] at ha
  refine tendsto_nhds_unique hz (hq.tendsto (he ha hx (hy.congr ?_)).lim)
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [add_sub_cancel_left, id_eq, inv_smul_smul₀ ha]

end Arr
end

abbrev sg := seedC (gasMode 2)
abbrev lg := launchC (gasMode 2)

variable {k n : ℕ} {y h : Seed} {p : Launch}

theorem sv : (sg n).Valid := seedC_solid.valid

theorem Arr.lower {f : ι → Seed} (hf : Arr (sg n) f l y) (hk : k ≤ n) :
    Arr (sg k) f l y :=
  hf.drop (seedC_drop hk)

theorem Arr.metric {f : ι → Seed} (hf : Arr (sg n) f l y) :
    Arr (cdGauge n) (fun i => (f i).1) l y.1 :=
  ⟨cdGauge_valid _, (mem_seedC.mp hf.mem).1, (Gauge.tendsto_prod.mp hf.lim).1⟩

/-! ## Dark probes -/

theorem stressField_linear {g : Tensor} (hg : Sound k g) :
    LinOn (phaseGauge 2 8) (stressField g) := by
  have w := hg.law₂ phaseGauge_valid.zero_mem
  have e (p : Launch) : (dOutput 2 (g, 0) (0, p)).2 = stressField g p :=
    dStress_zero_metric _ _ _
  have m {p : Launch} (hp : (phaseGauge 2 8).mem p) :
      (srcG 2 8).mem (0, p) :=
    srcG_mem.mpr ⟨(cdGauge_valid _).zero_mem, hp⟩
  refine ⟨phaseGauge_valid, ?_, ?_⟩
  · intro p b hp hb
    simpa only [Prod.mk_add_mk, zero_add, Prod.snd_add, e] using
      congrArg Prod.snd (w.add (m hp) (m hb))
  · intro c p hp
    simpa only [Prod.smul_mk, smul_zero, Prod.smul_snd, e] using
      congrArg Prod.snd (w.smul (m hp) c)

theorem square_mem (hp : (lg 8).mem p) : (phaseGauge 2 8).mem (p^2) :=
  sq_mem (mem_launchC.mp hp).2

theorem dark_sq (f p : Launch) (hd : f * p = 0) (t : ℝ) :
    (f + t • p)^2 = f^2 + t^2 • p^2 := by
  rw [add_sq, mul_assoc, mul_smul_comm, hd, smul_zero, mul_zero, add_zero]
  rw [sq (t • p), smul_mul_assoc, mul_smul_comm, smul_smul, sq t, sq p]

theorem dark (hg : Sound k y.1) (hy : (sg 8).mem y)
    (hp : (lg 8).mem p) (hd : y.2 * p = 0) (t : ℝ) :
    stressOp (y + t • (0, p)) = stressOp y - t^2 • stressField y.1 (p^2) := by
  have m := square_mem hp
  have b := stressField_linear hg
  simp only [stressOp, stressSeed, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_zero, add_zero]
  rw [dark_sq _ _ hd, b.add (square_mem (mem_seedC.mp hy).2) (b.src.smul_mem _ m), b.smul _ m,
    sub_add_eq_sub_sub]

theorem slope (hy : Harmony (gasMode 2) y) (hh : (sg 8).mem h) :
    Tendsto (fun a : ℝ => a⁻¹ • (stressOp (y + a • h) - stressOp y)) (𝓝[≠] 0)
      (𝓝 (stressLin y h)) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  have op : HasDerivAt (fun t : ℝ => stressOp (y + t • h) x) (stressLin y h x) 0 := by
    unfold stressOp stressLin
    suffices HasDerivAt (fun t : ℝ => grav (y.1 + t • h.1) x) (gravLin y.1 h.1 x) 0 from
      this.sub ((hy.law rfl).deriv_snd (seedC_srcG.mem hh) x)
    rcases eq_or_ne x 0 with rfl|hx
    · simp only [grav_at_zero, gravLin_at_zero]
      exact hasDerivAt_const _ _
    have e : (2 : WithTop ℕ∞) ≤ (8 : ℕ) := by norm_num
    exact (Sphere.Linear.Vary.varies_grav hx (cd_metric hy.mem e)
      (det_ne_of_good hy.good hx) (cd_metric hh e)).deriv
  simpa only [zero_add, zero_smul, add_zero, Pi.smul_apply, Pi.sub_apply] using
    hasDerivAt_iff_tendsto_slope_zero.mp op

theorem core20 : 20 ≤ coreLevel := by
  rw [coreLevel_eq, baseLevel_eq]
  decide

/-- Station, with CSS and orders for corrections. -/
structure Pad (n : ℕ) (y : Seed) : Prop where
  exact : Cone.GasGood 1 y
  css : IsCSS y
  gentle : Damping.Gentle (gasBudget n) y.1
  mem : (sg n).mem y

namespace Pad

variable (hy : Pad n y)
include hy

theorem lower (hk : k ≤ n) : Pad k y :=
  { hy with
    gentle := hy.gentle.of_le (gasBudget_mono hk)
    mem := (seedC_drop hk).mem hy.mem }

theorem harmony [CoreAPI] : Harmony (gasMode 2) y where
  mem := (seedC_drop (le_trans (by decide) core20)).mem hy.exact.mem
  good := hy.exact.good
  sound _ := by
    have h : 8 ≤ coreLevel := le_trans (by decide) core20
    exact sound_of_echo le_rfl one_pos hy.exact.echo
      (hy.exact.cd.of_le (by exact_mod_cast h))
      (hy.exact.gentle.of_le (h.trans (le_gasBudget _)))

variable [Damping.TransferAPI]

theorem climate : Climate (gasMode 2) n y.1 :=
  Climate.echo
    ((cdGauge_drop (le_trans (by decide) core20)).mem (mem_seedC.mp hy.exact.mem).1)
    one_pos hy.exact.echo hy.exact.base
    (fun _ => hy.gentle.of_le (le_gasBudget _))

variable [SystemAPI]

open Ultra in
theorem smooth (hk : k + 20 ≤ n) {x : Seed} (hx : (sg n).mem x)
    (he : x.1 = y.1) :
    (sg n).SmoothNear (cdGauge k) 2 stressOp x := by
  have h : Climate (gasMode 2) n x.1 := he.symm ▸ hy.climate
  exact ev_const.mp ((SystemAPI.stressOp_couples (x := x) (y := x)
    (by omega) h h).smooth (ev_const.mpr hx))

theorem probe (hk : k + 20 ≤ n)
    {f : ι → Seed} {u : ι → Launch}
    (hf : Arr (sg n) f l y) (hu : Arr (lg n) u l p) :
    Arr (cdGauge k) (fun i => stressField (f i).1 (u i ^ 2)) l (stressField y.1 (p^2)) := by
  have h := hf.metric.prod (Arr.zero (p := lg n) launchC_valid)
  have g := hf.metric.prod hu
  have r := (h.map (hy.smooth hk h.mem rfl) (by decide)).sub
    (g.map (hy.smooth hk g.mem rfl) (by decide))
  simpa only [stressOp_vac, stressOp, stressSeed, sub_sub_cancel] using r

end Pad

def trial (y : Seed) (p : Launch) (h : Seed) (t : ℝ) : Seed :=
  y + t • (0, p) + t^2 • h

theorem trial_zero (y p h) : trial y p h 0 = y := by simp [trial]

theorem trial_metric (y p h t) : (trial y p h t).1 = y.1 + t^2 • h.1 := by simp [trial]

variable {f : ι → Seed} {u : ι → Launch} {v : ι → Seed} {t : ι → ℝ}

theorem trial_css (hy : IsCSS y) (hp : IsCSS p) (hh : IsCSS h) (a : ℝ) :
    IsCSS (trial y p h a) :=
  (hy.add ((IsCSS.zero.prod hp).smul _)).add (hh.smul _)

theorem arrTrial (hf : Arr (sg n) f l y) (hu : Arr (lg n) u l p)
    (hv : Arr (sg n) v l h) {a : ℝ} (ht : Tendsto t l (𝓝 a)) :
    Arr (sg n) (fun i => trial (f i) (u i) (v i) (t i)) l (trial y p h a) :=
  (hf.add (((Arr.zero (cdGauge_valid _)).prod hu).smul ht)).add (hv.smul (ht.pow 2))

/-- The desired coefficient satisfies the second-order equation. -/
def Aim (y : Seed) (p : Launch) (h : Seed) : Prop :=
  stressLin y h = stressField y.1 (p^2)

/-- Joint approach to (base y, probe p, direction h) and parameter t → 0⁺. -/
structure Shots (n : ℕ) (y : Seed) (p : Launch) (h : Seed)
    (f : ι → Seed) (u : ι → Launch) (v : ι → Seed) (t : ι → ℝ)
    (l : Filter ι) : Prop where
  pad : Pad n y
  base : Arr (sg n) f l y
  probe : Arr (lg n) u l p
  dir : Arr (sg n) v l h
  small : Tendsto t l (𝓝 0)
  pos : ∀ᶠ i in l, 0 < t i
  props : ∀ᶠ i in l, Pad n (f i) ∧ (f i).2 * u i = 0 ∧ IsCSS (u i) ∧ IsCSS (v i)

namespace Shots

variable (H : Shots n y p h f u v t l)
include H

theorem arr : Arr (sg n) (fun i => trial (f i) (u i) (v i) (t i)) l y := by
  simpa only [trial_zero] using arrTrial H.base H.probe H.dir H.small

theorem css : ∀ᶠ i in l, IsCSS (trial (f i) (u i) (v i) (t i)) :=
  H.props.mono fun _ hi => trial_css hi.1.css hi.2.2.1 hi.2.2.2 _

variable [CoreAPI] [Damping.TransferAPI] [SystemAPI]

/-- Joint-limit expansion, allowing variation both of the base and of the
perturbation. -/
theorem residual (hk : k + 20 ≤ n) :
    Arr (cdGauge k)
      (fun i => (t i ^ 2)⁻¹ • stressOp (trial (f i) (u i) (v i) (t i))) l
      (stressLin y h - stressField y.1 (p^2)) := by
  let g (i : ι) := f i + t i • (0, u i)
  have hg : Arr (sg n) g l y := by
    simpa only [zero_smul, add_zero] using
      H.base.add (((Arr.zero (cdGauge_valid _)).prod H.probe).smul H.small)
  have hd : Arr (sg n)
      (fun i => (t i ^ 2)⁻¹ • (trial (f i) (u i) (v i) (t i) - g i)) l h := by
    apply H.dir.congr
    filter_upwards [H.pos] with i ht
    rw [trial, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero 2 ht.ne')]
  have hc := Arr.slope (H.pad.smooth hk H.pad.mem rfl)
    seedC_solid.separated cdGauge_solid H.arr hg hd
    (slope H.pad.harmony (H.dir.lower (by omega : 8 ≤ n)).mem)
  refine (hc.sub (H.pad.probe hk H.base H.probe)).congr ?_
  filter_upwards [H.props, H.pos, H.probe.eventually] with i hi ht hu
  have b := hi.1.harmony
  have e := dark (b.sound rfl) b.mem ((launchC_drop (by omega)).mem hu) hi.2.1 (t i)
  unfold g
  rw [e, hi.1.exact.exact, zero_sub, sub_neg_eq_add, smul_add,
    inv_smul_smul₀ (pow_ne_zero 2 ht.ne'), add_sub_cancel_right]

theorem aim [l.NeBot] (hn : 20 ≤ n)
    (he : ∀ᶠ i in l, stressOp (trial (f i) (u i) (v i) (t i)) = 0) :
    Aim y p h := by
  refine sub_eq_zero.mp (tendsto_nhds_unique
    (cdGauge_solid.tendsto (H.residual (k := 0) hn).lim) (tendsto_const_nhds.congr' ?_))
  filter_upwards [he] with i hi
  rw [hi, smul_zero]

end Shots

def blend {E : Type} [Add E] [SMul ℝ E] (x y : E) (a : ℝ) : E :=
  (1 - a) • x + a • y

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]
theorem blend_zero (x y : E) : blend x y 0 = x := by simp [blend]
theorem blend_one (x y : E) : blend x y 1 = y := by simp [blend]
end

theorem map_blend {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    {q : Gauge E} {P : E → F} (h : LinOn q P) {x y : E}
    (hx : q.mem x) (hy : q.mem y) (a : ℝ) :
    P (blend x y a) = blend (P x) (P y) a := by
  rw [blend, h.add (h.src.smul_mem _ hx) (h.src.smul_mem _ hy), h.smul _ hx, h.smul _ hy]
  rfl

theorem aim_blend [CoreAPI] (hy : Pad n y) {p' : Launch} {h' : Seed}
    (hp : (lg 8).mem p) (hp' : (lg 8).mem p') (hh : (sg 8).mem h) (hh' : (sg 8).mem h')
    (he : Aim y p h) (he' : Aim y p' h') {a : ℝ} {b : Launch}
    (hb : b^2 = blend (p^2) (p'^2) a) :
    Aim y b (blend h h' a) := by
  unfold Aim at he he' ⊢
  rw [hb, map_blend hy.harmony.stressLin_linear hh hh', he, he',
    map_blend (stressField_linear (hy.harmony.sound rfl)) (square_mem hp) (square_mem hp')]

/-! ## Local correction -/

def inputOrder (k : ℕ) := k + loss 1 + 20
theorem le_inputOrder (k : ℕ) : k ≤ inputOrder k := by unfold inputOrder; omega

/-- A local gas-station retraction around `y`, targeting order `k`. -/
structure Patch (k : ℕ) (y : Seed) where
  dom : Seed → Prop
  fix : Seed → Seed
  large : ∀ᶠ z in (sg (k + loss 1)).around y, IsCSS z → dom z
  exact : ∀ {z}, dom z → Cone.GasGood 1 (fix z)
  css : ∀ {z}, dom z → IsCSS (fix z)
  smooth : ∀ {z}, dom z → (sg (k + loss 1)).SmoothNear (sg k) 1 fix z
  same : ∀ {z}, dom z → stressOp z = 0 → fix z = z
  bound : ∃ C > (0 : ℝ), ∀ {z}, dom z → ∀ d, cdGauge (k + loss 1 - 2) (stressOp z) d →
    sg k (fix z - z) (C * d)

theorem Pad.patch [Cone.Station.API] (hk : coreLevel ≤ k) (hy : Pad (inputOrder k) y) :
    Nonempty (Patch k y) := by
  have b := hy.lower (Nat.le_add_right (k + loss 1) _)
  obtain ⟨ε, he, C, hc, P, H⟩ := Cone.Station.API.gas (by omega) b.exact b.gentle b.mem
  rw [Nat.add_sub_cancel] at H
  refine ⟨⟨fun z => IsCSS z ∧ sg (k + loss 1) (z - y) ε, P, ?_, ?_, ?_, ?_, ?_, C, hc, ?_⟩⟩
  · exact (sv.around_ball he).mono fun _ hb ha => ⟨ha, hb⟩
  · exact fun hz => (H hz.1 hz.2).1
  · exact fun hz => (H hz.1 hz.2).2.1
  · exact fun hz => (H hz.1 hz.2).2.2.1
  · exact fun hz => (H hz.1 hz.2).2.2.2.1
  · exact fun hz => (H hz.1 hz.2).2.2.2.2

namespace Patch

variable (P : Patch k y)

theorem eventually (hf : Arr (sg (inputOrder k)) f l y)
    (hc : ∀ᶠ i in l, IsCSS (f i)) :
    ∀ᶠ i in l, P.dom (f i) :=
  hc.mp ((hf.lower (Nat.le_add_right ..)).lim.around.eventually P.large)

theorem arr {z : Seed} (hf : Arr (sg (inputOrder k)) f l z) (hz : P.dom z) :
    Arr (sg k) (fun i => P.fix (f i)) l (P.fix z) :=
  (hf.lower (Nat.le_add_right ..)).map (P.smooth hz) le_rfl

/-- Effective coefficient after correction. -/
def actual (z : Seed) (p : Launch) (h : Seed) (a : ℝ) : Seed :=
  h + (a^2)⁻¹ • (P.fix (trial z p h a) - trial z p h a)

theorem trial_actual (z p h) {a : ℝ} (ha : 0 < a) :
    trial z p (P.actual z p h a) a = P.fix (trial z p h a) := by
  unfold actual trial
  rw [smul_add, smul_inv_smul₀ (pow_ne_zero 2 ha.ne'), ← add_assoc, add_sub_cancel]

theorem actual_css {z : Seed} {a : ℝ} (hd : P.dom (trial z p h a))
    (hz : IsCSS z) (hp : IsCSS p) (hh : IsCSS h) :
    IsCSS (P.actual z p h a) :=
  hh.add (((P.css hd).sub (trial_css hz hp hh a)).smul _)

end Patch

namespace Shots

variable (H : Shots (inputOrder k) y p h f u v t l)
include H

theorem dom (P : Patch k y) :
    ∀ᶠ i in l, P.dom (trial (f i) (u i) (v i) (t i)) :=
  P.eventually H.arr H.css

theorem actual_css (P : Patch k y) :
    ∀ᶠ i in l, IsCSS (P.actual (f i) (u i) (v i) (t i)) := by
  filter_upwards [H.dom P, H.props] with i hi hz
  exact P.actual_css hi hz.1.css hz.2.2.1 hz.2.2.2

theorem arrFix (P : Patch k y) :
    Arr (sg k) (fun i => P.fix (trial (f i) (u i) (v i) (t i))) l y := by
  have hy := sv.around_self P.large H.pad.css
  simpa only [P.same hy H.pad.exact.exact] using P.arr H.arr hy

variable [CoreAPI] [Damping.TransferAPI] [SystemAPI]

/-- If the limiting direction solves the limiting problem, correction doesn't
change the limit. Importantly P stays fixed. -/
theorem actual (P : Patch k y) (ha : Aim y p h) :
    Arr (sg k) (fun i => P.actual (f i) (u i) (v i) (t i)) l h := by
  have r := H.residual (k := k + loss 1 - 2) (by unfold inputOrder; omega)
  unfold Aim at ha
  rw [ha, sub_self] at r
  conv_rhs => rw [← add_zero h]
  refine (H.dir.lower (le_inputOrder k)).add ⟨sv, sv.zero_mem, ?_⟩
  obtain ⟨C, hc, hb⟩ := P.bound
  intro ε he
  filter_upwards [H.dom P, H.pos, r.lim _ (div_pos he hc)] with i hd hi hr
  rw [sub_zero] at hr ⊢
  have ht := pow_pos hi 2
  have s := (cdGauge_valid _).smul (t i ^ 2) hr
  rw [smul_inv_smul₀ ht.ne', abs_of_pos ht] at s
  have w := sv.smul (t i ^ 2)⁻¹ (hb hd _ s)
  rw [abs_inv, abs_of_pos ht, mul_left_comm C, mul_div_cancel₀ _ hc.ne',
    inv_mul_cancel_left₀ ht.ne'] at w
  exact w

end Shots

/-! ## One fixed way of taking limits

When connecting two arm tips we won't need ordinary limits as the arm parameter goes to zero.
We'll use the same filter for agreeing on a parameter, and for taking limits by
compactness after giving up two derivatives.
-/

-- Use a filter on ℝ but chosen from the stock hyperextensions.

open Ultra in
theorem exists_tick : ∃ u : UIdx → ℝ, Tendsto u uf (𝓝[>] 0) := by
  obtain ⟨_, hu⟩ := (𝓝[>] (0 : ℝ)).exists_seq_tendsto
  have h : Tendsto @UIdx.index uf atTop := tendsto_atTop.mpr ev_index
  exact ⟨_, hu.comp h⟩

def wick : Filter ℝ := Ultra.uf.map exists_tick.choose

theorem wick_le : wick ≤ 𝓝[>] 0 := exists_tick.choose_spec

theorem limitCSS [l.NeBot] (hf : Tendsto f l (𝓝 y))
    (hc : ∀ᶠ i in l, IsCSS (f i)) : IsCSS y := by
  intro a ha
  exact tendsto_nhds_unique
    (((seedC_solid (k := 0) (c := gasMode 2)).continuous_dilate a).continuousAt.tendsto.comp hf)
    (hf.congr' (hc.mono fun i hi => (hi a ha).symm))

open Ultra in
theorem wick_compact {f : ℝ → Seed} {C : ℝ}
    (hc : ∀ᶠ i in wick, IsCSS (f i)) (hf : ∀ᶠ i in wick, sg (n + 2) (f i) C) :
    ∃ y, IsCSS y ∧ Arr (sg n) f wick y := by
  let x : Hy Seed := fun [i : UIdx] => f (exists_tick.choose i)
  have h : x ≲g[sg (n+2)] 1 := ⟨C, hf, Budget.base.of_bound (.const _)⟩
  obtain ⟨y, hm, ht⟩ := (seedC_localPair (Nat.lt_succ_self _)).extract h
  have hx : Ev (IsCSS x) := hc
  have hy := limitCSS ht.tendsto hx
  exact ⟨y, hy, sv, (seedC_drop (Nat.le_succ _)).mem hm,
    (seedC_localPair (Nat.lt_succ_self _)).tendsto_loops seedC_solid one_pos hm (hy.loops 1)
      ((seedC_drop (Nat.le_succ _)).gbound h) (hx.mono fun hz => hz.loops _) ht⟩

theorem wick_small : Tendsto (fun t => t) wick (𝓝 0) :=
  tendsto_id'.mpr (wick_le.trans nhdsWithin_le_nhds)

theorem wick_pos : ∀ᶠ t in wick, 0 < t :=
  wick_le self_mem_nhdsWithin

end

local instance : wick.NeBot := by unfold wick; infer_instance

variable {k : ℕ}

/-! ## Path problem

Fix a target order `k`. We're given a set of `pads`, stations of sufficiently high order.
Each one admits some probe and some good solution of its second-order equation; no
continuous choices assumed. Probes come with square-interpolation paths. The good condition
(`read`) is open, convex on variations at each pad, and ensures a qualitative predicate
`hot` along small corrected perturbations.

We construct paths through hot stations over paths of pads. Small initial arms to the pads
themselves are retained (requiring a weaker predicate `node`). The endpoints, "sparks", are
not uniquely specified, but at each pad they define a **single hot path component** thanks to
square interpolation. -/

open scoped unitInterval

/-- We patch once to make path arms (`Kit.Ready.chart`); patch a second time to
interpolate between two of them (`Kit.Ready.same`). The 2 is for compactness in
the limit defining a Spark. -/
def peak (k : ℕ) := inputOrder (inputOrder k + 2)

theorem le_peak (k) : inputOrder k + 2 ≤ peak k := le_inputOrder _
theorem input_peak (k) : inputOrder k ≤ peak k := (Nat.le_add_right ..).trans (le_peak k)

structure Kit (k : ℕ) where
  pad : Seed → Prop
  node : Seed → Prop
  hot : Seed → Prop
  probe : Launch → Prop
  read : Seed → Seed → Prop

structure Kit.Ready (L : Kit k) : Prop where
  high : coreLevel ≤ k
  pad {y} : L.pad y → Pad (peak k) y
  cold {y} : L.pad y → L.node y
  warm {y} : L.hot y → L.node y
  exact {y} : L.node y → stressOp y = 0
  dark {p y} : L.probe p → L.pad y → y.2 * p = 0
  css {p} : L.probe p → IsCSS p
  mem {p} : L.probe p → (lg (peak k)).mem p
  splice {p q} : L.probe p → L.probe q →
    ∃ s : I → Launch, s 0 = p ∧ s 1 = q ∧
      ∀ a, L.probe (s a) ∧ s a ^ 2 = blend (p^2) (q^2) a ∧
        (lg (peak k)).Tendsto s (𝓝 a) (s a)
  steer {y} : L.pad y → ∃ p h, L.probe p ∧ (sg (peak k)).mem h ∧
    IsCSS h ∧ Aim y p h ∧ L.read y h
  mix {y h h'} : L.pad y → (sg k).mem h → L.read y h → (sg k).mem h' → L.read y h' →
    ∀ a : I, L.read y (blend h h' a)
  robust {y h} : L.pad y → (sg k).mem h → L.read y h →
    ∃ ε > (0 : ℝ), ∀ y' h', sg k (y' - y) ε → sg k (h' - h) ε → L.read y' h'
  fire {y h} : L.pad y → (sg k).mem h → IsCSS h → L.read y h →
    ∃ ε > (0 : ℝ), ∀ y' h' z : Seed, L.pad y' → sg k (y' - y) ε →
      sg k (h' - h) ε → IsCSS h' → sg k (z - y) ε → IsCSS z → Cone.GasGood 1 z →
      ∀ r : ℝ, 0 < r → r < ε → z.1 = y'.1 + r • h'.1 → L.hot z

namespace Kit

abbrev Connect (L : Kit k) := (sg k).Links L.hot

/-- Typically x is the tip of an arm at y. It suffices to be able to come back along
it: x links through the hot locus to points of the form trial(y, p, v(t), t) for a
filter's worth of t, where v(t) converges to a good reading. -/
structure Spark (L : Kit k) (y x : Seed) : Prop where
  spoke : (sg k).Links L.node y x
  arm : ∃ (p : Launch) (h : Seed) (v : ℝ → Seed),
    L.probe p ∧ IsCSS h ∧ L.read y h ∧ Arr (sg (inputOrder k)) v wick h ∧
      ∀ᶠ t in wick, IsCSS (v t) ∧ L.Connect x (trial y p (v t) t)

variable {n : ℕ} {L : Kit k} {y h x : Seed} {p : Launch}

theorem Spark.hot (s : L.Spark y x) : L.hot x :=
  let ⟨_, _, _, _, _, _, _, hw⟩ := s.arm
  hw.exists.choose_spec.2.left

theorem Spark.mono (s : L.Spark y x) {L' : Kit k}
    (hn : ∀ z, L.node z → L'.node z) (hh : ∀ z, L.hot z → L'.hot z)
    (hp : L.probe = L'.probe) (hr : L.read = L'.read) :
    L'.Spark y x := by
  obtain ⟨p, h, v, hb, hc, hg, hv, hw⟩ := s.arm
  rw [hp] at hb
  rw [hr] at hg
  exact ⟨s.spoke.mono hn, p, h, v, hb, hc, hg, hv,
    hw.mono fun _ hi => ⟨hi.1, hi.2.mono hh⟩⟩

theorem wickTube {P : ℝ → I → Prop}
    (h : ∀ (r : ℝ → I) (a : I), Tendsto r wick (𝓝 a) → ∀ᶠ t in wick, P t (r t)) :
    ∀ᶠ t in wick, ∀ a, P t a := by
  let r (t : ℝ) := Classical.epsilon fun a => ¬ P t a
  let F := (Ultra.ultra.map exists_tick.choose).map r
  filter_upwards [h r F.lim F.le_nhds_lim] with t ht a
  by_contra ha
  exact Classical.epsilon_spec (p := fun a => ¬ P t a) ⟨a, ha⟩ ht

theorem blend_arr {ι : Type} {l : Filter ι} {f g : ι → Seed}
    (hf : Arr (sg k) f l x) (hg : Arr (sg k) g l y)
    {a : I} {r : ι → I} (hr : Tendsto r l (𝓝 a)) :
    Arr (sg k) (fun i => blend (f i) (g i) (r i)) l (blend x y a) :=
  (hf.smul (tendsto_const_nhds.sub (tendsto_subtype_rng.mp hr))).add
    (hg.smul (tendsto_subtype_rng.mp hr))

theorem blend_css (hx : IsCSS x) (hy : IsCSS y) (a : ℝ) :
    IsCSS (blend x y a) :=
  (hx.smul _).add (hy.smul _)

theorem links {P : Seed → Prop} (f : I → Seed) (hf : ∀ i, P (f i))
    (hc : ∀ i, Arr (sg k) f (𝓝 i) (f i)) :
    (sg k).Links P (f 0) (f 1) :=
  ⟨f, rfl, rfl, hf, fun i => (hc i).mem, fun i => (hc i).lim⟩

namespace Ready

variable (H : L.Ready)
include H

theorem memLow (hp : L.probe p) : (lg (inputOrder k)).mem p :=
  (launchC_drop (input_peak k)).mem (H.mem hp)

theorem padLow (hy : L.pad y) : Pad (inputOrder k) y :=
  (H.pad hy).lower (input_peak k)

theorem min_order : 20 ≤ inputOrder k :=
  (core20.trans H.high).trans (le_inputOrder _)

theorem shots (hy : L.pad y)
    {u : ℝ → Launch} (hu : Arr (lg (inputOrder k)) u wick p)
    (hp : ∀ t, L.probe (u t))
    {v : ℝ → Seed} (hv : Arr (sg (inputOrder k)) v wick h)
    (hc : ∀ᶠ t in wick, IsCSS (v t)) :
    Shots (inputOrder k) y p h (fun _ => y) u v (fun t => t) wick :=
  ⟨H.padLow hy, .const sv (H.padLow hy).mem, hu, hv, wick_small, wick_pos,
    hc.mono fun t ht => ⟨H.padLow hy, H.dark (hp t) hy, H.css (hp t), ht⟩⟩

variable [CoreAPI] [Damping.TransferAPI] [SystemAPI]

theorem fires {ι : Type} {l : Filter ι} {f u v t}
    (hn : k ≤ n) (P : Patch n y) (hy : L.pad y)
    (S : Shots (inputOrder n) y p h f u v t l)
    (hf : ∀ᶠ i in l, L.pad (f i))
    (hc : IsCSS h) (hr : L.read y h) (ha : Aim y p h) :
    ∀ᶠ i in l, L.hot (P.fix (trial (f i) (u i) (v i) (t i))) := by
  have hk := hn.trans (le_inputOrder _)
  obtain ⟨ε, he, he'⟩ := H.fire hy (S.dir.lower hk).mem hc hr
  have sq : Tendsto (fun i => t i ^ 2) l (𝓝 0) := by simpa using S.small.pow 2
  filter_upwards [hf, (S.base.lower hk).lim _ he, ((S.actual P ha).lower hn).lim _ he,
      S.actual_css P, ((S.arrFix P).lower hn).lim _ he, S.dom P,
      sq.eventually (gt_mem_nhds he), S.pos] with i hf hi ha hc hz hd hs ht
  refine he' _ _ _ hf hi ha hc hz (P.css hd) (P.exact hd) _ (pow_pos ht _) hs ?_
  rw [← P.trial_actual _ _ _ ht, trial_metric]

/-! ### Joining at one pad: lower-order retraction

Along each arm (in the filter sense), the residual expansion forces its limiting coefficient
to solve for the probe. Therefore if we interpolate two arms, matching up their t and using the
square splice along with affine blending of the second-order data, each limiting blended
coefficient still solves for its probe, with good reading by convexity.

Thus, after correcting back to exact solutions (by the same lower-order patch throughout),
we have only changed that blended coefficient by infinitesimals. So the whole interpolation
is hot. Moreover at the endpoints nothing needed changing, so this links the two arms.
-/

theorem aim (hy : L.pad y) (hp : L.probe p)
    {v : ℝ → Seed} (hv : Arr (sg (inputOrder k)) v wick h)
    (hc : ∀ᶠ t in wick, IsCSS (v t) ∧ L.Connect x (trial y p (v t) t)) :
    Aim y p h :=
  (H.shots hy (.const launchC_valid (H.memLow hp)) (fun _ => hp) hv
    (hc.mono fun _ => And.left)).aim H.min_order
      (hc.mono fun _ ht => H.exact (H.warm ht.2.right))

variable [Cone.Station.API]

theorem same (hy : L.pad y) (s : L.Spark y x) {x' : Seed} (s' : L.Spark y x') :
    L.Connect x x' := by
  obtain ⟨p, h, v, hp, hc, hr, hv, hw⟩ := s.arm
  obtain ⟨q, h', v', hq, hc', hr', hv', hw'⟩ := s'.arm
  obtain ⟨P⟩ := (H.padLow hy).patch H.high
  obtain ⟨u, e₀, e₁, hu⟩ := H.splice hp hq
  have cu (a) : Arr (lg (inputOrder k)) u (𝓝 a) (u a) :=
    ⟨launchC_valid, H.memLow (hu a).1, (launchC_drop (input_peak _)).tendsto (hu a).2.2⟩
  -- Limiting coefficients.
  have aim (a) : Aim y (u a) (blend h h' a) := by
    have hk : 8 ≤ inputOrder k := le_trans (by decide) H.min_order
    exact aim_blend (H.padLow hy)
      ((launchC_drop hk).mem (H.memLow hp)) ((launchC_drop hk).mem (H.memLow hq))
      (hv.lower hk).mem (hv'.lower hk).mem
      (H.aim hy hp hv hw) (H.aim hy hq hv' hw') (hu a).2.1
  -- Along the interpolation.
  let pre (t : ℝ) (a : I) := trial y (u a) (blend (v t) (v' t) a) t
  have tube : ∀ᶠ t in wick, ∀ a, P.dom (pre t a) ∧ L.hot (P.fix (pre t a)) := by
    refine wickTube fun r a ha => ?_
    have S := H.shots hy ((cu a).comp ha) (fun _ => (hu _).1)
      (blend_arr hv hv' ha)
      ((hw.and hw').mono fun _ ht => blend_css ht.1.1 ht.2.1 _)
    exact (S.dom P).and (H.fires le_rfl P hy S (.of_forall fun _ => hy) (blend_css hc hc' _)
      (H.mix hy (hv.lower (le_inputOrder _)).mem hr (hv'.lower (le_inputOrder _)).mem hr' a)
      (aim a))
  -- Pick a common t.
  obtain ⟨t, ht, ⟨_, h₀⟩, ⟨_, h₁⟩, m, m'⟩ :=
    (tube.and (hw.and (hw'.and (hv.eventually.and hv'.eventually)))).exists
  have path := links (fun a => P.fix (pre t a)) (fun a => (ht a).2)
    (fun a => P.arr (arrTrial (.const sv (H.padLow hy).mem) (cu a)
      (blend_arr (.const sv m) (.const sv m') tendsto_id) tendsto_const_nhds) (ht a).1)
  have l : L.Connect x (pre t 0) := by
    simpa only [pre, e₀, Set.Icc.coe_zero, blend_zero] using h₀
  have r : L.Connect x' (pre t 1) := by
    simpa only [pre, e₁, Set.Icc.coe_one, blend_one] using h₁
  rw [P.same (ht 0).1 (H.exact (H.warm l.right)),
    P.same (ht 1).1 (H.exact (H.warm r.right))] at path
  exact (l.trans sv path).trans sv r.symm

end Ready

theorem links_via {α : Type} [TopologicalSpace α] {S : Set α} {P : Seed → Prop}
    (f : α → Seed) (hf : ∀ i ∈ S, P (f i)) (hc : ∀ i ∈ S, Arr (sg k) f (𝓝 i) (f i))
    {i j : α} (hj : JoinedIn S i j) :
    (sg k).Links P (f i) (f j) := by
  obtain ⟨r, hr⟩ := hj
  have a := links (fun z => f (r z)) (fun z => hf _ (hr z))
    (fun z => (hc _ (hr z)).comp (r.continuous.tendsto z))
  rwa [r.source, r.target] at a

/-! ### Local continuation: higher-order retraction

At one pad use its steering solution, correct the trial construction and read *actual*
second order coefficient. Since the input solved successfully, this coefficient is near
the desired one for all small t, with control persisting even as the pad varies a little
and we keep the patch, probe and input coefficient fixed. Thus locally we get hot arms,
with continuous tips.

For a fixed nearby pad, since that coefficient is controlled in high order, we get a
limit along the filter, certifying the arm is a spark.
-/

namespace Ready

variable (H : L.Ready)
include H

-- One spoke. We don't require that the actual coefficient v have an ordinary limit
-- (we only use continuity and a bound for the retraction). Take a
-- compactness limit using spare derivatives and the fixed filter instead.

theorem arm (hy : L.pad y) (hp : L.probe p)
    {ε C : ℝ} (hr : ∀ h', sg k (h' - h) ε → L.read y h')
    (z v : ℝ → Seed) (h₀ : z 0 = y) {b : ℝ} (hb : 0 < b)
    (hc : ∀ t ∈ Icc 0 b, Arr (sg k) z (𝓝 t) (z t))
    (hz : ∀ t ∈ Ioc 0 b, L.hot (z t) ∧ IsCSS (v t) ∧ trial y p (v t) t = z t ∧
      sg (inputOrder k + 2) (v t) C ∧ sg k (v t - h) ε) :
    L.Spark y (z b) := by
  constructor
  · rw [← h₀]
    have ha : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
    refine links_via z ?_ hc
      (((convex_Icc ..).isPathConnected ⟨_, ha⟩).joinedIn _ ha _ ⟨hb.le, le_rfl⟩)
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht'
    · exact h₀.symm ▸ H.cold hy
    · exact H.warm (hz _ ⟨ht', ht.2⟩).1
  have ev : ∀ᶠ t in wick, t ∈ Ioc 0 b := wick_le (Ioc_mem_nhdsGT hb)
  obtain ⟨g, cg, ag⟩ := wick_compact (ev.mono fun _ ht => (hz _ ht).2.1)
    (ev.mono fun _ ht => (hz _ ht).2.2.2.1)
  refine ⟨p, g, v, hp, cg, hr g ?_, ag, ?_⟩
  · refine sv.ball_of_tendsto (f := fun t => v t - h) ?_ (ev.mono fun _ ht => (hz _ ht).2.2.2.2)
    intro δ hd
    simpa only [sub_sub_sub_cancel_right] using (ag.lower (le_inputOrder _)).lim δ hd
  filter_upwards [ev] with t ht
  refine ⟨(hz t ht).2.1, ?_⟩
  rw [(hz t ht).2.2.1]
  exact links_via z (fun s hs => (hz s hs).1) (fun _ hs => hc _ ⟨hs.1.le, hs.2⟩)
    (((convex_Ioc ..).isPathConnected ⟨_, ht⟩).joinedIn _ ⟨hb, le_rfl⟩ _ ht)

variable [CoreAPI] [Damping.TransferAPI] [SystemAPI] [Cone.Station.API]

theorem chart (f : I → Seed) (hf : ∀ i, L.pad (f i))
    (hc : ∀ i, Arr (sg (peak k)) f (𝓝 i) (f i)) (i : I) :
    ∃ z : I → Seed, ∀ᶠ j in 𝓝 i,
      Arr (sg k) z (𝓝 j) (z j) ∧ L.Spark (f j) (z j) := by
  obtain ⟨p, h, hp, hm, hd, ha, hr⟩ := H.steer (hf i)
  have hk : k ≤ inputOrder k + 2 := (le_inputOrder k).trans (Nat.le_add_right ..)
  have hm' := (seedC_drop (le_peak k)).mem hm
  obtain ⟨P⟩ := (H.pad (hf i)).patch (H.high.trans hk)
  obtain ⟨ε, he, robust⟩ := H.robust (hf i) ((seedC_drop hk).mem hm') hr
  let l := 𝓝 i ×ˢ 𝓝[>] (0 : ℝ)
  let pre j := trial (f j) p h
  let v j := P.actual (f j) p h
  let z j t := P.fix (pre j t)
  have S : Shots (peak k) (f i) p h (fun a => f a.1) (fun _ => p) (fun _ => h) Prod.snd l :=
    ⟨H.pad (hf i), (hc i).comp tendsto_fst, .const launchC_valid (H.mem hp), .const sv hm,
      tendsto_snd.mono_right nhdsWithin_le_nhds, tendsto_snd.eventually self_mem_nhdsWithin,
      .of_forall fun a => ⟨H.pad (hf _), H.dark hp (hf _), H.css hp, hd⟩⟩
  have hv := S.actual P ha
  obtain ⟨C, hC⟩ := hv.bound
  -- All conclusions are joint around (center, 0⁺).
  have all : ∀ᶠ a in l, P.dom (pre a.1 a.2) ∧ L.hot (z a.1 a.2) ∧ IsCSS (v a.1 a.2) ∧
      trial (f a.1) p (v a.1 a.2) a.2 = z a.1 a.2 ∧
      sg (inputOrder k + 2) (v a.1 a.2) C ∧ sg k (v a.1 a.2 - h) ε := by
    filter_upwards [S.dom P, H.fires hk P (hf i) S (.of_forall fun _ => hf _) hd hr ha,
      S.actual_css P, S.pos, hC, (hv.lower hk).lim _ he] with a h₁ h₂ h₃ ht h₄ h₅
    exact ⟨h₁, h₂, h₃, P.trial_actual _ _ _ ht, h₄, h₅⟩
  -- Get a common arm length b near i, and return the tips.
  obtain ⟨t, ht, tube⟩ := mem_prod_iff_right.mp all
  obtain ⟨b, hb, ht'⟩ := (nhdsGT_basis_Ioc _).mem_iff.mp ht
  refine ⟨fun j => z j b, ?_⟩
  filter_upwards [P.eventually (hc i) (.of_forall fun _ => (H.pad (hf _)).css), tube,
    ((hc i).lower (hk.trans (le_peak _))).lim _ he] with j hj hz he'
  have dom (a) (ha' : a ∈ Icc (0 : ℝ) b) : P.dom (pre j a) := by
    rcases ha'.1.eq_or_lt with rfl | hpos
    · rwa [show pre j 0 = f j from trial_zero ..]
    · exact (hz a (ht' ⟨hpos, ha'.2⟩)).1
  constructor
  · exact (P.arr (arrTrial (hc j) (.const launchC_valid (H.mem hp)) (.const sv hm)
      tendsto_const_nhds) (dom b ⟨hb.le, le_rfl⟩)).lower hk
  refine H.arm (C := C) (hf j) hp (fun _ => robust (f j) _ he') (z j) (v j) ?_ hb ?_ ?_
  · simpa only [z, pre, trial_zero] using P.same hj (H.pad (hf j)).exact.exact
  · exact fun a ha' => (P.arr (arrTrial (.const sv (hc j).mem)
      (.const launchC_valid (H.mem hp)) (.const sv hm) tendsto_id) (dom a ha')).lower hk
  · exact fun a ha' => (hz a (ht' ha')).2

theorem exists_spark (hy : L.pad y) : ∃ x, L.Spark y x := by
  obtain ⟨_, hz⟩ := H.chart (fun _ => y) (fun _ => hy) (fun _ => .const sv (H.pad hy).mem) 0
  exact ⟨_, hz.self_of_nhds.2⟩

theorem connect {f : I → Seed} (hf : ∀ i, L.pad (f i))
    (hc : ∀ i, Arr (sg (peak k)) f (𝓝 i) (f i))
    (hx : L.Spark (f 0) x) (hy : L.Spark (f 1) y) :
    L.Connect x y := by
  choose r hr using fun i => H.exists_spark (hf i)
  have : LocallyPathConnectedSpace I :=
    Convex.locallyPathConnectedSpace _ (convex_Icc _ _)
  have step (i) : ∀ᶠ j in 𝓝 i, L.Connect (r i) (r j) := by
    obtain ⟨z, hz⟩ := H.chart f hf hc i
    filter_upwards [hz, pathComponentIn_mem_nhds hz] with j hj hj'
    have w := links_via z (P := L.hot) (k := k)
      (fun _ h => h.2.hot) (fun _ h => h.1) hj'
    exact ((H.same (hf i) (hr i) hz.self_of_nhds.2).trans sv w).trans sv
      (H.same (hf j) hj.2 (hr j))
  have hl : IsLocallyConstant (fun i => L.Connect x (r i)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun i =>
      (step i).mono fun _ h => propext ⟨fun w => w.trans sv h.symm, fun w => w.trans sv h⟩
  exact ((hl.apply_eq_of_preconnectedSpace 0 1).mp (H.same (hf _) hx (hr 0))).trans sv
    (H.same (hf _) (hr 1) hy)

end Ready
end Kit

end Abstract

open Sphere.Linear PRS.Cone Cone.Carve
open scoped unitInterval

variable {N n m l k : ℕ} {test : Pair.Test} {S : Box}

/-! ## Application to the ready stations

We need first to see these are stations in the sense of the
renderer. Damping geometry gives a `Haven`, hence light uniqueness.
The raw root realizes the brightness; `Wrap.Physical` gives
compatibility.
-/

lemma high_cd (h : S.High N) : IsCd N S.g := ⟨h.g_zero, fun hx => h.g_cd hx⟩

lemma high_plate [Damping.TransferAPI] [RawAPI] [GasTheory]
    (h : S.High 20) (hg : Damping.Gentle 20 S.g) : Plate S.seed S.root := by
  have a : Haven 20 20 S.seed S.seed :=
    .of_anchor le_rfl le_rfl
      ⟨⟨1, one_pos, (h.css_seed.loops 1).fst.echo⟩, hg⟩ (seedC_srcG.mem h.mem)
  have hl := h.of_le h.order le_rfl
  exact makePlate (GasTheory.law a) hg.base.good
    ((high_cd h).of_le (by decide))
    (hl.root_mem.imp fun _ hr => PhaseBall.of_le hr (by decide)) rfl
    (fun x p hx => hl.liouville (hl.reg hx))
    (fun x hx => hl.ricci (hl.reg hx))

namespace Ready

lemma rate {p : Pair} {i} (h : p.Valid) (hs : p.Small i m) :
    p.κ i < 1 / ((m : ℝ) + 5) := by
  have hb : (m : ℝ) + 5 < p.b i :=
    lt_trans (by linarith only [Nat.cast_nonneg (α := ℝ) m]) hs
  rwa [lt_div_iff₀ (by positivity), mul_comm, ← lt_div_iff₀ (h.κ_pos i), one_div]

variable (h : Ready test N n S)
include h

lemma cd : IsCd N S.g := high_cd h.high

section
variable (hk : 20 ≤ N)
include hk

lemma twenty : S.High 20 := h.high.of_le hk (by decide)

lemma gentle [Eye.API] : Damping.Gentle N S.g :=
  Eye.API.gentle (h.twenty hk) (fun i => rate h.high.pair (h.high.small i))

variable [Damping.TransferAPI] [Eye.API]

lemma plate [RawAPI] [GasTheory] : Plate S.seed S.root :=
  high_plate (h.twenty hk) ((h.gentle hk).of_le hk)

end

/-! ## Density at those stations

Both cores are simple enough for `Wrap.Physical`; off the
cores we use the paired linear solver, available because for each
required frequency at least one side passes (we only ask for weights
of positive exponent at distinguished stations).
-/

open Sphere.Linear.Density.Retarded

def speed (i : Bool) : RaySpeed :=
  ⟨Box.speed, Box.speed_pos, Box.sign i, by cases i <;> simp [Box.sign]⟩

omit h in
lemma widen {c : RaySpeed} {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    cone c r ⊆ cone c s := by
  intro x hx
  have hp : 0 < c.axial x := cone_past hr hx
  exact lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hs (mul_pos c.pos hp).le)

lemma core_eq (i) {y : ℝ} (hy : y ≤ -3.7) :
    S.Core i y = cone (speed i) (-1-y)⁻¹ := by
  ext x
  rw [h.high.core_iff _ hy, div_eq_inv_mul, mul_assoc]
  rfl

lemma minkowski (i) {x : V 4} (hx : x ∈ S.Core i (-3.7)) :
    S.g x = Density.mink (S.C i) Box.speed := by
  apply EAlg.mat_injective
  rw [Density.mat_mink, ← met, h.high.met_core i hx, S.D_pull]
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [Matrix.diagonal_apply, Sphere.spaceBlock, Matrix.one_apply, div_eq_mul_inv,
      Ne.symm (Fin.succ_ne_zero _), mul_ite]

section

variable [Spec.FluxAPI] [Eye.API] [Damping.TransferAPI] [RawAPI] [GasTheory]
  (hs : Spec.Sound test)
include hs

lemma arena {u : ℝ} (hu : 0 ≤ u) (hd : u = 0 ∨ S.p.Distinguished test)
    (hk : 100 ≤ k) (hN : 1002 + k ≤ N) :
    ∃ C, Arena k S.seed S.root speed u (Weight.ofPerm u) C := by
  have hp := h.plate (by omega)
  have hf := Weight.proper_ofPerm hu
  obtain ⟨C, hC⟩ := hf.outward k
  refine ⟨C, {
    plate := hp
    round := {
      cd := fun hx => (hp.cd.of_le (by decide)).contDiffAt hx
      det := fun hx => (hp.good _ hx).det_ne
      css := h.high.css_seed.fst
      rot := fun R _ _ => h.high.spin R _
    }
    many := by omega
    cd := h.cd.of_le (Nat.cast_le.mpr hN)
    nonneg := hu
    out := hC
    reg := fun _ => hf.smooth_val
    scale := fun t x hx => by rw [Weight.val_ofPerm_smul _ (Real.exp_pos _) hx, Real.log_exp]
    rotate := fun R x => by rw [Weight.val_ofPerm, Weight.val_ofPerm, R.rad_spin]
    opposite := by simp [speed, Box.sign]
    minkowski := fun i => ⟨_, (h.high.C_pos i).ne', fun x hx => h.minkowski i (by
      rw [h.core_eq _ le_rfl]; exact widen (by norm_num) (by norm_num) hx)⟩
    dark := fun i x hx => h.high.root_core i (by
      rw [h.core_eq _ le_rfl]; exact widen (by norm_num) (by norm_num) hx)
    solve := ?_
  }⟩
  intro w m T hT hc
  have hr : (freq u w).re = u := by simp [freq]
  have hi : ∃ i, test (S.p.half i) m (freq u w) := by
    rcases hd with he | hd
    · obtain ⟨i, hi, _⟩ := h.late
      exact ⟨i, hi _ _ (hr.trans he)⟩
    · obtain ⟨i, hi⟩ := hd.right _ (hu.trans_eq hr.symm)
      exact ⟨i, hi _⟩
  refine Spec.FluxAPI.solve hs (h.high.of_le (by omega) (by omega)) (hu.trans_eq hr.symm)
    hi (hT.of_le (by omega)) (fun i x hx j => hc j i x ?_)
  rw [h.core_eq i (by norm_num)] at hx
  exact widen (by norm_num) (by norm_num) hx

variable [EAlg.GeometryAPI] (hN : 1002 + (900+baseLevel) ≤ N)
include hN

lemma weighted (hd : S.p.Distinguished test) (u : ℝ) (hu : 0 ≤ u) :
    Center.WeightedDense u S.seed := by
  obtain ⟨_, ha⟩ := h.arena hs hu (Or.inr hd) (by omega) hN
  unfold Center.WeightedDense Center.dressedLin
  exact ha.approx

lemma exact [Station.API] (hc : gasBudget coreLevel ≤ N) : GasGood 1 S.seed := by
  obtain ⟨_, ha⟩ := h.arena hs (le_refl 0) (Or.inl rfl) (by omega) hN
  rw [Weight.val_ofPerm_zero] at ha
  exact Station.API.physical one_pos (h.high.css_seed.loops 1)
    (by rw [stressOp, ha.plate.exact_eq, sub_self]) ((h.gentle (by omega)).of_le hc)
    ((seedC_drop ((le_gasBudget _).trans hc)).mem h.high.mem) ha.physical

end
end Ready

/-! ## Probes

Steering gives a solution with a probe brightness at launch, of the
form `pedestal^2 * b`, which we need to realize as the square of a
regular probe launch `flash b`. These probes admit square-splicing paths:
interpolate linearly in `b` and then take the flash. Since the input of
the square root stays strictly positive this gives regular paths.
-/

open Steer (Stencil pedestal)

def Probe (p : Launch) : Prop := ∃ b, Bright b ∧ flash b = p

section

variable {b c p q : Launch}

lemma stencil_blend (hb : Stencil b) (hc : Stencil c) (a : ℝ) : Stencil (blend b c a) :=
  (hb.smul _).add (hc.smul _)

lemma bright_blend (hb : Bright b) (hc : Bright c) (a : I) : Bright (blend b c a) :=
  ⟨stencil_blend hb.stencil hc.stencil a, fun x p =>
    convex_Ioi (0 : ℝ) (hb.pos x p) (hc.pos x p) (sub_nonneg.mpr a.2.2) a.2.1
      (sub_add_cancel 1 (a : ℝ))⟩

lemma path_flash (hb : Bright b) (hc : Bright c) (a : I) :
    Sphere.PhaseAt 1 k (fun r => flash (blend b c r)) (a : ℝ) := by
  refine phase_flash (.of_forall fun _ => stencil_blend hb.stencil hc.stencil _)
    (fun x p hx => ?_) (bright_blend hb hc a).pos
  have h : ContDiffAt ℝ ∞ (fun z => blend b c z.1 z.2.1 z.2.2) (a.val, x, p) :=
    ((contDiffAt_const.sub contDiffAt_fst).mul
      (Sphere.cdComp contDiffAt_snd (hb.stencil.cd hx))).add
      (contDiffAt_fst.mul (Sphere.cdComp contDiffAt_snd (hc.stencil.cd hx)))
  exact h.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))

lemma Probe.mem (hp : Probe p) : (lg k).mem p := by
  obtain ⟨b, hb, rfl⟩ := hp
  apply mem_launchC.mpr
  refine ⟨(fun h => by cases h), ?_⟩
  simpa [blend_zero] using (path_flash (k := k) hb hb 0).mem one_ne_zero

lemma Probe.dark [Steer.API] (hp : Probe p) (h : S.High 100) :
    S.launch * p = 0 := by
  obtain ⟨b, _, rfl⟩ := hp
  rw [flash, ← mul_assoc, mul_comm S.launch, Steer.API.dark S h, zero_mul]

lemma Probe.splice (hp : Probe p) (hq : Probe q) :
    ∃ s : I → Launch, s 0 = p ∧ s 1 = q ∧
      ∀ a, Probe (s a) ∧ s a ^ 2 = blend (p^2) (q^2) a ∧ (lg k).Tendsto s (𝓝 a) (s a) := by
  obtain ⟨b, hb, rfl⟩ := hp
  obtain ⟨c, hc, rfl⟩ := hq
  refine ⟨fun a => flash (blend b c a), by simp [blend_zero], by simp [blend_one],
    fun a => ⟨⟨_, bright_blend hb hc a, rfl⟩, ?_, ?_⟩⟩
  · rw [flash_sq hb, flash_sq hc, flash_sq (bright_blend hb hc a), blend, blend, mul_add,
      mul_smul_comm, mul_smul_comm]
  · intro ε he
    filter_upwards [(continuous_subtype_val.tendsto a).eventually
      ((path_flash (k := k) hb hc a).tendsto one_ne_zero _ he)] with i hi
    exact launchC_ball.mpr ⟨(fun h => by cases h), hi⟩

end

lemma metric_cd {m : ℕ} {x : Seed} (hx : (sg k).mem x) (hle : m ≤ k) :
    IsCd m x.1 :=
  (CdBall.lower hx.choose_spec.1 hle).isCd

public theorem flashAPI [Damping.TransferAPI] [RawAPI] [GasTheory]
    [EAlg.GeometryAPI] [CoreAPI] : FlashAPI where
  probe {k S b _ _} hk hs hg hb ht hm := by
    have hf : Sphere.PhaseAt 2 1 (fun _ => pedestal ^ 2 * b) (0 : ℝ) :=
      .const (hb.phase_pedestal_sq_mul.of_le (by simp)) hb.css_pedestal_sq_mul
    have sound := sound_of_echo (by decide) Nat.one_pos
      (hs.css_seed.loops 1).fst.echo ((high_cd hs).of_le (by decide)) hg
    exact (high_plate hs hg).probe hk (sound.sol (hf.mem (by decide))).phase.profile
      (fun x _ => by rw [ht]; rfl) hm

/-- Obtain the second-order datum from steering via `Wrap.Physical`. -/
lemma Ready.steer [Damping.TransferAPI] [Eye.API] [RawAPI] [GasTheory]
    [EAlg.GeometryAPI] [Steer.API] [CoreAPI]
    (h : Ready test N n S) (hs : Spec.Sound test)
    (hk : 100 ≤ k) (hN : k + 200 ≤ N) :
    ∃ p e, Probe p ∧ (sg k).mem e ∧ IsCSS e ∧ Aim S.seed p e ∧ Eye.GoodRead S.g e.1 := by
  have hw : 20 ≤ N := by omega
  obtain ⟨b, T, M, hb, hpos, ht, hM, hr⟩ :=
    Steer.API.steer hk hs (h.high.of_le hN (by omega)) ((h.gentle hw).of_le (by omega))
      h.spread h.late
  have hb' : Bright b := ⟨hb, fun x p => lt_of_lt_of_le one_pos (hpos x p)⟩
  have hp : Probe (flash b) := ⟨_, hb', rfl⟩
  obtain ⟨e, he, hc, ha, hg⟩ :=
    flashAPI.probe (by omega) (h.twenty hw) ((h.gentle hw).of_le hw) hb ht hM
  rw [← flash_sq hb'] at ha
  exact ⟨_, e, hp, he, hc, ha,
    hr _ (fun x hx => (metric_cd he (m := 3) (by omega)).contDiffAt hx) hg⟩

/-! ## Stability -/

open Damping.TransferAPI in
lemma gentle_persists [Damping.TransferAPI] {g : Tensor}
    (hg : Damping.Gentle n g) (he : Echo 1 g) (hc : IsCd 2 g) :
    ∀ᶠ g' in (cdGauge 2).around g, Damping.Gentle n g' :=
  (cdGauge_valid _).around_uf_iff.mpr fun _ ht => ev_gentle
    (of_cdGauge stableGentle hg one_pos he hc ((cdGauge_valid _).evValid.little_one.mp ht))

lemma Node.stable [Damping.TransferAPI] [Vacuum.LitAPI]
    {y : Seed} (hy : Node l n y) (hl : l ≤ k) (hk : 2 ≤ k) :
    ∃ ε > (0 : ℝ), ∀ z : Seed, sg k (z - y) ε → IsCSS z → GasGood 1 z →
      Course n 1 z.1 → Stirred l n z := by
  have he := hy.gas.reg.echo
  have hc : IsCd 2 y.1 := hy.bare.cd.of_le (by decide)
  have hp := gentle_persists hy.gentle he hc
  have hq := gentle_persists hy.gas.gentle he hc
  have ht := (cdGauge_valid _).around_iff.mpr
    (Vacuum.LitAPI.stable hy.gas.reg.good he hc hy.lit)
  obtain ⟨ε, hε, h⟩ := (cdGauge_valid _).around_iff.mp (hp.and (hq.and ht))
  refine ⟨ε, hε, fun z hz hcss he hc => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h z.1 (CdBall.lower hz.1 hk)
  refine ⟨⟨⟨he, hcss, h₂, ?_⟩, h₃, h₁, hc.toBare⟩, hc⟩
  simpa using sv.add_mem ((seedC_drop hl).mem ⟨_, hz⟩) hy.gas.mem

lemma bare_mono {g : Tensor} (h : Course.Bare n 1 g) (le : m ≤ n) :
    Course.Bare m 1 g := by
  have hcap : Flight.cap n ≤ Flight.cap m :=
    one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr le) _)
  exact { h with arena := fun b =>
    (h.arena b).imp fun _ h' => ⟨h'.1.trans_le hcap, h'.2⟩ }

lemma Node.weaken {y : Seed} (h : Node l n y) (le : m ≤ n) :
    Node l m y :=
  { h with bare := bare_mono h.bare le, gentle := h.gentle.of_le le }

lemma Stirred.weaken {y : Seed} (h : Stirred l n y) (le : m ≤ n) :
    Stirred l m y :=
  ⟨h.toNode.weaken le, ⟨bare_mono h.course.toBare le, h.course.poles⟩⟩

/-! ## Regularity schedule -/

/-- Run the abstract construction (`Spark`) at order k; conclusions at order l.
Peak order for corrections and probes around a raw station: `peak k`.
We need also geometry budgets at that order. All this is fixed before
the test order n (which doesn't require extra differentiability). -/
structure Budget (l k N : ℕ) : Prop where
  want : l ≤ k
  core : coreLevel ≤ k
  high : 100 ≤ k
  peak_high : peak k + 200 ≤ N
  gas_peak : gasBudget (peak k) ≤ N
  gas_core : gasBudget coreLevel ≤ N
  density : 1002 + (900 + baseLevel) ≤ N

lemma budget (l) : ∃ k, ∀ᶠ N in atTop, Budget l k N := by
  let k := max l (max coreLevel 100)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop (peak k + 200), eventually_ge_atTop (gasBudget (peak k)),
    eventually_ge_atTop (gasBudget coreLevel), eventually_ge_atTop (1002 + (900 + baseLevel))]
    with N h₁ h₂ h₃ h₄
  exact ⟨by omega, by omega, by omega, h₁, h₂, h₃, h₄⟩

lemma below (k) : k ≤ peak k := (le_inputOrder _).trans (input_peak _)

lemma Budget.top (d : Budget l k N) : peak k ≤ N :=
  (Nat.le_add_right ..).trans d.peak_high

lemma Budget.large (d : Budget l k N) : 20 ≤ N :=
  ((show 20 ≤ 100 by decide).trans d.high).trans ((below k).trans d.top)

lemma Ready.rates (h : Ready test N n S) (i) :
    S.p.κ i < 1 / ((n : ℝ) + 5) :=
  Ready.rate h.high.pair (h.extra i)

/-! ## The stirred paths -/

def kit (test : Pair.Test) (l k N n : ℕ) : Kit k where
  pad y := ∃ S, Ready test N n S ∧ y = S.seed
  node := Node l n
  hot := Stirred l n
  probe := Probe
  read y h := Eye.GoodRead y.1 h.1

lemma lower_join (le : l ≤ k) {P : Seed → Prop} {x y}
    (h : Join k P x y) : Join l P x y :=
  let ⟨f, h₀, h₁, hp, hm, hc⟩ := h
  ⟨f, h₀, h₁, hp, fun i => (seedC_drop le).mem (hm i), fun i => (seedC_drop le).tendsto (hc i)⟩

variable [Spec.FluxAPI] [Eye.API] [Damping.TransferAPI] [RawAPI] [GasTheory]
  [EAlg.GeometryAPI] [Station.API]

lemma cold (d : Budget l k N) (hs : Spec.Sound test)
    (h : Ready test N n S) : Pad (peak k) S.seed ∧ Node l n S.seed := by
  have he := h.exact hs d.density d.gas_core
  have hc := h.high.css_seed
  have hg := h.gentle d.large
  have hm := h.high.mem
  have hl := d.want.trans ((below k).trans d.top)
  exact ⟨⟨he, hc, hg.of_le d.gas_peak, (seedC_drop d.top).mem hm⟩,
    ⟨he, hc, hg.of_le hl, (seedC_drop hl).mem hm⟩,
    h.high.lit h.live,
    Eye.API.gentle (h.twenty d.large) h.rates,
    Eye.API.bare (h.twenty d.large) h.rates h.long⟩

variable [Steer.API] [Vacuum.LitAPI]

lemma run [CoreAPI] (d : Budget l k N) (hs : Spec.Sound test) (n : ℕ) :
    (kit test l k N n).Ready := by
  have high := d.high
  have lk : 20 ≤ k := by omega
  have lk' : 3 ≤ k := by omega
  refine {
    high := d.core
    pad := by rintro _ ⟨_, h, rfl⟩; exact (cold d hs h).1
    cold := by rintro _ ⟨_, h, rfl⟩; exact (cold d hs h).2
    warm := fun u => Stirred.toNode u
    exact := fun u => (Node.gas u).reg.exact
    dark := by
      rintro _ _ hp ⟨_, h, rfl⟩
      exact Probe.dark hp (h.high.of_le (high.trans ((below k).trans d.top)) (by decide))
    css := by rintro _ ⟨_, hb, rfl⟩; exact flash_css hb.stencil
    mem := fun hp => Probe.mem hp
    splice := fun hp hq => Probe.splice hp hq
    steer := by
      rintro _ ⟨_, h, rfl⟩
      exact h.steer hs (high.trans (below k)) d.peak_high
    mix := by
      rintro _ _ _ ⟨_, h, rfl⟩ hu ru hv rv a
      exact Eye.API.mix (h.twenty d.large) (metric_cd hu lk') (metric_cd hv lk') ru rv
        (sub_nonneg.mpr a.2.2) a.2.1 (sub_add_cancel _ _)
    robust := by
      rintro _ _ ⟨_, h, rfl⟩ hu ru
      obtain ⟨ε, hε, hr⟩ := Eye.API.neighborhood (h.twenty d.large) (metric_cd hu lk') ru
      exact ⟨ε, hε, fun y v hy hv => hr _ _ (CdBall.lower hy.1 lk') (CdBall.lower hv.1 lk')⟩
    fire := ?_
  }
  rintro _ u ⟨S, h, rfl⟩ hu cu ru
  obtain ⟨ε, hε, he⟩ := (cold d hs h).2.stable d.want (by omega)
  obtain ⟨δ, hδ, hr⟩ := Eye.API.stir (h.twenty d.large) h.rates h.long
    (metric_cd hu lk) (fun _ ha => congrFun (cu.fst _ ha)) ru
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  rintro _ v z ⟨S', h', rfl⟩ hy hv cv hz cz ez r h₁ h₂ eq
  refine he z (sv.mono hz (min_le_left ..)) cz ez ?_
  rw [eq]
  exact hr S' (h'.twenty d.large)
    (CdBall.lower (sv.mono hy (min_le_right ..)).1 lk)
    _ (fun _ ha => congrFun (cv.fst _ ha))
    (CdBall.lower (sv.mono hv (min_le_right ..)).1 lk)
    r h₁ (lt_of_lt_of_le h₂ (min_le_right ..))

variable [CoreAPI] [SystemAPI]

lemma layout (d : Budget l k N) (hs : Spec.Sound test) :
    Play test l N (fun n B => (kit test l k N n).Spark B.seed) where
  station _ _ h := ⟨(cold d hs h).2, (h.plate d.large).light_eq, h.weighted hs d.density⟩
  exists_head n S h := (run d hs n).exists_spark ⟨S, h, rfl⟩
  spoke _ _ _ h := ⟨h.hot, lower_join d.want h.spoke.symm⟩
  mono _ _ _ _ le h := h.mono (fun _ a => Node.weaken a le) (fun _ a => Stirred.weaken a le) rfl rfl
  path n F h hc _ _ hx hy := lower_join d.want <|
    (run d hs n).connect (f := fun i => (F i).seed)
      (fun i => ⟨_, h i, rfl⟩)
      (fun i => ⟨sv, (cold d hs (h i)).1.mem, (seedC_drop d.top).tendsto (hc i)⟩)
      hx hy

public theorem makeAPI : API where
  play l := by
    obtain ⟨_, h⟩ := budget l
    exact h.mono (fun _ d _ hs => ⟨_, layout d hs⟩)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Wrap.makeAPI SmoothBranching.PRS.Wrap.flashAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap
