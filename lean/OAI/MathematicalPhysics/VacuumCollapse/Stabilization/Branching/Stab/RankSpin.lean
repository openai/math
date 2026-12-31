module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskDraft
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiEntry
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBComb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.TransitionAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Stitch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# From physical tangent rank to chamber ranks

Spin up the periodic rank complement.

* On the physical side we have joint control of marks including
  the rate controls needed to set up analytic playback.
* Gauge the vacuum variations through both chambers;
  allocation output zero.
* Check the readouts after gauging, stitching auxiliary variations
  for both chambers along disjoint keys.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open SmoothBranching SmoothBranching.Stab

open Cal Branching.Cyl SmoothBranching.Cyl Stabilization Stabilization.Branching.EAlg SmoothBranching.EAlg Stabilization.Branching.Ha SmoothBranching.Ha Filter Set
open scoped Topology SmoothBranching.FastInstances Matrix

@[expose] public section

/-- Periodic rank complement on the seed outline. -/
def Run.Spun {θ : Turf} (s : Run θ) (c : Cmd) : Prop :=
  ∀ (a : c.job.c.nodes → ℝ) (b : Meter → ℝ) (r : Frame.Rates),
    ∃ du dv dξ dk,
      Weave s.setup s.east s.xi s.cap s.u s.v s.P (θ.S * 76 / 100) du dv dξ 0 ∧
      (∀ k, k ∉ c.adjust → dk k = 0) ∧
      s.signal du = r ∧ s.dtune c.rack du = a ∧
      (∀ i ∈ c.device.rows, s.doutputs c du dv dξ dk (.pin i) = b (.pin i)) ∧
      ∀ j ∈ c.job.rows, s.doutputs c du dv dξ dk (.row j) = b (.row j)

class SpinAPI [SiteCore] [SiteData] [Cusp.Engine] : Prop where
  spin {e : Env} {t : Show e.θ}
    (ho : Outline e false t)
    {kit z d k} (h : Draft e t.site kit z d k) :
    ∃ c, Keyed e t.site c ∧ t.Spun c

end

namespace Spin
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.UPar

open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open scoped Matrix.Norms.Elementwise

open Stabilization.Branching.WJ SmoothBranching.WJ SmoothBranching.Hb

/-! ## The gauge drape on physical readings -/

local notation "G" => Ground (Ten ℝ)

lemma lie_scaled {m : V 4 → Mat 4 4} {z : V 4} (hm : DifferentiableAt ℝ m z)
    (c : Ch) (v : V 4 → V 4) :
    Coord.lieDeriv v (fun y => Real.exp (seam c y) • m y) z =
      Real.exp (seam c z) •
        (Coord.lieDeriv v m z + (2 * (c.sgn * v z 0)) • m z) := by
  let σ : V 4 →L[ℝ] ℝ := (2:ℝ) • c.sgn • ContinuousLinearMap.proj 0
  have he : HasFDerivAt (fun y => Real.exp (seam c y)) (Real.exp (seam c z) • σ) z :=
    σ.hasFDerivAt.exp
  rw [Coord.lieDeriv, Coord.lieDeriv, fderiv_fun_smul he.differentiableAt hm,
    he.fderiv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    mul_smul_comm, smul_mul_assoc]
  rw [show σ (v z) = 2 * (c.sgn * v z 0) from rfl, smul_eq_mul, mul_smul]
  simp only [smul_add]
  abel

lemma gauge_drape (c : Ch) {u a du : G} {x : Ground (V 4)} {z : V 4}
    (hgood : Reduced.Good (u.uncurry z))
    (hu : ContDiffAt ℝ 1 u.uncurry z)
    (hm : DifferentiableAt ℝ (Ha.met u) z)
    (h : du.uncurry z = a.uncurry z + drape c u x z) :
    dmet u du z - dmet u a z =
      Coord.lieDeriv x.uncurry (Ha.met u) z +
        (2 * (c.sgn * x.uncurry z 0)) • Ha.met u z := by
  have h' : (du - a).uncurry z = drape c u x z := by
    change du.uncurry z - a.uncurry z = _
    rw [h, add_sub_cancel_left]
  have he := congrArg mat ((eq_drape_iff c hgood).mp h')
  have hg := (gland_cd c hu).differentiableAt one_ne_zero
  have hs : (fun y => mat (gland c u y)) = (fun y => Real.exp (seam c y) • Ha.met u y) :=
    funext (mat_gland c u)
  rw [mat_dGland, lie_j1 hg, hs, lie_scaled hm] at he
  rw [← Pi.sub_apply, ← map_sub]
  exact smul_right_injective _ (Real.exp_ne_zero _) he

/-! ## A console over the physical seed -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Ground E} {P : ℝ} {k : ℕ}

lemma cloth_cd [CompleteSpace E] (h : Texture P k u) {n} (hn : n < k) :
    ContDiff ℝ n u.uncurry := by
  simpa using h.twField.cd hn 1

lemma clean [CompleteSpace E] (h : Texture P k u) {n} (hn : n < k) : MR.Clean n univ u :=
  fun _ _ => (cloth_cd h hn).contDiffAt

omit [NormedSpace ℝ E] in
lemma per (h : Texture P k u) : Function.Periodic u.uncurry (tx P 0) :=
  fun x => Mantle.uncurry_shift h.periodic x

end

variable [SiteCore] [SiteData] [Cusp.Engine]

local notation "L" θ:arg => 92 * Turf.S θ / 100
local notation "K" θ:arg => (Turf.S θ * 76 / 100)
local notation "N" s:arg => (3 + Job.loss (Cmd.job (Console.cmd s)))

structure Center (e : Env) (s : Console e.θ) : Prop extends Palette e false s where
  cd : IsCd (L e.θ : ℕ) s.site.g
  stereo : Stereo e s
  zero : Stereo.Zero e s
  cover : KeyCover e s.toShow

namespace Center

variable {e : Env} {s : Console e.θ} (h : Center e s)
include h

lemma periods : s.P = s.site.P := h.outline.story.period

lemma period : s.cmd.job.P = s.P := by rw [h.stereo.job]; rfl
lemma top : s.cmd.job.tier = .top := by rw [h.stereo.job]; rfl

lemma depth : N s < K e.θ := by
  rw [h.stereo.job, h.outline.story.legit.job_loss]
  upar at h.outline.live.valid.tower

lemma k_all : K e.θ ≤ e.θ.palette ∧ e.θ.palette ≤ L e.θ := by
  constructor <;> upar at h.outline.live.valid.tower

lemma works : s.cmd.kit.Works s.cmd.job 1 :=
  h.keyed.works.of_le (by upar at h.outline.live.valid.tower)

lemma west : Texture s.P e.θ.palette s.u :=
  ⟨h.outline.iso, h.outline.live.per, h.outline.live.periodic.u⟩

lemma east : Texture s.P e.θ.palette s.v :=
  ⟨h.outline.union.iso, h.outline.union.per, h.outline.union.period⟩

lemma u : MR.Clean (N s) univ s.u := clean h.west (h.depth.trans_le h.k_all.1)
lemma v : MR.Clean (N s) univ s.v := clean h.east (h.depth.trans_le h.k_all.1)

lemma i : MR.Form (N s) univ s.P s.I := h.u.met_form h.west.periodic
lemma east_form : MR.Form (N s) univ s.P s.E := h.v.met_form h.east.periodic

lemma metric : MetricOn (N s) (interior keyhole) s.I :=
  fun y hy => ⟨(h.cover.metricI _ (interior_subset hy)).1, h.i.cd y trivial⟩

lemma base : s.cmd.kit.BasePoint s.cmd.job keyhole s.I s.cmd.knobs :=
  ⟨h.works, by simpa [h.keyed.slip] using h.stereo.accepts, fun x hx =>
    ⟨(h.metric x hx).1, (h.metric x hx).2.of_le (Nat.cast_le.mpr (by omega))⟩⟩

lemma agreeI : EqOn s.site.i s.I (interior keyhole) :=
  fun _ hy => (h.cover.agreeI _ (interior_subset hy)).self_of_nhds

lemma high : N s ≤ L e.θ :=
  h.depth.le.trans (h.k_all.1.trans h.k_all.2)

lemma actual {g : Fabric} (hg : IsCd (L e.θ : ℕ) g) (hp : Echo s.site.p g) (c : Ch)
    {n : ℕ} (hn : n ≤ L e.θ) :
    MR.Form n univ s.P (back c g) := by
  have hd := hg.of_le (Nat.cast_le.mpr hn)
  rw [h.periods]
  exact ⟨fun _ _ => (contDiff_back
      (WithTop.coe_le_coe.mpr le_top)
      (fun _ hx => (hd.contDiffAt hx).contDiffWithinAt) c).contDiffAt,
    fun _ _ => .of_forall (back_symm _ _), hp.back c⟩

end Center

/-! ## Gauge correction -/

section
variable {e : Env} {s : Console e.θ}

/-- Chamber-corrected variation and gauge fields. -/
structure Restored (s : Console e.θ) (v : Fabric) (du dv : G)
    (dξ : Slots ℝ) : Prop where
  weave : Weave s.setup s.east s.xi s.cap s.u s.v s.P (K e.θ) du dv dξ 0
  west : ∃ x : Ground (V 4), Texture s.P (K e.θ) x ∧ ∀ z ∈ interior keyhole,
    s.dI du z - gi v z =
      Coord.lieDeriv x.uncurry s.I z - (2 * x.uncurry z 0) • s.I z
  east : ∃ y : Ground (V 4), Texture s.P (K e.θ) y ∧ ∀ z ∈ interior eastWindow,
    s.dE dv z - geP v z =
      Coord.lieDeriv y.uncurry s.E z + (2 * y.uncurry z 0) • s.E z

lemma Center.restore [Tracks] [PaletteAPI] [CombAPI] [CureAPI]
    (h : Center e s) {v : Fabric}
    (hv : Render.CapTangent 2 s.site.p (L e.θ) s.site.g v) :
    ∃ du dv dξ, Restored (e := e) s v du dv dξ := by
  have hz := h.outline.live.valid
  have g := h.outline.story.posture.header
  have hr : s.cap ∈ Icc 0.193 0.202 := by rw [h.outline.story.cap]; constructor <;> norm_num
  have hp : Cyl.shift s.site.p = s.P := h.periods.symm
  let m := e.θ.S * 88 / 100
  have hm : m + 20 < e.θ.palette := by unfold m; upar at hz.tower
  have h₂ : 2 < m := by unfold m; upar at hz.tower
  have h₂' : 2 < e.θ.palette := by omega
  have h₂'' : 2 ≤ ((L e.θ : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast h₂'.le.trans h.k_all.2
  have wu := h.west
  have ev := h.east
  have gi' := fun z hz => h.outline.story.mantle.good_i g.base (z := z) hz
  have ge' := fun z hz => h.outline.story.mantle.good_e g.base (z := z) hz
  -- Dress the vacuum variation in chamber variables.
  obtain ⟨a, b, hd, ha⟩ := CureAPI.makeD (m := m) hr g.p_pos le_rfl
    hv.echo (hv.isCd.of_le (Nat.cast_le.mpr (hm.le.trans h.k_all.2)))
    (hp.symm ▸ wu.periodic) (hp.symm ▸ ev.periodic)
    (cloth_cd wu hm) (cloth_cd ev hm) gi' ge'
  have ta : Texture s.P m a := ⟨ha.iso_i, ha.per_i, hp ▸ ha.time_i⟩
  have tb : Texture s.P m b := ⟨ha.iso_e, ha.per_e, hp ▸ ha.time_e⟩
  have hc := hd.dcuff ((by norm_num : (0.133 : ℝ) ≤ 0.193).trans hr.1)
  have hv' := (CureAPI.var_iff hr h.outline.story.mantle g.base
      (h.cd.of_le h₂'')
      (by exact_mod_cast cloth_cd wu h₂') (by exact_mod_cast cloth_cd ev h₂')
      hd (hv.isCd.of_le h₂'')
      (by exact_mod_cast cloth_cd ta h₂) (by exact_mod_cast cloth_cd tb h₂)).mp
    (hv.vac.of_full one_lt_two)
  -- Correct to the chamber equations and identify the mismatch.
  obtain ⟨du, dv, dξ, hw, x, y, tx, ty, hx, hy, -⟩ :=
    CombAPI.gauge hz h.outline.live.one h.outline.fort le_rfl ta tb hc hv'
  have h₁ : 1 ≤ ((N s : ℕ) : WithTop ℕ∞) := by norm_cast; omega
  refine ⟨_, _, _, hw, ⟨x, tx, ?_⟩, y, ty, ?_⟩
  · intro z hz
    have hi := h.cover.west (interior_subset hz)
    have hf := gauge_drape .i (gi' z hi) ((h.u z trivial).of_le h₁)
      ((h.i.cd z trivial).differentiableAt (by norm_cast; omega)) (hx z hi)
    rw [hd.i z hi]
    simpa [Ch.sgn, sub_eq_add_neg] using! hf
  · intro z hz
    have he := h.cover.east (interior_subset hz)
    have hf := gauge_drape .e (ge' z he) ((h.v z trivial).of_le h₁)
      ((h.east_form.cd z trivial).differentiableAt (by norm_cast; omega)) (hy z he)
    rw [hd.e z he]
    simpa [Ch.sgn] using! hf

/-! ## Gauge invariance of the readings -/

namespace Center
open SmoothBranching.Extensions

variable (h : Center e s) {v : Fabric}
    {du dv : G} {dξ : Slots ℝ} (hw : Restored (e := e) s v du dv dξ)
include h

lemma row (k l) : s.doutputs du dv dξ k (.row l) =
    s.cmd.kit.dEval s.cmd.job s.I s.cmd.knobs (s.dI du) k l := by
  change s.cmd.drow s.I (s.dI du) k l = _
  rw [Cmd.drow, h.keyed.slip, h.keyed.tilt]; rfl

lemma variation {v : Bichar.Met} (hv : MR.Form (N s) univ s.P v) :
    Hb.Variation s.cmd.job keyhole v :=
  ⟨fun x _ => (hv.cd x trivial).of_le (Nat.cast_le.mpr (by omega)),
   fun x _ => (hv.symm x trivial).self_of_nhds, h.period.symm ▸ hv.periodic⟩

lemma dmet_I (hu : Texture s.P (K e.θ) du) : MR.Form (N s) univ s.P (s.dI du) :=
  h.u.dmet_form (clean hu h.depth) h.west.periodic hu.periodic

include hw

lemma update [TransitionAPI] (hv : Render.CapTangent 2 s.site.p (L e.θ) s.site.g v)
    {z} (hz : EqOn z s.cmd.knobs ↑s.cmd.job.keys)
    (dk dz) (he : EqOn dz dk ↑s.cmd.job.keys) :
    ∃ k, (∀ l, l ∉ s.cmd.job.knobs → k l = dk l) ∧
      (∀ l : s.cmd.job.c.nodes,
        s.dtune s.cmd.rack du l = s.cmd.kit.dDetune s.cmd.job s.site.i (gi v) l) ∧
      s.cmd.kit.dRed s.cmd.job s.I (s.dI du) =
        s.cmd.kit.dRed s.cmd.job s.site.i (gi v) ∧
      ∀ l ∈ s.cmd.job.rows, s.doutputs du dv dξ k (.row l) =
        s.cmd.kit.dEval s.cmd.job s.site.i z (gi v) dz l := by
  obtain ⟨x,tx,hx⟩ := hw.west
  have hf := h.variation (h.actual hv.isCd hv.echo .i h.high)
  have hp : Function.Periodic s.site.i (SmoothBranching.tx s.cmd.job.P 0) :=
    h.period.symm ▸ (h.actual h.cd h.outline.story.posture.header.echo .i h.high).periodic
  obtain ⟨de, dr, dv'⟩ := TransitionAPI.congr h.base hf hp hf.periodic
    h.agreeI.symm (eqOn_refl ..) hz.symm he.symm
  -- Apply gauge erasure directly to the difference.
  have hf' := h.variation (h.dmet_I hw.weave.west)
  obtain ⟨hΔ, d₀, r₀, k, kz, ke⟩ := TransitionAPI.gauge h.top h.works h.zero.mounted h.metric
    (h.period.symm ▸ per tx) (fun z _ => clean tx h.depth z trivial)
    (hf'.periodic.sub hf.periodic) hx
  have lin := TransitionAPI.linear h.base
  refine ⟨dk + k, fun l hl => by simp [kz l hl], ?_, ?_, ?_⟩
  · rintro ⟨l,hl⟩
    have hh := lin.detune_add hf hΔ hl
    rw [d₀ l hl, add_zero, add_sub_cancel, de l hl] at hh
    exact hh
  · have hh := lin.red_add hf hΔ
    rwa [r₀, add_zero, add_sub_cancel, dr] at hh
  · intro l hl
    have hh := lin.eval_add hf hΔ dk k hl
    rw [ke l hl, add_zero, add_sub_cancel, dv' l hl] at hh
    rw [h.row]
    exact hh

lemma pin (hv : Render.CapTangent 2 s.site.p (L e.θ) s.site.g v)
    {k} (hk : EqOn k s.cmd.knobs ↑s.cmd.device.keys)
    (hg : s.cmd.device.Gauge (75 * e.θ.S / 100) s.site.P s.site.e k)
    (dk) :
    ∃ k', ∀ k'', EqOn k' k'' ↑s.cmd.device.keys →
      ∀ i ∈ s.cmd.device.rows, s.doutputs du dv dξ k'' (.pin i) =
        s.cmd.device.dval s.site.e k (geP v) dk i := by
  obtain ⟨y,ty,hy⟩ := hw.east
  have t := h.outline.live.valid.tower
  let n := 75 * e.θ.S / 100
  have hn : n < K e.θ := by unfold n; upar at t
  have hb := clean h.east (hn.trans_le h.k_all.1)
  have base := hb.met_form h.east.periodic
  have d := hb.dmet_form (clean hw.weave.east hn) h.east.periodic hw.weave.east.periodic
  have a := h.actual hv.isCd hv.echo .f (n := n) (by unfold n; upar at t)
  have delta : MR.Form n univ s.P (s.dE dv - geP v) :=
    ⟨fun z hz => (d.cd z hz).sub (a.cd z hz),
      fun z hz => ((d.symm z hz).and (a.symm z hz)).mono fun _ h => h.1.sub h.2,
      d.periodic.sub a.periodic⟩
  rw [← h.periods] at hg
  obtain ⟨l, hl⟩ := hg delta (per ty) (cloth_cd ty hn) fun z hz => by
    have he : s.site.e =ᶠ[𝓝 z] s.E := eventually_of_mem (mem_interior_iff_mem_nhds.mp hz)
      fun _ hx => h.cover.agreeE hx
    rw [Coord.lieDeriv, he.fderiv_eq, he.self_of_nhds]
    exact hy z hz
  refine ⟨dk + l, fun k'' h'' i hi => ?_⟩
  have work := h.stereo.east_works
  let f := s.cmd.device.dval s.E s.cmd.knobs
  have j : 6 + s.cmd.job.loss ≤ n := by
    rw [h.stereo.job, h.outline.story.legit.job_loss]
    unfold n
    upar at t
  have lower {g} (h : MR.Form n univ s.P g) :
      MR.Form (6 + s.cmd.job.loss) eastWindow s.P g :=
    ⟨fun z _ => (h.cd z trivial).of_le (Nat.cast_le.mpr j), fun z _ => h.symm z trivial, h.periodic⟩
  have hadd : f (s.dE dv) (dk + l) i =
      f (geP v) dk i + f (s.dE dv - geP v) l i := by
    have stable := work.stable (l := (⊥ : Filter Unit)) (by omega)
      h.stereo.live (lower base) h.cover.slicedE hi
    simpa only [one_smul, add_sub_cancel] using! stable.linear (lower a) (lower delta) dk l 1 1
  have ha {g k'} : f g k' i = s.cmd.device.dval s.site.e k g k' i :=
    work.dval_congr h.cover.agreeE.symm hk.symm (eqOn_refl ..) (eqOn_refl ..) hi
  have hk' : f (s.dE dv) k'' i = f (s.dE dv) (dk + l) i :=
    work.dval_congr (eqOn_refl ..) (eqOn_refl ..) (eqOn_refl ..) h''.symm hi
  change f _ _ _ = _
  rw [hk', hadd, ha, ha, hl i hi, add_zero]

omit hw

lemma signal [MarkAPI] [Frame.ReadingAPI] [SignalAPI] (hu : Texture s.P (K e.θ) du) :
    s.signal du = s.cmd.kit.dRed s.cmd.job s.I (s.dI du) := by
  have ha : s.Audible du :=
    ⟨hu.periodic, (hu.mono (n := e.θ.xt / 1000)
      (by unfold Turf.xt; upar at h.outline.live.valid.tower)).iso⟩
  let g (t : ℝ) := s.I + t • s.dI du
  have hz : g 0 = s.I := by simp [g]
  have hg := h.i
  have hd := h.dmet_I hu
  have hcd (x) : ContDiffAt ℝ (N s : ℕ) (Function.uncurry g) (0,x) :=
    ((hg.cd x trivial).comp (f := Prod.snd) (0,x) contDiffAt_snd).add
      (contDiffAt_fst.smul ((hd.cd x trivial).comp (f := Prod.snd) _ contDiffAt_snd))
  have hp : MetricPath s.cmd.job (N s) (interior keyhole) g 0 := {
    cd x _ := hcd x
    sliced x hx := (hcd x).continuousAt.tendsto.eventually_sliced
      (show Sliced (g 0 x) from hz.symm ▸ (h.metric x hx).1.sliced)
      (.of_forall fun y =>
        (hg.symm y.2 trivial).self_of_nhds.add
          ((hd.symm y.2 trivial).self_of_nhds.smul y.1))
    periodic := .of_forall fun t => by
      rw [h.period]
      intro x
      simp only [g, Pi.add_apply, Pi.smul_apply]
      rw [hg.periodic, hd.periodic]
  }
  have he := MarkAPI.execute_path (z := fun _ => s.cmd.knobs) (u := 0) h.works
    (by rw [hz]; exact h.base.accepts) (hp.of_le (by omega)) (fun _ _ => contDiffAt_const)
  have hj : s.cmd.job.a = e.θ.a := by rw [h.stereo.job]; rfl
  symm
  apply HasDerivAt.deriv
  apply SignalAPI.path (e := fun t => s.cmd.kit.source s.cmd.job (g t))
    h.outline.live ha _ he.source.contDiffAt.continuousAt
  · filter_upwards [he.accepts] with t ht
    obtain ⟨r, hr⟩ := ht.valid.red
    rw [← hj, ← h.period]
    rw [← hr.facts.read_eq] at hr
    exact hr
  · rw [hz, h.stereo.source]
    exact h.outline.story.seam.symm

end Center
end

end Spin

open Stab.Spin SmoothBranching.Spin

/-! ## Fill the complement -/

public theorem makeSpin [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [KeyAPI] [PaletteAPI]
    [CombAPI] [CureAPI] [Hb.MarkAPI] [Frame.ReadingAPI] [SignalAPI] [Hb.TransitionAPI]
    : SpinAPI := by
  constructor
  intro e t ho kit z device k hd
  have east (k') (hk : EqOn k k' ↑device.keys) :=
    ho.story.legit.license.valid ho.story.grade hd.supports (hd.mount k' hk)
  obtain ⟨knobs, hi, hz, hk⟩ := stitch (east k (eqOn_refl ..)).disjoint z k
  let c : Cmd := ⟨e.job t.site.P, kit, device, knobs, 0, 0⟩
  let s : Console e.θ := ⟨t, c⟩
  have ⟨ha, hm⟩ := Hb.MarkAPI.inactive hd.works hd.mounted.accepts hz (eqOn_refl ..)
  have hkey : Keyed e t.site c :=
    ⟨rfl, rfl, rfl, hi, hd.works, Hb.MarkAPI.mount_congr hd.works hd.mounted ha hm, east knobs hk⟩
  have hp : Palette e false s := ⟨ho, hkey⟩
  have h : Center e s := ⟨hp, hd.cd, hp.stereo, hp.zero, ho.story.cover⟩
  refine ⟨c, hkey, ?_⟩
  intro q b r
  obtain ⟨v, dz, dk, hv, haz, dy, pin⟩ := hd.reach (q, fun l => b (.row l), r) (fun i => b (.pin i))
  obtain ⟨du, dv, dξ, hw⟩ := h.restore hv
  obtain ⟨key, ep⟩ := h.pin hw hv hk hd.gauge dk
  obtain ⟨l, off, wl, el⟩ := stitch_adjust h.keyed.disjoint dz key
    (fun _ h => haz _ (Finset.disjoint_left.mp (Hb.presets_disjoint_knobs _ _) h))
  obtain ⟨k', ko, det, sig, ev⟩ := h.update hw hv hz l dz wl
  have el' : EqOn key k' ↑s.cmd.device.keys := by
    refine el.trans fun _ hx => (ko _ (fun hm =>
      Finset.disjoint_right.mp h.keyed.disjoint hx (Finset.mem_union_right _ hm))).symm
  simp only [Pass.diff, Prod.mk.injEq] at dy
  obtain ⟨dy₁, dy₂, dy₃⟩ := dy
  exact ⟨_, _, _, k', hw.weave,
    fun i hi => (ko i (fun hx => hi (s.cmd.west_adjust hx))).trans (off i hi),
    (h.signal hw.weave.west).trans (sig.trans dy₃),
    funext fun i => (det i).trans (congrFun dy₁ i),
    fun i hi => (ep k' el' i hi).trans (pin hi),
    fun l hl => (ev l hl).trans (congrFun dy₂ ⟨l,hl⟩)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.makeSpin

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
