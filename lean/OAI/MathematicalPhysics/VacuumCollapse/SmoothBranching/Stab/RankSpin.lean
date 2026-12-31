module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPhiEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBComb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.CureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.TransitionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.ActionAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal

/-!
# From the rank disk to chamber ranks

For making the first strong station (Xm). Spin up the needed
rank complement, using periodic variations of a fixed period.

* On the physical side use the disk; keep rate controls among
  the extra outputs.
* Gauge the vacuum variations through both chambers (Ha5);
  allocation output zero.
* Check the readouts after gauging, adjusting auxiliary variations
  where needed. This uses the zero-order calibration at the disk center.

One doesn't assume enough smoothness of the disk section to differentiate
geometric readouts by a high-order plot law on the section itself.
We compose through cylinders with a finite-regularity norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open Cal Cyl Rig EAlg Ha Filter Set
open scoped Topology FastInstances Matrix

@[expose] public section

/-- Periodic rank complement on the seed outline. -/
def Run.Spun {θ : Turf} (s : Run θ) (c : Cmd) : Prop :=
  ∀ (a : c.job.c.nodes → ℝ) (b : Meter → ℝ) (r : Frame.Rates),
    ∃ du dv dξ dk,
      Weave s.setup s.east s.xi s.cap s.u s.v s.P (θ.S * 76 / 100) du dv dξ 0 ∧
      (∀ k, k ∉ c.job.knobs → dk k = 0) ∧
      s.signal du = r ∧ s.dtune c.rack du = a ∧
      (c.job.pinned = true → s.doutputs c du dv dξ dk .pin = b .pin) ∧
      ∀ j ∈ c.job.rows, s.doutputs c du dv dξ dk (.row j) = b (.row j)

class SpinAPI [SiteCore] [SiteData] [Cusp.Engine] : Prop where
  spin {e : Env} {t : Show e.θ}
    (ho : Outline e false t)
    (h : Disk e.farm (cap false) (97 * e.θ.S / 100) (e.job t.site.P) t.site) :
    ∃ c, Keyed e t.site c ∧ t.Spun c

end

namespace Spin
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open scoped FastInstances.Elementwise
sb_fix_matrix
open scoped Matrix.Norms.Elementwise

/-! ## Disk differentials on the cylinder -/

open Rig.Probe WJ

variable {p k : ℕ}

/-- Continuous jet evaluation. -/
lemma jet_cont (hk : 2 ≤ k) {x : V 4} (hx : x ≠ 0) :
    Continuous (fun g : Cell p k => Render.rj2 g.val x) := by
  rw [continuous_iff_continuousAt]
  intro g
  have h₀ := (g.joint hx).of_le (show 2 ≤ (k : WithTop ℕ∞) by exact_mod_cast hk)
  have hd (j : Fin 4) :
      ContDiffAt ℝ 1 (fun z => pd j z.1.val z.2) (g,x) := by
    have h : ContDiffAt ℝ 1 (fun z => fderiv ℝ z.1.val z.2) (g,x) := by
      apply ContDiffAt.fderiv (n := 2) _ contDiffAt_snd (by decide)
      exact h₀.comp (f := fun z => (z.1.1,z.2)) ((g,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact h.clm_apply contDiffAt_const
  apply ContinuousAt.prodMk
  · apply ContinuousAt.prodMk
    · exact h₀.continuousAt.comp (f := fun a => (a,x))
          (continuousAt_id.prodMk continuousAt_const)
    · exact continuousAt_const.smul (f := fun _ => rad x)
        (g := fun a : Cell p k => (j2 a.val x).1.2) (continuousAt_pi.mpr fun j =>
        (hd j).continuousAt.comp (f := fun a => (a,x))
          (continuousAt_id.prodMk continuousAt_const))
  · refine continuousAt_const.smul (f := fun _ => rad x ^ 2)
      (g := fun a : Cell p k => (j2 a.val x).2)
      (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_)
    have h : ContDiffAt ℝ 0 (fun z => fderiv ℝ (pd j z.val) x) g :=
      ContDiffAt.fderiv (hd j) contDiffAt_const (by decide)
    exact (h.clm_apply contDiffAt_const).continuousAt

lemma vac_var (hk : 2 ≤ k) {α : ℝ} {g : ℝ → Cell p k} {v : Cell p k}
    (hv : HasDerivAt g v 0)
    (hr : ∀ᶠ t in 𝓝 0, Render.Reg α p (g t).val) :
    Render.Cap α (Render.gravLin (g 0).val v.val) := by
  intro x hx
  by_cases h : x = 0
  · rw [h, Render.gravLin_at_zero]
  have hd : (mat ((g 0).val x)).det ≠ 0 :=
    Render.det_ne_of_good hr.self_of_nhds.damped.base.good h
  have hc (u : Cell p k) : IsCd 2 u.val := u.isCd.of_le (by exact_mod_cast hk)
  let ev : Cell p k →L[ℝ] Jet2 (Ten ℝ) := {
    toFun u := Render.rj2 u.val x
    map_add' a b := by rw [Cyc.val_add]; exact congrFun (Render.rj2_linear.add (hc a) (hc b)) x
    map_smul' c a := by rw [Cyc.val_smul]; exact congrFun (Render.rj2_linear.smul c a.val) x
    cont := jet_cont hk h
  }
  have hr := Render.grav_deriv (g := fun t => (g t).val) (h := v.val) h hd
    (ev.hasFDerivAt.comp_hasDerivAt 0 hv) |>.unique
      ((hasDerivAt_const _ 0).congr_of_eventuallyEq (hr.mono fun _ ht => ht.vac x hx))
  exact hr

open Rig.Dials Hb

lemma cd_back_joint (c : Ch) (z : Cell p k × V 4) :
    ContDiffAt ℝ k (fun y => back c y.1.val y.2) z := by
  have hk : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have hv := (z.1.joint (place_ne c z.2)).comp (f := fun y => (y.1, place c y.2)) z
    (contDiffAt_fst.prodMk (((contDiff_place c).of_le hk).contDiffAt.comp z contDiffAt_snd))
  have hm := mat.contDiff.contDiffAt.comp z hv
  have hf : ContDiff ℝ k (fun y : Cell p k × V 4 => frame c y.2) :=
    ((contDiff_frame c).of_le hk).comp contDiff_snd
  have h : ContDiff ℝ k (fun y : Mat 4 4 × Mat 4 4 => pull y.1 y.2) :=
    (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd
  have hh := h.contDiffAt.comp z (hm.prodMk hf.contDiffAt)
  simp only [Function.comp_def] at hh
  exact hh

/-- Replace a low-regularity path by its tangent. -/
lemma dial {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℝ → E} {v : E} {f : ℝ → F} {b : F}
    (hv : HasDerivAt x v 0) (g : E → F) (hg : DifferentiableAt ℝ g (x 0))
    (hy : ∀ᶠ t in 𝓝 0, g (x t) = g (x 0) + t • b)
    (he : ∀ t, f t = g (x 0 + t • v)) : deriv f 0 = b := by
  have hs : HasDerivAt (fun t : ℝ => x 0 + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (x 0)
  have hr : HasDerivAt (fun t : ℝ => g (x 0) + t • b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add (g (x 0))
  have h := hg.hasFDerivAt
  exact ((h.comp_hasDerivAt_of_eq 0 hs (by simp)).congr_of_eventuallyEq
      (.of_forall he)).deriv.trans
    ((h.comp_hasDerivAt 0 hv).unique (hr.congr_of_eventuallyEq hy))

lemma inputs_pencil (j : Job) (x : Dials.X j) (a v : A j) (t : ℝ) :
    inputs j x (a + t • v) = inputs j x a + t • inputs j 0 v := by
  funext k
  simp only [inputs, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> simp

lemma reach [MarkAPI] [Pin.DeviceAPI] {j : Job} {d : Dials} {x : Dials.X j} {a : A j}
    {g : Fabric} {U W : Set (V 4)} {α : ℝ}
    (hd : Disc α p k (fun g => d.eval j g x) g a)
    (hp : j.P = shift p) (hx : j.tier = .top)
    (hk : 1 + j.loss ≤ k)
    (hi : ∀ y ∈ interior U, Sliced (gi g y))
    (he : ∀ y ∈ interior W, Sliced (ge g y))
    (hw : d.kit.Works j 1)
    (ha : d.kit.Accepts j U (gi g) (inputs j x a) 0)
    (hb : j.pinned = true → d.pin.Armed (ge g) j.P 1 W)
    (pin : ℝ) (q : j.c.nodes → ℝ) (b : Row → ℝ) (r : Frame.Rates) :
    ∃ (v : Cell p k) (dk : Knob → ℝ), Render.Cap α (Render.gravLin g v.val) ∧
      (∀ l, l ∉ j.knobs → dk l = 0) ∧
      (j.pinned = true → d.pin.dRead (ge g) j.P (ge v.val) = pin) ∧
      (∀ l (h : l ∈ j.c.nodes), d.kit.dDetune j (gi g) (gi v.val) l = q ⟨l,h⟩) ∧
      (∀ l ∈ j.rows, d.kit.dEval j (gi g) (inputs j x a) (gi v.val) dk l = b l) ∧
      d.kit.dRed j (gi g) (gi v.val) = r := by
  -- Slice the disk section.
  let goal : Y j := ((fun _ => pin), q, fun l => b l, fun _ => (r,0))
  obtain ⟨w, v, hg, hw', hv, hz⟩ :
      ∃ (w : ℝ → Cell p k × A j), ∃ v, (w 0).1.val = g ∧ (w 0).2 = a ∧ HasDerivAt w v 0 ∧
        ∀ᶠ t in 𝓝 0, d.eval j (w t).1.val x (w t).2 = d.eval j g x a + t • goal ∧
          Render.Reg α p (w t).1.val := by
    obtain ⟨f, hg, hz, hc, he⟩ := hd
    have hm : HasDerivAt (fun t : ℝ => t • goal) goal 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const goal
    have hv := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hm (by simp)
    have ht : Tendsto (fun t => t • goal) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hm.continuousAt.tendsto
    exact ⟨_, _, by simpa, by simpa, hv, ht.eventually he⟩
  subst a g
  have hk' : 2 ≤ k := by have := j.loss_bound; omega
  -- Execute freely through the cell as parameter, not through the section.
  let g' (z : Cell p k × A j) := gi z.1.val
  let z' (z : Cell p k × A j) := inputs j x z.2
  have hcd (y : V 4) : ContDiffAt ℝ k (Function.uncurry g') (w 0, y) := by
    have h := (cd_back_joint .i _).comp (f := fun a => (a.1.1,a.2)) (w 0,y)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    simp only [Function.comp_def] at h
    exact h
  have hg : MetricPath j k (interior U) g' (w 0) := {
    cd y _ := hcd y
    sliced y h := (hcd y).continuousAt.tendsto.eventually_sliced (hi y h)
      (.of_forall fun _ => back_symm ..)
    periodic := .of_forall fun z => by rw [hp]; exact z.1.echo.back .i
  }
  have hc := MarkAPI.execute_path (a := w 0) (g := g') (z := z') hw ha (hg.of_le hk) (fun l _ =>
    ((contDiff_inputs j _ l).comp (contDiff_const.prodMk contDiff_snd)).contDiffAt)
  refine ⟨v.1, inputs j 0 v.2,
    vac_var (g := fun t => (w t).1) hk' hv.fst (hz.mono fun _ h => h.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro l h
    simp [inputs, h]
  · intro active
    apply (Pin.Device.Armed.dRead_cyc (ℓ := fun t => (w t).1) (f := (w 0).1)
        (hb active) hk' he rfl hv.fst).unique
    have hh := ((hasDerivAt_id' (0 : ℝ)).smul_const pin).const_add
      (d.pin.read (ge (w 0).1.val) j.P)
    rw [one_smul] at hh
    exact hh.congr_of_eventuallyEq (hz.mono fun _ h => congrArg (fun y : Y j => y.1 ⟨(),active⟩) h.1)
  · intro l hl
    unfold MarkKit.dDetune
    refine dial hv _ ((hc.detunePlot.detune l hl).contDiffAt.differentiableAt ?_) ?_ ?_
    · norm_cast
    · exact hz.mono fun _ h => congrArg (fun y : Y j => y.2.1 ⟨l,hl⟩) h.1
    · simp [g', gi, back_add, back_smul]
  · intro l hl
    unfold MarkKit.dEval
    have ht := hc.eval (v := fun _ _ => 0) (v₀ := fun _ => 0)
      (fun _ _ => contDiffAt_const.tendsCAt) hl
    refine dial hv _ (ht.contDiffAt.differentiableAt (by simp)) ?_ ?_
    · exact hz.mono fun _ h => congrArg (fun y : Y j => y.2.2.1 ⟨l,hl⟩) h.1
    · simp [g', gi, back_add, back_smul, z', inputs_pencil]
  · unfold MarkKit.dRed
    refine dial hv _ (hc.red.contDiffAt.differentiableAt (by simp)) ?_ ?_
    · exact hz.mono fun _ h => congrArg (fun y : Y j => (y.2.2.2 ⟨(),hx⟩).1) h.1
    · simp [g', gi, back_add, back_smul]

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
    (hu : ContDiffAt ℝ 1 u.uncurry z)
    (hm : DifferentiableAt ℝ (Ha.met u) z)
    (h : du.uncurry z = a.uncurry z + drape c u x z) :
    dmet u du z - dmet u a z =
      Coord.lieDeriv x.uncurry (Ha.met u) z +
        (2 * (c.sgn * x.uncurry z 0)) • Ha.met u z := by
  have h' : (du - a).uncurry z = drape c u x z := by
    change du.uncurry z - a.uncurry z = _
    rw [h, add_sub_cancel_left]
  have he := congrArg mat ((eq_drape_iff c).mp h')
  have hg := (gland_cd c hu).differentiableAt one_ne_zero
  have hs : (fun y => mat (gland c u y)) = (fun y => Real.exp (seam c y) • Ha.met u y) :=
    funext (mat_gland c u)
  rw [mat_dGland, lie_j1 hg, hs, lie_scaled hm] at he
  rw [← Pi.sub_apply, ← map_sub]
  exact smul_right_injective _ (Real.exp_ne_zero _) he

/-! ## A console at the disk center -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Ground E} {P : ℝ}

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

local notation "L" θ:arg => 97 * Turf.S θ / 100
local notation "K" θ:arg => (Turf.S θ * 76 / 100)
local notation "N" s:arg => (3 + Job.loss (Cmd.job (Console.cmd s)))

structure Center (e : Env) (s : Console e.θ) : Prop extends Palette e false s where
  reg : Render.Reg (cut (cap false)) s.site.p s.site.g
  cd : IsCd (L e.θ : ℕ) s.site.g
  stereo : Stereo e s
  zero : Stereo.Zero e s
  cover : KeyCover e s.toShow

namespace Center

variable {e : Env} {s : Console e.θ} (h : Center e s)
include h

lemma periods : s.P = s.site.P := h.outline.story.period
lemma period : s.cmd.job.P = s.P := by rw [h.stereo.job]; rfl
lemma period' : s.cmd.job.P = s.site.P := h.period.trans h.periods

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

lemma east_slice (x) (hx : x ∈ interior (Pin.cage e.K)) : Sliced (s.E x) :=
  (h.cover.metricE _ (interior_subset hx)).1.sliced

lemma agreeI : EqOn s.site.i s.I (interior keyhole) :=
  fun _ hy => (h.cover.agreeI _ (interior_subset hy)).self_of_nhds

lemma agreeE : EqOn s.site.e s.E (interior (Pin.cage e.K)) :=
  fun _ hy => (h.cover.agreeE _ (interior_subset hy)).self_of_nhds

lemma high : N s ≤ L e.θ :=
  h.depth.le.trans (h.k_all.1.trans h.k_all.2)

lemma actual {g : Fabric} (hg : IsCd (L e.θ : ℕ) g) (hp : Echo s.site.p g) (c : Ch) :
    MR.Form (N s) univ s.P (back c g) := by
  have hd := hg.of_le (Nat.cast_le.mpr h.high)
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
structure Restored (s : Console e.θ) (v : Cell s.site.p (L e.θ)) (du dv : G)
    (dξ : Slots ℝ) : Prop where
  weave : Weave s.setup s.east s.xi s.cap s.u s.v s.P (K e.θ) du dv dξ 0
  west : ∃ x : Ground (V 4), Texture s.P (K e.θ) x ∧ ∀ z ∈ interior keyhole,
    s.dI du z - gi v.val z =
      Coord.lieDeriv x.uncurry s.I z - (2 * x.uncurry z 0) • s.I z
  east : ∃ y : Ground (V 4), Texture s.P (K e.θ) y ∧ ∀ z ∈ interior (Pin.cage e.K),
    s.dE dv z - ge v.val z =
      Coord.lieDeriv y.uncurry s.E z + (2 * y.uncurry z 0) • s.E z

lemma Center.restore [Tracks] [PaletteAPI] [CombAPI] [CureAPI]
    (h : Center e s) (v : Cell s.site.p (L e.θ))
    (hv : Render.Cap (cut (cap false)) (Render.gravLin s.site.g v.val)) :
    ∃ du dv dξ, Restored (e := e) s v du dv dξ := by
  have hz := h.outline.live.valid
  have hcap : s.cap = cap false := h.outline.story.cap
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
  -- Dress the vacuum variation in chamber variables.
  obtain ⟨a, b, hd, ha⟩ := CureAPI.makeD (m := m) hr h.reg.hp le_rfl
    v.echo (v.isCd.of_le (Nat.cast_le.mpr (hm.le.trans h.k_all.2)))
    (hp.symm ▸ wu.periodic) (hp.symm ▸ ev.periodic)
    (cloth_cd wu hm) (cloth_cd ev hm)
  have ta : Texture s.P m a := ⟨ha.iso_i, ha.per_i, hp ▸ ha.time_i⟩
  have tb : Texture s.P m b := ⟨ha.iso_e, ha.per_e, hp ▸ ha.time_e⟩
  have hc := hd.dcuff ((by norm_num : (0.133 : ℝ) ≤ 0.193).trans hr.1)
  have hv' := (CureAPI.var_iff hr h.outline.story.mantle h.reg.damped.base
      (h.cd.of_le h₂'')
      (by exact_mod_cast cloth_cd wu h₂') (by exact_mod_cast cloth_cd ev h₂')
      hd (v.isCd.of_le h₂'')
      (by exact_mod_cast cloth_cd ta h₂) (by exact_mod_cast cloth_cd tb h₂)).mp
    (hcap.symm ▸ hv)
  -- Correct to the chamber equations and identify the mismatch.
  obtain ⟨du, dv, dξ, hw, x, y, tx, ty, hx, hy, -⟩ :=
    CombAPI.gauge hz h.outline.live.one h.outline.fort le_rfl ta tb hc hv'
  have h₁ : 1 ≤ ((N s : ℕ) : WithTop ℕ∞) := by norm_cast; omega
  refine ⟨_, _, _, hw, ⟨x, tx, ?_⟩, y, ty, ?_⟩
  · intro z hz
    have hi := h.cover.west (interior_subset hz)
    have hf := gauge_drape .i ((h.u z trivial).of_le h₁)
      ((h.i.cd z trivial).differentiableAt (by norm_cast; omega)) (hx z hi)
    rw [hd.i z hi]
    simpa [Ch.sgn, sub_eq_add_neg] using! hf
  · intro z hz
    have he := h.cover.east (interior_subset hz)
    have hf := gauge_drape .e ((h.v z trivial).of_le h₁)
      ((h.east_form.cd z trivial).differentiableAt (by norm_cast; omega)) (hy z he)
    rw [hd.e z he]
    simpa [Ch.sgn] using! hf

/-! ## Gauge invariance of the readings -/

namespace Center

variable (h : Center e s) {v : Cell s.site.p (L e.θ)}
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

omit h [SiteCore] [SiteData] [Cusp.Engine] in
lemma step {g v : Bichar.Met}
    (hg : MR.Form (N s) univ s.P g)
    (hv : MR.Form (N s) univ s.P v)
    (hs : ∀ x ∈ interior (Pin.cage e.K), Sliced (g x)) :
    Pin.Step g v (Pin.cage e.K) :=
  ⟨hs, fun x _ => (hv.symm x trivial).self_of_nhds,
    fun x _ => (hg.cd x trivial).of_le (by norm_cast; omega),
    fun x _ => (hv.cd x trivial).of_le (by norm_cast; omega)⟩

lemma dmet_I (hu : Texture s.P (K e.θ) du) : MR.Form (N s) univ s.P (s.dI du) :=
  h.u.dmet_form (clean hu h.depth) h.west.periodic hu.periodic

include hw

lemma update [TransitionAPI] (dk) :
    ∃ k, (∀ l, l ∉ s.cmd.job.knobs → k l = dk l) ∧
      (∀ l : s.cmd.job.c.nodes,
        s.dtune s.cmd.rack du l = s.cmd.kit.dDetune s.cmd.job s.site.i (gi v.val) l) ∧
      s.cmd.kit.dRed s.cmd.job s.I (s.dI du) =
        s.cmd.kit.dRed s.cmd.job s.site.i (gi v.val) ∧
      ∀ l ∈ s.cmd.job.rows, s.doutputs du dv dξ k (.row l) =
        s.cmd.kit.dEval s.cmd.job s.site.i s.cmd.knobs (gi v.val) dk l := by
  obtain ⟨x,tx,hx⟩ := hw.west
  have hf := h.variation (h.actual v.isCd v.echo .i)
  have hp : Function.Periodic s.site.i (SmoothBranching.tx s.cmd.job.P 0) :=
    h.period.symm ▸ (h.actual h.cd h.reg.echo .i).periodic
  obtain ⟨de, dr, dv'⟩ := TransitionAPI.congr h.base hf hp hf.periodic
    h.agreeI.symm (eqOn_refl ..) (eqOn_refl ..) (eqOn_refl dk _)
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

lemma pin [Pin.DeviceAPI] (hp : e.pinned = true) (k) :
    s.doutputs du dv dξ k .pin =
      s.cmd.device.dRead s.site.e s.site.P (ge v.val) /
        (2 * s.cmd.device.shape s.E s.P) := by
  obtain ⟨y,ty,hy⟩ := hw.east
  have tv := hw.weave.east
  have te := h.east_form
  have hv := h.v.dmet_form (clean tv h.depth) h.east.periodic tv.periodic
  have ha := h.actual v.isCd v.echo .e
  have he' := step te hv h.east_slice
  have he := step te ha h.east_slice
  have c : s.cmd.device.Centered s.E s.P (Pin.cage e.K)
      (s.cmd.device.state s.E s.P) := h.zero.centered hp
  have c' := h.keyed.centered hp
  rw [h.stereo.state hp, ← h.periods] at c'
  change s.cmd.device.dScale s.E s.P (s.dE dv) = _
  rw [c.dScale_eq (v := s.dE dv) (h.stereo.shape_pos hp).ne' he', ← h.periods]
  congr 1
  refine (c.dRead_gauge he he' te.periodic y.uncurry (per ty)
    (fun z _ => (clean ty h.depth z trivial).differentiableAt (by norm_cast; omega))
    ?_).trans (c.dRead_congr c' he ?_ h.agreeE.symm (eqOn_refl ..))
  · intro z hz
    exact ⟨_, (sub_eq_iff_eq_add'.mp (hy z hz)).trans (add_assoc ..).symm⟩
  · exact step (h.actual h.cd h.reg.echo .e) ha
      (fun z hz => h.agreeE hz ▸ h.east_slice z hz)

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

/-! ## Fill the complement -/

lemma spun [Tracks] [PaletteAPI] [CombAPI] [CureAPI]
    [MarkAPI] [Frame.ReadingAPI] [SignalAPI] [TransitionAPI] [Pin.DeviceAPI]
    (axes) (x : Dials.X s.cmd.job) (a : A s.cmd.job)
    (hm : inputs s.cmd.job x a = s.cmd.knobs)
    (hd : Disc (cut (cap false)) s.site.p (L e.θ)
      (fun g => (Dials.mk s.cmd.kit s.cmd.device axes).eval s.cmd.job g x)
      s.site.g a) :
    s.Spun s.cmd := by
  intro q b r
  have hi : ∀ y ∈ interior keyhole, Sliced (s.site.i y) := by
    intro y hy
    rw [h.agreeI hy]; exact (h.metric y hy).1.sliced
  have he : ∀ y ∈ interior (Pin.cage e.K), Sliced (s.site.e y) := by
    intro y hy
    rw [h.agreeE hy]; exact h.east_slice y hy
  have hp := h.stereo.armed_actual
  rw [← h.period', ← h.stereo.pinned] at hp
  obtain ⟨v, dk, hv, hk, pin, det, row, red⟩ := reach hd h.period' h.top
    ((by omega : 1 + s.cmd.job.loss ≤ N s).trans h.high) hi he h.works
    (by rw [hm]; simpa [h.keyed.slip] using h.stereo.actual) hp
    (b .pin * (2 * s.cmd.device.shape s.E s.P)) q (fun l => b (.row l)) r
  rw [hm] at row
  obtain ⟨du, dv, dξ, hw⟩ := h.restore v hv
  obtain ⟨k, ko, d, r', ev⟩ := h.update hw dk
  refine ⟨_, _, _, k, hw.weave, fun l hl => (ko l hl).trans (hk l hl),
    (h.signal hw.weave.west).trans (r'.trans red), ?_, ?_, fun l hl => (ev l hl).trans (row l hl)⟩
  · exact funext fun l => (d l).trans (det l l.property)
  · intro active
    have hp := h.stereo.pinned.symm.trans active
    refine (h.pin hw hp k).trans ?_
    rw [← h.period']
    apply (div_eq_iff (mul_ne_zero two_ne_zero (h.stereo.shape_pos hp).ne')).mpr
    exact pin active

end Center
end

end Spin

open Stab.Spin

public theorem makeSpin [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [KeyAPI] [PaletteAPI]
    [CombAPI] [CureAPI] [Hb.MarkAPI] [Frame.ReadingAPI] [SignalAPI] [Hb.TransitionAPI]
    [Pin.DeviceAPI] : SpinAPI := by
  constructor
  intro e t ho hd
  obtain ⟨d, x, a, h⟩ := hd
  let j := e.job t.site.P
  let c : Cmd := ⟨j, d.kit, d.pin, Dials.inputs j x a, 0, 0⟩
  let s : Console e.θ := ⟨t, c⟩
  have hk : Keyed e t.site c := {
    job := rfl
    slip := rfl
    tilt := rfl
    inactive i hi := by
      change Dials.inputs j x a i = _
      have hi : i ∉ j.presets ∪ j.knobs := hi
      rw [Finset.mem_union, not_or] at hi
      simp [Dials.inputs, hi]
    works := h.works
    mounted := h.mounted.kit.mono
      (fun y hy => lt_trans (hy : rad (sp y) < 0.112) (by norm_num : (0.112:ℝ) < 0.130))
    centered := h.mounted.pin
    tangent := h.tangent
  }
  have hp : Palette e false s := ⟨ho, hk⟩
  have hc : Center e s :=
    ⟨hp, h.disk.reg, h.disk.isCd, hp.stereo, hp.zero, ho.story.cover⟩
  exact ⟨_, hk, hc.spun d.axes x a rfl h.disc⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.makeSpin

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
