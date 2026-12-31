module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserPolarLocalPanel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Response
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WKBTranslate
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# Scaled physical equation on the inner roll

We compute the physical equation on a roll. By using scaled Eulerian translations
we need no divisions; the resulting expression is smooth, including at b = 0. This
keeps exact contact with the frustration (eikonal term) and the actual residuals on
the log diagonal. In particular we can read the physical equation on slices of
fixed L using *inner-face accuracy*, without assumptions of accuracy in any strip.

There are two angles: θ, held fixed in defining and testing the profile equations;
and fast time T, needed in the physical columns. The exact relation is
θ = T + χ, including subleading changes of phase and including when varying.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Shop _root_.Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Stab.Laser.Columns

/-! ### Two-jet chain rule -/

variable {E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def wrap (g : Jet2 X) (h : FullJet X E) : Jet2 E :=
  ((h.1,fun i => h.2.1 (g.1.2 i)),
    fun i j => h.2.2 (g.1.2 i) (g.1.2 j) + h.2.1 (g.2 i j))

lemma j2_comp {f : X → E} {g : V 4 → X} {x : V 4}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f ∘ g) x = wrap (j2 g x) (fullJet f (g x)) := by
  have first (j : Fin 4) : pd j (f ∘ g) =ᶠ[𝓝 x]
      fun y => ((fderiv ℝ f) ∘ g) y (pd j g y) := by
    filter_upwards [hg.continuousAt.eventually (hf.eventually (by decide)),
      hg.eventually (by decide)] with _ h k
    exact pd_comp (h.differentiableAt (by decide)) (k.differentiableAt (by decide))
  refine Prod.ext (Prod.ext rfl (funext fun j => (first j).eq_of_nhds)) (funext ?_)
  intro i
  funext j
  have h := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have k := hg.differentiableAt (by decide)
  change pd i (pd j (f ∘ g)) x = _
  rw [(first j).pd_eq, pd_clm_apply (h.comp x k)
    ((hg.pd (m := 1) j (by decide)).differentiableAt (by decide)), pd_comp h k]
  rfl

lemma wrap_cd :
    ContDiff ℝ ∞ (fun q : Jet2 X × FullJet X E => wrap q.1 q.2) := by
  unfold wrap
  fun_prop

lemma pd_zoom (i : Fin 4) (f : V 4 → E) (x : V 4) (s : ℝ) :
    pd i (fun y => f (x+s • y)) = s • (fun y => pd i f (x+s • y)) := by
  funext y
  rw [pd, fderiv_comp_smul (f := fun u => f (x+u)), fderiv_comp_add_left]
  rfl

lemma j2_zoom (f : V 4 → E) (x : V 4) (s : ℝ) :
    j2 (fun y => f (x+s • y)) 0 = scaleJ s (j2 f x) := by
  unfold scaleJ j2 j1 grad hess
  simp only [pd_zoom, pd_const_smul, Pi.smul_apply, smul_zero, add_zero,
    smul_smul, pow_two]
  rfl

lemma j2_translate (f : V 4 → E) (x : V 4) :
    j2 (fun y => f (x+y)) 0 = j2 f x := by simpa [scaleJ] using j2_zoom f x 1

lemma wrap_translate (f : V 4 → X) (x : X) (j : FullJet X E) :
    wrap (j2 (fun y => x+f y) 0) j = wrap (j2 f 0) j := by
  simp only [wrap, j2, j1, grad, hess, show ∀ i, pd i (fun y => x + f y) = pd i f from fun _ =>
    funext fun _ => pd_const_add x]

@[elab_without_expected_type]
lemma cd_fix {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : X × P → E} {x p} (h : ContDiffAt ℝ ∞ f (x,p)) :
    ContDiffAt ℝ ∞ (fun y => f (y,p)) x :=
  h.comp x (contDiffAt_id.prodMk contDiffAt_const)

lemma jet_family {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {op : (X → E) → X → Y} (h : ReadsJet op) {f : P × X → E} {z}
    (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun p => op (fun y => f (p.1,y)) p.2) z :=
  h.family.cd (hf.of_le (by decide))

namespace Cove
open Stabilization

/-! ### Geometry of a wavelength zoom -/

abbrev SetUp := ℝ × ℝ × V 4
abbrev SiteT := V 4 × ℝ

/-- Wavelength, wavelength times variation label, local site. -/
def setup (b t : ℝ) (z : V 4) : SetUp := (b^4, b^4*t, sh (b^4) z)
def central (t : ℝ) : SetUp := (0,0,tx t 0)

lemma setup_zero (t z) : setup 0 t z = central (z 0) := by simp [setup, sh, central]

lemma setup_cd : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × V 4 => setup q.1.1 q.1.2 q.2) :=
  let h := contDiff_fst.fst.pow 4
  h.prodMk ((h.mul contDiff_fst.snd).prodMk (contDiff_sh.comp (h.prodMk contDiff_snd)))

/-- A local increment v (in wavelength units) advances z by
(scale • time increment, spatial increment), T by the time increment. -/
def ride (s : ℝ) (v : V 4) : SiteT :=
  (tx (s * v 0) (sp v), v 0)

lemma ride_cd :
    ContDiff ℝ ∞ (fun q : ℝ × V 4 => ride q.1 q.2) :=
  let h := (contDiff_apply ℝ ℝ (0:Fin 4)).comp contDiff_snd
  ((contDiff_fst.mul h).tx (contDiff_sp.comp contDiff_snd)).prodMk h

def diff (c : Cove) (q : SetUp) (v : V 4) : SiteT :=
  let x := c.chart q.2.2
  ride q.1 (chord c.toChart (x + q.1 • v, x) v)

lemma diff_zero (c : Cove) (q) : c.diff q 0 = 0 := by
  simp [diff, ride]

lemma diff_central (c : Cove) (t) (v) :
    c.diff (central t) v = ride 0 (fderiv ℝ c.toChart (c.chart (tx t 0)) v) := by
  simp [diff, central, chord_diag]

variable {c : Cove} {d b t : ℝ} {z : V 4}

lemma Core.diff_cd (g : c.Core) {q : SetUp} (hq : Polar.diamond c.maxT q.2.2) :
    ContDiffAt ℝ ∞ (Function.uncurry c.diff) (q,0) := by
  have hx : ContDiffAt ℝ ∞ (fun p : SetUp × V 4 => c.chart p.1.2.2) (q,0) :=
    (g.chart_cd hq).laser_comp contDiffAt_fst.snd.snd rfl
  have hs : ContDiffAt ℝ ∞ (fun p : SetUp × V 4 => p.1.1) (q,0) :=
    contDiffAt_fst.fst
  have hc := (cd_chord_diag (g.loc_cd hq)).laser_comp
    ((hx.add (hs.smul contDiffAt_snd)).prodMk hx) (by simp)
  exact ride_cd.contDiffAt.comp _ (hs.prodMk (hc.clm_apply contDiffAt_snd))

lemma Core.diff_at (g : c.Core) {q : SetUp} (hq : Polar.diamond c.maxT q.2.2) :
    ContDiffAt ℝ ∞ (c.diff q) 0 :=
  (g.diff_cd hq).comp 0 (contDiffAt_const.prodMk contDiffAt_id)

lemma diff_time (c : Cove) (q : SetUp) (v) :
    (c.diff q v).1 0 = q.1 * (c.diff q v).2 := rfl

lemma ride_sh (s : ℝ) (v) : sh s (ride s v).1 = s • v := by
  simp [ride, sh]
  exact (tx_smul _ _ _).trans (by simp)

lemma Core.diff_eq (g : c.Core) {q : SetUp} (hq : Polar.diamond c.maxT q.2.2) :
    ∀ᶠ v in 𝓝 (0 : V 4), c.chart (q.2.2 + sh q.1 (c.diff q v).1) =
      c.chart q.2.2 + q.1 • v := by
  let x := c.chart q.2.2
  have ht : Tendsto (fun v => x + q.1 • v) (𝓝 0) (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.add (continuous_id.tendsto (0 : V 4) |>.const_smul q.1)
  have hc : ∀ y ∈ segment ℝ x x, ContDiffAt ℝ 1 c.toChart y := by
    simpa using (g.loc_cd hq).of_le (show 1 ≤ (∞:ℕ∞ω) by simp)
  filter_upwards [ht.eventually (g.right_germ hq),
    (ht.prodMk_nhds tendsto_const_nhds).eventually (eventually_chord_apply_sub hc)] with v e h
  simp only [x, add_sub_cancel_left, map_smul, g.left_inv hq] at h
  rw [diff, ride_sh, h, add_sub_cancel]
  exact e

/-! ### The smooth operator -/

abbrev FilmJet := FullJet SiteT (Ten ℝ)

/-- Scaled residual, given the jet measured along wavelength increments. -/
def spark (c : Cove) (f : MeanFn) (q : SetUp) (j : Jet2 (Ten ℝ)) : Ten ℝ :=
  (Reduced.qform.form q.1).resid (c.param (c.chart q.2.2), j) -
    (q.1^2 * q.2.1) • f (c.chart q.2.2)

/-- Use only the setup and the second jet on (z,T). -/
def engine (c : Cove) (f : MeanFn) (w : SetUp × FilmJet) : Ten ℝ :=
  c.spark f w.1 (wrap (j2 (c.diff w.1) 0) w.2)

/-- Evaluate the equation on a field. -/
def fire (c : Cove) (f : MeanFn) (q : SetUp) (U : SiteT → Ten ℝ) (y : SiteT) :=
  c.engine f (q, fullJet U y)

variable {f : MeanFn}

/-- Smooth-enough forcing (qualitative). -/
def Oil (c : Cove) (d : ℝ) (f : MeanFn) :=
  ∀ z, Polar.diamond d z → ContDiffAt ℝ ∞ (f ∘ c.chart) z

lemma Shell.spark_cd (g : c.Shell d) (hf : c.Oil d f) {q : SetUp}
    (hq : Polar.diamond d q.2.2) {j : Jet2 (Ten ℝ)} (hj : Reduced.Good j.1.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (c.spark f)) (q,j) := by
  have a := (g.core.param_cd (g.zone hq)).comp _ (g.core.chart_cd (g.dia hq))
  have hx : ContDiffAt ℝ ∞ (fun w => w.1.2.2) (q,j) := contDiffAt_fst.snd.snd
  have hs : ContDiffAt ℝ ∞ (fun w => w.1.1) (q,j) := contDiffAt_fst.fst
  have hp := QForm.Smooth.resid (F := Reduced.qform)
    (by exact Reduced.qform_smooth hj) hs ((a.laser_comp hx rfl).prodMk contDiffAt_snd)
  exact hp.sub (((hs.pow 2).mul contDiffAt_fst.snd.fst).smul ((hf _ hq).laser_comp hx rfl))

lemma Shell.engine_cd (g : c.Shell d) (hf : c.Oil d f) {q : SetUp}
    (hq : Polar.diamond d q.2.2) {j : FilmJet} (hj : Reduced.Good j.1) :
    ContDiffAt ℝ ∞ (c.engine f) (q,j) := by
  have hd : ContDiffAt ℝ ∞ (fun w => j2 (c.diff w.1) 0) (q,j) :=
    (jet_family reads_j2 (g.core.diff_cd (g.dia hq))).laser_comp
      (contDiffAt_fst.prodMk contDiffAt_const) rfl
  have hx := contDiffAt_fst.prodMk (wrap_cd.contDiffAt.comp (q,j) (hd.prodMk contDiffAt_snd))
  exact (g.spark_cd hf hq (by exact hj)).comp (q,j) hx

lemma Core.fire_eq (g : c.Core) {q : SetUp} (hq : Polar.diamond c.maxT q.2.2)
    {U : SiteT → Ten ℝ} {y} (hu : ContDiffAt ℝ 2 U y) :
    c.fire f q U y = c.spark f q (j2 (fun v => U (y + c.diff q v)) 0) := by
  refine congrArg (c.spark f q) ?_
  rw [← wrap_translate _ y]
  have hd := (g.diff_at hq).of_le (show 2 ≤ (∞:ℕ∞ω) by decide)
  simpa only [Function.comp_def, diff_zero, add_zero] using
    (j2_comp (f := U) (by simpa [diff_zero]) ((contDiffAt_const (c := y)).add hd)).symm

section

variable (c) (f) {P : Type}

/-- Scaled measurement of branch-phase derivative via wavelength increment. -/
def scan (r : Roll P) (i : Half) (q : SetUp) (p : P) (z v : V 4) : ℝ :=
  (c.diff q v).2 + r.o i (p, z + (c.diff q v).1)

def ringTest (r : Roll P) (i : Half) (q : SetUp) (p : P) (z : V 4) : ℝ :=
  symb (Reduced.psym (r.M (p,z))) (grad (c.scan r i q p z) 0)

def burst (r : Roll P) (q : SetUp) (p : P) (z : V 4) (T : ℝ) : Ten ℝ :=
  c.fire f q (fun y => r.U (p,y)) (z,T)

def sharp (r : Roll P) (q : SetUp) (p : P) (z : V 4) (θ : ℝ) : Ten ℝ :=
  c.burst f r q p z (θ - r.χ (p,z))

def veil (z : V 4) : ℝ := mask (ratio 1 z) (sp z)

def Roll.twice (r : Roll P) (p : P) (z : V 4) (θ : ℝ) : Ten ℝ :=
  deriv (deriv (fun a => r.A (p,z,a))) θ

/-- Sharp plus deleted eikonal term; i is chosen correctly if veil is nonzero. -/
def muted (r : Roll P) (i : Half) (q : SetUp) (p : P) (z : V 4) (θ : ℝ) : Ten ℝ :=
  c.sharp f r q p z θ + c.ringTest r i q p z • veil z • r.twice p z θ

end

variable {m : ℕ}

lemma central_dia (hz : slab d z) : Polar.diamond d (central (z 0)).2.2 := by
  simpa [central, sh] using diamond_sh_zero.mpr hz

lemma Shell.frozen_good (g : c.Shell d) (hz : slab d z) : Reduced.Good (c.frozen (z 0)) :=
  g.core.base_good (g.zone (central_dia hz))

lemma Free.twice_z {r : Roll X} (h : c.Free d m r) z θ : r.twice 0 z θ = 0 := by
  simp [Roll.twice, h.Az]

lemma Free.twice_cd {r : Roll X} (h : c.Free d m r) (hz : slab d z) (θ) :
    ContDiffAt ℝ ∞ (fun p => r.twice p z θ) 0 := by
  have ha := (h.As hz θ).laser_comp
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)) (x := (0,θ)) rfl
  have h₂ := (cd_part ((cd_part ha).clm_apply (contDiffAt_const (c := 1)))).clm_apply
    (contDiffAt_const (c := 1))
  exact h₂.laser_comp (contDiffAt_id.prodMk contDiffAt_const) rfl

namespace Free

variable {r : Roll X} {Q : X → SetUp} (h : c.Free d m r)
  (g : c.Shell d) (hf : c.Oil d f) (hz : slab d z)
  (hQ : ContDiffAt ℝ ∞ Q 0) (qz : Q 0 = central (z 0))
include h g hz hQ qz

lemma scan_cd (i) : ContDiffAt ℝ ∞ (fun w : X × V 4 =>
    c.scan r i (Q w.1) w.1 z w.2) (0,0) := by
  have hd : ContDiffAt ℝ ∞ (fun w => c.diff (Q w.1) w.2) (0,0) :=
    (g.core.diff_cd (g.dia (central_dia hz))).laser_comp
      ((hQ.comp (0,0) contDiffAt_fst).prodMk contDiffAt_snd) (by simp [qz])
  exact hd.snd.add ((h.os hz i).laser_comp
    (contDiffAt_fst.prodMk ((contDiffAt_const (c := z)).add hd.fst)) (by simp [diff_zero]))

lemma ringTest_cd (i) : ContDiffAt ℝ ∞ (fun p => c.ringTest r i (Q p) p z) 0 := by
  have hj := jet_family reads_j2 (h.scan_cd g hz hQ qz i)
  have hm := (h.Ms hz).laser_comp (contDiffAt_id.prodMk contDiffAt_const) rfl
  have ho := Reduced.psym_cd hm (by simpa [h.Mz] using g.frozen_good hz)
  have done := cd_symb ho (hj.fst.snd.laser_comp (contDiffAt_id.prodMk contDiffAt_const) rfl)
  exact done

include hf

lemma burst_cd (T : ℝ) : ContDiffAt ℝ ∞
    (fun w => c.burst f r (Q w.1) w.1 z w.2) (0,T) := by
  have hj := (jet_family ReadsJet.fullJet (h.Us hz T)).laser_comp
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)) (x := (0,T)) rfl
  have good : Reduced.Good (r.U (0,z,T)) := by rw [h.Uz]; exact g.frozen_good hz
  have q : Polar.diamond d (Q 0).2.2 := qz.symm ▸ central_dia hz
  have hw := (hQ.comp (0,T) contDiffAt_fst).prodMk hj
  exact (g.engine_cd hf q (by exact good)).comp (0,T) hw

lemma sharp_cd (θ : ℝ) : ContDiffAt ℝ ∞
    (fun w => c.sharp f r (Q w.1) w.1 z w.2) (0,θ) := by
  have hc := (h.χs hz).laser_comp (contDiffAt_fst.prodMk contDiffAt_const) (x := (0,θ)) rfl
  have done := (h.burst_cd g hf hz hQ qz _).laser_comp
    (contDiffAt_fst.prodMk (contDiffAt_snd.sub hc)) rfl
  exact done

lemma sharp_fixed (θ : ℝ) : ContDiffAt ℝ ∞
    (fun p => c.sharp f r (Q p) p z θ) 0 :=
  cd_fix (h.sharp_cd g hf hz hQ qz θ)

lemma muted_cd (i θ) : ContDiffAt ℝ ∞
    (fun p => c.muted f r i (Q p) p z θ) 0 :=
  (h.sharp_fixed g hf hz hQ qz θ).add
    ((h.ringTest_cd g hz hQ qz i).smul ((h.twice_cd hz θ).const_smul (veil z)))

end Free

/-! ### Identification at nonzero wavelength -/

section

variable {P : Type} {r : Roll P} {p : P} {u : State}

lemma Shows.message (h : c.Shows r p b u z) (hb : b ≠ 0)
    (hl : c.toChart (c.chart (sh (b^4) z)) = sh (b^4) z) (T : ℝ) :
    r.U (p,z,T) =
      let x := c.chart (sh (b^4) z)
      c.media u x + b^4 • c.wave u (x, T + (c.phase b u x - z 0)/b^4) := by
  rw [Roll.U, h.mean, h.wave]
  simp [h.full hb hl, Cove.wave, hl, mul_div_cancel_left₀ _ (pow_ne_zero 4 hb)]

/-- Agreement in a germ at nonzero wavelength, with necessary smoothness. -/
structure Loaded (c : Cove) (r : Roll P) (p : P) (b : ℝ) (u : State) (z : V 4) : Prop where
  core : c.Core
  ne : b ≠ 0
  dia : Polar.diamond c.maxT (sh (b^4) z)
  smooth : c.Smooth b (sh (b^4) z) u
  shows : ∀ᶠ y in 𝓝 z, c.Shows r p b u y

namespace Loaded

variable (h : c.Loaded r p b u z)
include h

lemma fourth : b^4 ≠ 0 := pow_ne_zero _ h.ne
lemma here : c.Shows r p b u z := h.shows.self_of_nhds
lemma left : c.toChart (c.chart (sh (b^4) z)) = sh (b^4) z := h.core.left_inv h.dia
lemma around : ∀ᶠ y in 𝓝 z, c.Shows r p b u y ∧ c.toChart (c.chart (sh (b^4) y)) = sh (b^4) y :=
  h.shows.and <| (continuous_sh.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
    (h.core.left_germ h.dia)

lemma message_cd (T : ℝ) : ContDiffAt ℝ ∞ (fun y => r.U (p,y)) (z,T) := by
  let x (y : SiteT) := c.chart (sh (b^4) y.1)
  have cx : ContDiffAt ℝ ∞ x (z,T) :=
    (h.core.chart_cd h.dia).laser_comp
      (contDiff_sh.contDiffAt.comp (z,T) ((contDiffAt_const (c := b^4)).prodMk contDiffAt_fst)) rfl
  have cm := (h.smooth.mean h.core h.dia).laser_comp cx rfl
  have cp := (h.smooth.phase h.core h.dia h.ne).laser_comp cx rfl
  have ct := (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.comp (z,T) contDiffAt_fst
    (n := ∞)
  have cq := cx.prodMk (contDiffAt_snd.add ((cp.sub ct).div_const (b^4)))
  have cw := (h.smooth.wave _).laser_comp cq rfl
  refine (cm.add (cw.const_smul (b^4))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually h.around] with y hy
  exact hy.1.message h.ne hy.2 _

/-- At small displacements the site of the roll agrees with that of the physical field.
The drift of T tracks exactly the change in local coordinate time. -/
lemma move (t : ℝ) : ∀ᶠ v in 𝓝 (0 : V 4),
    let d := c.diff (setup b t z) v
    let y := z + d.1
    c.Shows r p b u y ∧
      c.toChart (c.chart (sh (b^4) y)) = sh (b^4) y ∧
      c.chart (sh (b^4) y) = c.chart (sh (b^4) z) + b^4 • v ∧
      y 0 = z 0 + b^4 * d.2 := by
  let q := setup b t z
  have ht := ((h.core.diff_at (q := q) h.dia).fst.continuousAt.tendsto.const_add z)
  rw [diff_zero, Prod.fst_zero, add_zero] at ht
  filter_upwards [ht.eventually h.around, h.core.diff_eq (q := q) h.dia] with v a e
  exact ⟨a.1,a.2,by rw [sh_add]; exact e, congrArg (z 0 + ·) (diff_time c q v)⟩

lemma scan_grad (i t) :
    grad (c.scan r i (setup b t z) p z) 0 =
      grad (c.branch b u i) (c.chart (sh (b^4) z)) := by
  let x := c.chart (sh (b^4) z)
  have he : (fun v => c.branch b u i (x + b^4 • v)) =ᶠ[𝓝 0]
      fun v => z 0 + b^4 • c.scan r i (setup b t z) p z v := by
    filter_upwards [h.move t] with v hy
    dsimp [x]
    rw [← hy.2.2.1, branch, hy.2.1, ← hy.1.phase, sh_time, hy.2.2.2]
    simp only [scan, mul_add, add_assoc]
  funext j
  apply smul_right_injective ℝ h.fourth
  change b^4 • pd j (c.scan r i _ p z) 0 = b^4 • pd j (c.branch b u i) x
  rw [← pd_const_smul, ← pd_const_add (z 0)]
  simp only [Pi.smul_apply]
  rw [← he.pd_eq, pd_zoom]
  simp

lemma ringTest_eq (i t) :
    c.ringTest r i (setup b t z) p z = c.eik b u i (sh (b^4) z) := by
  rw [ringTest, h.scan_grad, h.here.mean]
  rfl

/-- Physical realization with prescribed value of the sharp angle here. -/
def tuned (c : Cove) (x : V 4) (b : ℝ) (u : State) (θ : ℝ) :=
  c.media u + b^4 • (c.wave u ∘ turnTo (c.phase b u) (b^4) x θ)

lemma move_wave (θ t) :
    (fun v => r.U (p,(z,θ-r.χ (p,z)) + c.diff (setup b t z) v)) =ᶠ[𝓝 0]
      (fun v => let x := c.chart (sh (b^4) z); tuned c x b u θ (x + b^4 • v)) := by
  filter_upwards [h.move t] with v hy
  dsimp only [tuned, Pi.add_apply, Pi.smul_apply, Function.comp_apply, turnTo]
  let d := c.diff (setup b t z) v
  refine (hy.1.message h.ne hy.2.1 (θ-r.χ (p,z)+d.2)).trans ?_
  simp only [hy.2.2.1, hy.2.2.2, h.here.full h.ne h.left]
  refine congrArg (_ + ·) (congrArg (_ • ·)
    (congrArg (c.wave u) (congrArg (Prod.mk _) ?_)))
  dsimp only [d]
  field_simp [h.ne]; ring

lemma sharp_eq [Reduced.ReducedAPI] (θ t) :
    c.sharp f r (setup b t z) p z θ =
      let x := c.chart (sh (b^4) z)
      b^8 • (Reduced.form.resid (c.param x,
          beatFull (b^4) (j2 (c.media u) x) (jCov (c.phase b u) x)
            (jFast (c.wave u) (x,θ))) -
        t • b^4 • f x) := by
  have eq := j2_congr (h.move_wave θ t)
  dsimp only at eq ⊢
  rw [sharp, burst, h.core.fire_eq h.dia ((h.message_cd _).of_le (by decide)),
    spark, eq, j2_zoom]
  have scale y j : (Reduced.qform.form (b^4)).resid (y, scaleJ (b^4) j) =
      (b^4)^2 • Reduced.form.resid (y,j) := by
    rw [← Reduced.qform_one]
    simpa only [mul_one] using Reduced.qform.scale_resid (b^4) 1 y j
  dsimp only [setup]
  rw [scale, tuned, jet_modulated_turn h.fourth
      ((h.smooth.mean h.core h.dia).of_le (by decide))
      ((h.smooth.phase h.core h.dia h.ne).of_le (by decide))
      ((h.smooth.wave θ).of_le (by decide)),
    smul_sub, smul_smul t, smul_smul, mul_comm t, ← pow_mul]

lemma twice_eq (θ) : r.twice p z θ =
    b^4 • (jFast (c.wave u) (c.chart (sh (b^4) z),θ)).2.2 := by
  have e t : r.A (p,z,t) = b^4 • c.wave u (c.chart (sh (b^4) z),t) := by
    rw [h.here.wave, wave, h.left]
  rw [Roll.twice, funext e]
  exact Pier.theta_deriv₂ h.smooth.wave _ _

end Loaded
end

def Chosen (z : V 4) (i : Half) := veil z ≠ 0 → 1/4 < aim i (sp z)

lemma exists_chosen (z) : ∃ i, Chosen z i := by
  by_cases h : veil z = 0
  · exact ⟨.out, fun n => (n h).elim⟩
  · exact (of_mask h).2.imp fun _ a _ => a

lemma Shell.fringeZone_of_veil (g : c.Shell d) (hz : slab d z) (hv : veil z ≠ 0) :
    fringeZone d z :=
  ⟨hz, (by simpa [ratio] using (of_mask hv).1 :
    (kap 1 z)⁻¹ < 1/3).trans (by unfold Shop.guard; linarith [g.pos])⟩

lemma Loaded.muted_eq [Reduced.ReducedAPI] {P : Type} {r : Roll P} {p} {u : State} {i : Half}
    (h : c.Loaded r p b u z) (hi : Chosen z i) (θ t) :
    c.muted f r i (setup b t z) p z θ = b^8 •
      (c.defect b u (sh (b^4) z,θ) - t • b^4 • f (c.chart (sh (b^4) z))) := by
  let y := sh (b^4) z
  let x := c.chart y
  have hp := pow_four_pos h.ne
  have e : frac b y = ratio 1 z := frac_sh hp (mul_one _) z
  have a : mask (frac b y) (sp y) = veil z := by rw [e, sp_sh, mask_smul hp]; rfl
  have key : c.eik b u i y * (veil z * b^4) = b^8 *
      (veil z * (b^4)⁻¹ *
        symb (Reduced.psym (c.media u x)) (jCov (c.phase b u) x).1) := by
    by_cases hv : veil z = 0
    · simp [hv]
    have hg : frac b y < 7/10 := e.trans_lt ((of_mask hv).1.trans (by norm_num))
    have ha : 1/4 < aim i (sp y) := by rw [sp_sh, aim_smul hp]; exact hi hv
    rw [jCov_congr (h.core.phase_branch h.dia h.ne hg ha u)]
    change _ = _ * (_ * c.eik b u i y)
    field_simp [h.ne]
  rw [muted, h.sharp_eq, h.ringTest_eq, h.twice_eq]
  dsimp only [defect]
  rw [a, add_sub_right_comm, smul_add, smul_smul (veil z), smul_smul (c.eik b u i y), key,
    mul_smul]

/-! ### Equation columns -/

abbrev duo := ℝ × ℝ

section
variable (c f) (r : Roll duo)

/-- Roll's scaled full equation. -/
def loud (w : duo × SiteT) :=
  c.burst f r (setup w.1.1 w.1.2 w.2.1) w.1 w.2.1 w.2.2

/-- Full equation at fixed θ. -/
def horn (z : V 4) (w : duo × ℝ) :=
  c.sharp f r (setup w.1.1 w.1.2 z) w.1 z w.2

def forkSong (i : Half) (z : V 4) (p : duo) :=
  c.ringTest r i (setup p.1 p.2 z) p z

def mutedSong (i : Half) (z : V 4) (θ : ℝ) (p : duo) :=
  c.muted f r i (setup p.1 p.2 z) p z θ

/-- Actual profile residuals. -/
abbrev reaction (H D : Story) (j : Bool) : ℝ → Res :=
  lane j (c.residual H) (c.dResidual f H D)

end

structure ShowTime (c : Cove) (d : ℝ) (m : ℕ) (f : MeanFn) (H D : Story)
    {k : ℕ} (r : Roll (Panel k)) : Prop extends Lifted c d m H D r where
  room : c.Shell d
  oil : c.Oil d f
  softH : c.Soft d H
  softD : c.Soft d D

lemma Oil.zero : c.Oil d 0 := fun _ _ => contDiffAt_const

lemma setup_plane (z) :
    ContDiffAt ℝ ∞ (fun p : duo => setup p.1 p.2 z) 0 :=
  cd_fix (setup_cd.contDiffAt (x := (0,z)))

private lemma setup_panel {k : ℕ} (z) :
    ContDiffAt ℝ ∞ (fun p : Panel k => setup p.1 p.2.1 z) 0 :=
  ((setup_plane z).laser_comp (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    (x := (0:Panel k)) rfl : _)

private lemma see_deriv {u v : ℝ → E} {F : E} {s : ℝ}
    (hs : s ≠ 0) (hu : DifferentiableAt ℝ u 0)
    (h : ∀ t : ℝ, u t = s • (v t - t • F)) :
    deriv u 0 = s • (deriv v 0 - F) := by
  have e : v = fun t => s⁻¹ • u t + t • F :=
    funext fun t => by rw [h, inv_smul_smul₀ hs, sub_add_cancel]
  change v = s⁻¹ • u + (fun t => t • F) at e
  rw [e, ((hu.hasDerivAt.const_smul s⁻¹).add ((hasDerivAt_id' (0:ℝ)).smul_const F)).deriv,
    one_smul, add_sub_cancel_right, smul_inv_smul₀ hs]

namespace ShowTime

variable {k : ℕ} {H D : Story} {r : Roll (Panel k)} (h : c.ShowTime d m f H D r)
  (hz : slab d z)
include h hz

lemma loaded : ∀ᶠ b in 𝓝[≠] (0:ℝ), ∀ t : ℝ,
    c.Loaded r (slash k b t) b (H b + t • D b) z := by
  filter_upwards [h.shows, self_mem_nhdsWithin, h.softH .int z hz, h.softD .int z hz,
    hz.eventually_inner.filter_mono nhdsWithin_le_nhds] with b hs hb hh hd a t
  refine ⟨h.room.core, hb, h.room.dia a, hh.add (hd.smul t), ?_⟩
  filter_upwards [(continuous_sh.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
    a.eventually] with y hy using hs y hy t

lemma eik (j : Bool) (i : Half) :
    Expands (fun b => (c.reaction f H D j b).1 i (sh (b^4) z))
      (fun n L => jetCol n (c.forkSong (r.slice L) i z) j) := by
  refine (expands_panel
    (h.toFree.ringTest_cd h.room hz (setup_panel z) (setup_zero ..) i) j).congr ?_
  filter_upwards [h.loaded hz] with b hb
  change see j (fun t => c.ringTest r i (setup b t z) (slash k b t) z) = _
  rw [funext (fun t => (hb t).ringTest_eq i t)]
  cases j
  · simp only [see, Bool.false_eq_true, ↓reduceIte, zero_smul, add_zero]
    rfl
  · rfl

variable [Reduced.ReducedAPI]

lemma wave (j : Bool) {i : Half} (hi : Chosen z i) (θ) :
    Expands (fun b => Face.int.sample z θ b (c.reaction f H D j b))
      (fun n L => jetCol n (c.mutedSong f (r.slice L) i z θ) j) := by
  have cd := h.toFree.muted_cd h.room h.oil hz (setup_panel z) (setup_zero ..) i θ
  refine (expands_panel cd j).congr ?_
  filter_upwards [h.loaded hz, (slash_weak k).tendsto.eventually
    ((cd.of_le (show 1 ≤ (∞:ℕ∞ω) by decide)).eventually (by decide))]
    with b hb hd
  change see j (fun t => c.muted f r i (setup b t z) (slash k b t) z θ) = _
  cases j
  · simp only [see, Bool.false_eq_true, ↓reduceIte, (hb 0).muted_eq hi,
      zero_smul, add_zero, sub_zero]
    rfl
  · have du := (hd.differentiableAt (by decide)).comp 0
      ((slash_cd k b).differentiable (by decide) _)
    exact see_deriv (pow_ne_zero 8 (hb 0).ne) du
      (v := fun t => c.defect b (H b + t • D b) (sh (b^4) z,θ))
      (F := b^4 • f (c.chart (sh (b^4) z))) (fun t => (hb t).muted_eq hi θ t)

omit hz

lemma safe (j : Bool) : At d .int 0 (c.reaction f H D j) where
  eik i _ hz := (h.eik hz.site j i).leading.weak
  wave z θ hz := let ⟨_,hi⟩ := exists_chosen z; (h.wave hz j hi θ).leading.weak

variable {j : Bool} {n : ℕ}
include hz

private lemma horn_trace (hs : At d .int n (c.reaction f H D j))
    (hb : j = true → At d .int (n+1) (c.reaction f H D false)) (θ) :
    Trace n (fun b => Face.int.sample z θ b (c.reaction f H D j b))
      (fun L => column (c.horn f (r.slice L) z) j n θ) := by
  obtain ⟨i,hi⟩ := exists_chosen z
  refine ((h.wave hz j hi θ).trace (hs.wave z θ hz)).congr' (fun _ => rfl) ?_
  intro L
  let s := r.slice L
  let a := c.forkSong s i z
  let v p := veil z • s.twice p z θ
  let u p := c.horn f s z (p,θ)
  have e := h.toFree.slice L
  have ha : ContDiffAt ℝ ∞ a 0 :=
    e.ringTest_cd h.room hz (setup_plane z) (setup_zero ..) i
  have hv : ContDiffAt ℝ ∞ v 0 := (e.twice_cd hz θ).const_smul _
  have hu : ContDiffAt ℝ ∞ u 0 :=
    e.sharp_fixed h.room h.oil hz (setup_plane z) (setup_zero ..) θ
  change jetCol n (fun p => u p + a p • v p) j = jetCol n u j
  by_cases hz' : veil z = 0
  · simp [v,hz']
  refine (jetCol_add hu (ha.smul hv)).trans ((add_eq_left).mpr ?_)
  have hr := h.room.fringeZone_of_veil hz hz'
  refine (jetCol_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) ha hv).trans ?_
  refine Finset.sum_eq_zero fun ⟨l,k'⟩ ls => ?_
  have ls' : l + k' = n := Finset.mem_antidiagonal.mp ls
  have van : jetCol l a j • jetCol k' v false = 0 := by
    rcases k' with _|k'
    · simp [jetCol_zero, v, s, e.twice_z]
    · have t : jetCol l a j = 0 :=
        (h.eik hz j i).low ((hs.eik i z hr).mono (by omega)) L
      rw [t, zero_smul]
  cases j
  · exact van
  · have t : jetCol l a false = 0 :=
      (h.eik hz false i).low (((hb rfl).eik i z hr).mono (by omega)) L
    change jetCol l a true • jetCol k' v false + jetCol l a false • jetCol k' v true = 0
    rw [van, t, zero_smul, add_zero]

/-- Reading the first not-yet-corrected column on the physical roll. For a variation,
the background should be accurate one order further (through the requested column). -/
lemma full_trace (hs : At d .int n (c.reaction f H D j))
    (hb : j = true → At d .int (n+1) (c.reaction f H D false)) (T : ℝ) :
    Trace n (fun b => Face.int.sample z (T+innerPhase (sp z)) b (c.reaction f H D j b))
      (fun L => column (c.loud f (r.slice L)) j n (z,T)) := by
  refine (h.horn_trace hz hs hb _).congr' (fun _ => rfl) (fun L => ?_)
  let s := r.slice L
  have e : c.Free d m s := h.toFree.slice L
  let op := c.horn f s z
  have low (j' : Bool) (l : ℕ) (le : j' ≤ j) (lt : l + j'.toNat < n + j.toNat)
      (θ) : column op j' l θ = 0 := by
    have weak : At d .int (l+1) (c.reaction f H D j') := by
      rcases le.eq_or_lt with eq|ne
      · subst j'
        exact hs.down (by omega)
      · cases j' <;> cases j <;> try contradiction
        simp at lt
        exact (hb rfl).down (by omega)
    have bg (eq : j' = true) : At d .int (l+1) (c.reaction f H D false) := by
      subst j'
      cases j
      · contradiction
      exact (hb rfl).down (by omega)
    exact congrFun ((h.horn_trace hz (weak.down (Nat.le_succ l)) bg θ).eq_zero_iff.mpr
      (weak.wave z θ hz)) L
  have hop θ : ContDiffAt ℝ ∞ op (0,θ) :=
    e.sharp_cd h.room h.oil hz (setup_plane z) (setup_zero ..) θ
  change column op j n (T+innerPhase (sp z)) = jetCol n (fun p => c.loud f s (p,z,T)) j
  rw [← e.χz z, ← moving hop ((contDiffAt_const (c := T)).add (cd_fix (e.χs hz))) low]
  simp [op, horn, sharp, loud]

lemma full_zero (hs : At d .int (n+1) (c.reaction f H D j))
    (hb : j = true → At d .int (n+1) (c.reaction f H D false)) (T L : ℝ) :
    column (c.loud f (r.slice L)) j n (z,T) = 0 :=
  congrFun ((h.full_trace hz (hs.down (Nat.le_succ n)) hb T).eq_zero_iff.mpr
    (hs.wave _ _ hz)) L

end ShowTime

end Cove

namespace Pier

open Cove (Roll)
variable {c : Pier} {d : ℝ}

lemma Force.oil {f : Hy MeanFn} (h : c.Force d f) : Ev (c.c.Oil d f) :=
  ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).sm_if trivial

lemma showTime {H D : Hy Story} {f : Hy MeanFn} (g : c.Hall d)
    (hH : c.Reg d (lower 1 H)) (hD : c.Reg d D) (hf : Ev (c.c.Oil d f)) :
    ∃ m : ℕ, Ev (∃ k, ∃ r : Roll (Panel k), c.c.ShowTime d m f H D r) := by
  obtain ⟨m,p⟩ := lifted g hH hD
  refine ⟨m, ?_⟩
  filter_upwards [g.shell, p,hf,hH.unweight.soft g,hD.soft g] with _ g ⟨k,r,h⟩ f hh hd
  exact ⟨k,r,h,g,f,hh,hd⟩

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
