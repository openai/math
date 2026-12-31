module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.RaysChart

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Single-patch polar geometry

A `Cove` abstracts the local geometry of a node neighborhood, a `Pier`
the corresponding family in nonstandard analysis with smoothly bounded
coefficients. It is common to the two through-focus constructions. Compared
to a whole fleet (`Ray.Core`) it strips away exterior apertures, and
asks directly for the local cone chart properties rather than asking how
the chart is made from a physical metric or a shooting map.

This file also gives the forgetful map for a fixed fleet. Many definitions
parallel their fleet counterparts to ensure definitional equality there.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
namespace Polar.Reef
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

open SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg GlobalK SmoothBranching.Ultra _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Stab.Port SmoothBranching.Bichar

/-- The chart maps local `z` to Eulerian `x`; `clock` is its time
change and `center` the axis in Eulerian coordinates. Metric (`g`),
background (`base`) and parameters (`param`) are all Eulerian. -/
structure Cove where
  L : ℝ
  base : MeanFn
  param : V 4 → Reduced.Param
  g : Met
  chart : V 4 → V 4
  toChart : V 4 → V 4
  center : ℝ → V 4
  clock : ℝ → ℝ
  cone : Fan

def RangeOf (L d : ℝ) : Prop :=
  8 * L ≤ d ∧ d < 15 * L

namespace Cove

variable (f : Cove)

def maxT : ℝ := 16 * f.L

def diamond (T : ℝ) := f.chart '' dia T

def spokes : Set Pnt :=
  {q | |q.t| < 16 * f.L ∧ |q.r| < 8 * f.L ∧ q.u ≠ 0}

def Range (d : ℝ) := RangeOf f.L d

def image (p : Pnt) : V 4 := f.chart p.point

def ℓ (p : Pnt) : V 4 := -((f.g (f.image p))⁻¹ *ᵥ f.cone.k p)

def origin (s : Half) (z : V 4) : SkyPt :=
  let p := f.cone.launch (signed s z)
  (p.t, p.u)

def φ (s : Half) (x : V 4) : ℝ := (f.origin s (f.toChart x)).1

def state (x : V 4) : Reduced.Param × Jet2 (Ten ℝ) :=
  (f.param x, j2 f.base x)

def lc (x : V 4) : LC SymIx ℝ :=
  Reduced.form.lin (f.state x)

def psScale (x : V 4) := (-(f.g x)⁻¹ 0 0)⁻¹

def mean (g : MeanFn) (x : V 4) : Ten ℝ :=
  (f.lc x).resid (j2 g x)

def D (φ ψ : PhaseFn) (x : V 4) : ℝ :=
  -((f.lc x).vec (grad φ x) ⬝ᵥ grad ψ x)

def h (φ : PhaseFn) (g : MeanFn) (x : V 4) : ℝ :=
  symb (fderiv ℝ Reduced.psym (f.base x) (g x)) (grad φ x)

def W (φ : PhaseFn) (B : WaveFn) (z : V 4 × ℝ) : Ten ℝ :=
  (f.lc z.1).transport (jCov φ z.1) (jFast B z).2.1

def waveE : WaveFn →ₗ[ℝ] WaveFn where
  toFun w z := w (f.toChart z.1, z.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phaseE : PhaseFn →ₗ[ℝ] PhaseFn where
  toFun ψ x := ψ (f.toChart x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def waveOp (s : Half) (w : WaveFn) (z : V 4) (θ : ℝ) : Ten ℝ :=
  f.W (f.φ s) (f.waveE w) (f.chart z, θ)

def phaseOp (s : Half) (ψ : PhaseFn) (z : V 4) : ℝ :=
  f.D (f.φ s) (f.phaseE ψ) (f.chart z)

/-- The local part of `Ray.Fleet.FanOK`; no physical shooting or lanes. -/
structure FanOK : Prop where
  route_cd {q} (h : q ∈ f.spokes) : ContDiffAt ℝ ∞ f.cone.route q
  route_normal {q} (h : q ∈ f.spokes) : f.cone.route q.normal = f.cone.route q
  route_face {q} (h : q ∈ f.spokes) : q.r = 0 → f.cone.route q = q.normal
  route_r {q} (h : q ∈ f.spokes) : (f.cone.route q).r = q.r
  route_u {q} (h : q ∈ f.spokes) : rad (f.cone.route q).u = 1
  route_speed {q} (h : q ∈ f.spokes) :
    deriv (fun r => (f.cone.route (q.t, r, q.u)).t) q.r ∈ Ioo 0.95 1.05
  launch_cd {p} (h : p ∈ Fleet.polar f.maxT) : ContDiffAt ℝ ∞ f.cone.launch p
  launch_normal {p} (h : p ∈ Fleet.polar f.maxT) : f.cone.launch p.normal = f.cone.launch p
  launch_face {p} (h : p ∈ Fleet.polar f.maxT) : p.r = 0 → f.cone.launch p = p.normal
  launch_r {p} (h : p ∈ Fleet.polar f.maxT) : (f.cone.launch p).r = p.r
  launch_u {p} (h : p ∈ Fleet.polar f.maxT) : rad (f.cone.launch p).u = 1
  dir_close {p} (h : p ∈ Fleet.polar f.maxT) : rad ((f.cone.launch p).u - dir p.u) < 0.01
  launch_mem {p} (h : p ∈ Fleet.polar f.maxT) : f.cone.launch p ∈ f.spokes
  route_launch {p} (h : p ∈ Fleet.polar f.maxT) : f.cone.route (f.cone.launch p) = p.normal
  launch_route {q} (h : q ∈ f.spokes) (hp : f.cone.route q ∈ Fleet.polar f.maxT) :
    f.cone.launch (f.cone.route q) = q.normal
  inward {T q} (h : q ∈ f.spokes) (hp : f.cone.route q ∈ Fleet.polar T)
      {r} (hr : r ∈ uIcc 0 q.r) :
    f.cone.route (q.t, r, q.u) ∈ Fleet.polar T

  k_cd {p} (h : p ∈ Fleet.polar f.maxT) : ContDiffAt ℝ ∞ f.cone.k p
  hes_cd {p} (h : p ∈ Fleet.polar f.maxT) : ContDiffAt ℝ ∞ f.cone.hes p
  factor_cd {p} (h : p ∈ Fleet.polar f.maxT) : ContDiffAt ℝ ∞ f.cone.factor p
  phaseRem_cd {p} (h : p ∈ Fleet.polar f.maxT) : ContDiffAt ℝ ∞ f.cone.phaseRem p
  boxRem_cd {p} (h : p ∈ Fleet.polar f.maxT) : ContDiffAt ℝ ∞ f.cone.boxRem p
  k_normal {p} (h : p ∈ Fleet.polar f.maxT) : f.cone.k p.normal = f.cone.k p
  hes_normal {p} (h : p ∈ Fleet.polar f.maxT) : f.cone.hes p.normal = f.cone.hes p
  factor_normal {p} (h : p ∈ Fleet.polar f.maxT) : f.cone.factor p.normal = f.cone.factor p
  phaseRem_normal {p} (h : p ∈ Fleet.polar f.maxT) : f.cone.phaseRem p.normal = f.cone.phaseRem p
  boxRem_normal {p} (h : p ∈ Fleet.polar f.maxT) : f.cone.boxRem p.normal = f.cone.boxRem p
  factor_pos {p} (h : p ∈ Fleet.polar f.maxT) : 0 < f.cone.factor p
  factor_face {p} (h : p ∈ Fleet.polar f.maxT) : p.r = 0 → f.cone.factor p = 1
  launch_time {p} (h : p ∈ Fleet.polar f.maxT) : |p.t - (f.cone.launch p).t| ≤ 1.05 * |p.r|
  phase_expansion {p} (h : p ∈ Fleet.polar f.maxT) :
    (f.cone.launch p).t = p.t - p.r + p.r ^ 2 * f.cone.phaseRem p
  box {p} (h : p ∈ Fleet.polar f.maxT) :
    f.cone.factor p * WJ.boxJet (f.g (f.image p))⁻¹ (f.cone.hes p) = -2 + p.r * f.cone.boxRem p
  wav {p} (h : p ∈ Fleet.polar f.maxT) : Wav (f.g (f.image p)) (f.cone.k p)
  route_deriv {q} (h : q ∈ f.spokes) (hp : f.cone.route q ∈ Fleet.polar f.maxT) :
    HasDerivAt (fun r => f.image (f.cone.route (q.t, r, q.u)))
      (f.cone.factor (f.cone.route q) • f.ℓ (f.cone.route q)) q.r

  φ_cd (s) {y} (h : y ∈ dia f.maxT) (hy : sp y ≠ 0) :
    ContDiffAt ℝ ∞ (f.φ s) (f.chart y)
  φ_pull {p} {s : Half} (h : p ∈ Fleet.polar f.maxT) (hs : 0 < s.sign * p.r) :
    f.φ s (f.image p) = (f.cone.launch p).t
  grad_φ {p} {s : Half} (h : p ∈ Fleet.polar f.maxT) (hs : 0 < s.sign * p.r) :
    grad (f.φ s) (f.image p) = f.cone.k p
  hess_φ {p} {s : Half} (h : p ∈ Fleet.polar f.maxT) (hs : 0 < s.sign * p.r) :
    p.r • WJ.hess (f.φ s) (f.image p) = f.cone.hes p

/-- Hypotheses on the patch of diamond-size 16 L. -/
structure Core : Prop where
  L_pos : 0 < f.L
  small : f.maxT < 1 / 8
  star : f.FanOK
  diamond_open {d} : d ≤ f.maxT → IsOpen (f.diamond d)
  chart_cd {z} : z ∈ dia f.maxT → ContDiffAt ℝ ∞ f.chart z
  toChart_cd {x} : x ∈ f.diamond f.maxT → ContDiffAt ℝ ∞ f.toChart x
  left_inv {z} : z ∈ dia f.maxT → f.toChart (f.chart z) = z
  chart_ortho (t) : |t| < f.maxT →
    pull (f.g (f.center t)) (jacmat f.chart (tx t 0)) = eta 4
  chart_center {t} : |t| < f.maxT → f.chart (tx t 0) = f.center t
  chart_time {z} : z ∈ dia f.maxT → f.chart z 0 = f.clock (z 0)
  clock_cd (t) : |t| < f.maxT → ContDiffAt ℝ ∞ f.clock t
  clock_pos (t) : |t| < f.maxT → 0 < deriv f.clock t
  clock_mono : StrictMonoOn f.clock (Ioo (-f.maxT) f.maxT)
  metric {x} : x ∈ f.diamond f.maxT → f.g x = Reduced.decode (f.base x)
  base_good {x} : x ∈ f.diamond f.maxT → Reduced.Good (f.base x)
  base_cd {x} : x ∈ f.diamond f.maxT → ContDiffAt ℝ ∞ f.base x
  param_cd {x} : x ∈ f.diamond f.maxT → ContDiffAt ℝ ∞ f.param x
  k_face {t u} : |t| < f.maxT → rad u = 1 →
    (jacmat f.chart (tx t 0))ᵀ *ᵥ f.cone.k (t, 0, u) = tx 1 (-u)
  wave {x} : x ∈ f.diamond f.maxT → Reduced.form.resid (f.state x) = 0

end Cove

/-- Spacetime geometry family for one node (and possibly a varying
choice of which node). Spread is the angular reference scale. -/
structure Pier where
  c : Hy Cove
  L : ℝ
  spread : Hy ℝ
  «ω» : Scale

namespace Pier

variable (p : Pier)

def Range (d : ℝ) := RangeOf p.L d

/-- Infinitesimally central in time, and in angle even compared
to the angular reference scale. -/
def Spotted (u : Hy SkyPt) : Prop :=
  u.1 ≺ 1 ∧ rad (u.2 - skyDir 0) ≺ p.spread

def Active (s : Half) (z : Hy (V 4)) : Prop :=
  p.Spotted (p.c.origin s z)

/-- Cone family on unit directions within a margin. -/
def circle := {q : Pnt | q ∈ Fleet.polar (15 * p.L) ∧ rad q.u = 1}

/-- Estimates for a family: bounded jets on the smaller patch of size
15 L. Even if spread is infinitesimal we assume the angular deflection
at infinitesimal radius is negligible compared to it (`sharp`). In the
zoomed application the geometry is extremely close to flat in the patch. -/
structure Core : Prop where
  eqL : Ev (p.c.L = p.L)
  core : Ev p.c.Core
  spread_mem : Ev (p.spread ∈ Ioc 0 1)
  spread_slim : 1 ≲[p.ω.slim] p.spread
  chart {z : Hy (V 4)} : Ev (z ∈ dia (15 * p.L)) → TameAt .base p.c.chart z
  toChart {x : Hy (V 4)} : Ev (x ∈ p.c.diamond (15 * p.L)) → TameAt .base p.c.toChart x
  base {x : Hy (V 4)} : Ev (x ∈ p.c.diamond (15 * p.L)) → TameAt .base p.c.base x
  base_good {x : Hy (V 4)} : Ev (x ∈ p.c.diamond (15 * p.L)) →
    ∃ u, Near (𝓝 u) (p.c.base x) ∧ Reduced.Good u
  param {x : Hy (V 4)} : Ev (x ∈ p.c.diamond (15 * p.L)) → TameAt .base p.c.param x
  launch {q : Hy Pnt} : Ev (q ∈ p.circle) → TameAt .base p.c.cone.launch q
  k {q : Hy Pnt} : Ev (q ∈ p.circle) → TameAt .base p.c.cone.k q
  hes {q : Hy Pnt} : Ev (q ∈ p.circle) → TameAt .base p.c.cone.hes q
  factor {q : Hy Pnt} : Ev (q ∈ p.circle) → TameAt .base p.c.cone.factor q
  phaseRem {q : Hy Pnt} : Ev (q ∈ p.circle) → TameAt .base p.c.cone.phaseRem q
  boxRem {q : Hy Pnt} : Ev (q ∈ p.circle) → TameAt .base p.c.cone.boxRem q
  sharp {q : Hy Pnt} : Ev (q ∈ p.circle) → q.r ≺ 1 →
    rad ((p.c.cone.launch q).u - q.u) ≺ p.spread
  factor_lower {q : Hy Pnt} : Ev (q ∈ p.circle) → 1 ≲ p.c.cone.factor q
  route {q : Hy Pnt} : Ev (|q.t| < 15 * p.L ∧ 2 * |q.r| < 15 * p.L ∧ rad q.u = 1) →
    TameAt .base p.c.cone.route q

end Pier

/-! ## Consequences -/

namespace RangeOf

variable {L d : ℝ}

lemma pos (h : RangeOf L d) : 0 < d := by linarith only [h.1, h.2]

lemma top (h : RangeOf L d) : d < 16 * L := by linarith only [h.1, h.2]

end RangeOf

namespace Cove

lemma diamond_mono (f : Cove) {d d'} (h : d ≤ d') : f.diamond d ⊆ f.diamond d' :=
  image_mono (dia_mono h)

lemma image_mem (f : Cove) {q d} (hq : q ∈ Fleet.polar d) :
    f.image q ∈ f.diamond d := ⟨_, Pnt.point_dia hq, rfl⟩

namespace Core

variable {f : Cove} (G : f.Core) {x z : V 4} {d : ℝ}
include G

lemma margin : 15 * f.L < f.maxT :=
  mul_lt_mul_of_pos_right (by norm_num) G.L_pos

lemma cd_image {p} (hp : p ∈ Fleet.polar f.maxT) :
    ContDiffAt ℝ ∞ f.image p :=
  (G.chart_cd (Pnt.point_dia hp)).comp p (Pnt.cd_point hp.2)

lemma toChart_mem (h : d ≤ f.maxT) (hx : x ∈ f.diamond d) :
    f.toChart x ∈ dia d := by
  obtain ⟨_, hy, rfl⟩ := hx
  rwa [G.left_inv (dia_mono h hy)]

lemma right_inv (hx : x ∈ f.diamond f.maxT) :
    f.chart (f.toChart x) = x := by
  obtain ⟨_, hy, rfl⟩ := hx
  rw [G.left_inv hy]

theorem metric_germ (hx : x ∈ f.diamond f.maxT) :
    f.g =ᶠ[𝓝 x] fun y => Reduced.decode (f.base y) :=
  Eventually.mono ((G.diamond_open le_rfl).mem_nhds hx) fun _ hy => G.metric hy

theorem g_cd (hx : x ∈ f.diamond f.maxT) : ContDiffAt ℝ ∞ f.g x :=
  (Reduced.decode_cd (G.base_cd hx)).congr_of_eventuallyEq (G.metric_germ hx)

lemma jacmat_mul (hz : z ∈ dia f.maxT) :
    jacmat f.toChart (f.chart z) * jacmat f.chart z = 1 := by
  have he : f.toChart ∘ f.chart =ᶠ[𝓝 z] id :=
    Eventually.mono ((open_dia _).mem_nhds hz) fun _ hy => G.left_inv hy
  rw [← jacmat_comp ((G.toChart_cd ⟨_, hz, rfl⟩).differentiableAt (by decide))
    ((G.chart_cd hz).differentiableAt (by decide)), he.jacmat_eq, jacmat_id]

lemma jacmat_chart_det (hz : z ∈ dia f.maxT) : (jacmat f.chart z).det ≠ 0 := by
  intro e
  have := congrArg Matrix.det (G.jacmat_mul hz)
  rw [Matrix.det_mul, e, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

lemma jacmat_inverse (hx : x ∈ f.diamond f.maxT) :
    jacmat f.toChart x = (jacmat f.chart (f.toChart x))⁻¹ := by
  obtain ⟨_, hz, rfl⟩ := hx
  rw [G.left_inv hz, Matrix.inv_eq_left_inv (G.jacmat_mul hz)]

theorem psym_eq (hx : x ∈ f.diamond f.maxT) :
    (f.lc x).a = f.psScale x • (f.g x)⁻¹ := by
  rw [psScale, G.metric hx]
  exact Reduced.psym_decode _

theorem psScale_pos (hx : x ∈ f.diamond f.maxT) : 0 < f.psScale x :=
  inv_pos.mpr (neg_pos.mpr (by
    rw [G.metric hx]
    exact ((Reduced.sliced_decode _).mpr (G.base_good hx)).inv_neg))

theorem psScale_cd (hx : x ∈ f.diamond f.maxT) : ContDiffAt ℝ ∞ f.psScale x := by
  have hd : (f.g x).det ≠ 0 := by
    rw [G.metric hx]
    exact ((Reduced.sliced_decode _).mpr (G.base_good hx)).det_ne
  exact (((G.g_cd hx).matrix_inv hd).matrix_elem 0 0).neg.inv
    (inv_pos.mp (G.psScale_pos hx)).ne'

theorem lc_cd (hx : x ∈ f.diamond f.maxT) : ContDiffAt ℝ ∞ f.lc x :=
  ((Reduced.form_smoothAt (G.base_good hx)).lin (z := f.state x)).comp (f := f.state) x
    ((G.param_cd hx).prodMk (j2_cd (G.base_cd hx) (by decide)))

theorem vec_eq (hx : x ∈ f.diamond f.maxT) (k : V 4) :
    (f.lc x).vec k = (2 * f.psScale x) • (-((f.g x)⁻¹ *ᵥ k)) := by
  have hs : (f.lc x).a.IsSymm := (G.base_good hx).goodA.1.isSymm
  rw [LC.vec_eq _ hs, G.psym_eq hx, Matrix.smul_mulVec, smul_smul, neg_mul, neg_smul,
    smul_neg]

theorem chart_psym (t) (ht : |t| < f.maxT) :
    let x := f.center t
    let J := jacmat (f.toChart) x
    J * Reduced.psym (f.base x) * Jᵀ = f.psScale x • eta 4 := by
  have hz : tx t (0 : V 3) ∈ dia f.maxT := by simpa [dia] using ht
  have hx : f.center t ∈ f.diamond f.maxT :=
    ⟨_, hz, G.chart_center ht⟩
  have hs : Reduced.psym (f.base (f.center t)) = _ :=
    G.psym_eq hx
  have he : f.toChart (f.center t) = tx t 0 := by
    rw [← G.chart_center ht, G.left_inv hz]
  dsimp only
  rw [G.jacmat_inverse hx, he, hs, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev,
    ← mul_assoc]
  have ho := G.chart_ortho t ht
  rw [pull] at ho
  rw [ho, inv_eta]

variable {s : Half}

theorem origin_cd (hd : d ≤ f.maxT) (hz : punct d z) :
    ContDiffAt ℝ ∞ (f.origin s) z :=
  let h := (G.star.launch_cd (signed_mem s (dia_mono hd hz.1) (rad_pos_iff.mp hz.2))).comp _
    (cd_signed s (rad_pos_iff.mp hz.2))
  h.fst.prodMk h.snd.snd

theorem origin_dome (hd : d ≤ f.maxT) (hz : punct d z) : Dome d (f.origin s z) := by
  have hp := signed_mem s (dia_mono hd hz.1) (rad_pos_iff.mp hz.2)
  refine ⟨?_, G.star.launch_u hp⟩
  have h : |z 0 - (f.origin s z).1| ≤ 1.05 * |s.sign * rz z| := G.star.launch_time hp
  rw [abs_mul, s.abs_sign, abs_of_pos hz.2] at h
  have hz' : |z 0| + 2 * rz z < d := hz.1
  rw [← sub_zero (f.origin s z).1]
  apply (abs_sub_le _ (z 0) _).trans_lt
  rw [sub_zero, abs_sub_comm]
  linarith only [hz', h, hz.2]

theorem origin_phase (hz : z ∈ dia f.maxT) :
    (f.origin s z).1 = f.φ s (f.chart z) := by
  rw [φ, G.left_inv hz]

theorem sight_close (hd : d ≤ f.maxT) (hz : punct d z) :
    rad ((f.origin s z).2 - (sight s z).2) < 0.01 := by
  rw [← dir_eq (Chart.sight_dome hz).2]
  exact G.star.dir_close (signed_mem s (dia_mono hd hz.1) (rad_pos_iff.mp hz.2))

end Core

end Cove

/-! ## Angular spotting -/

theorem north_gap (v : V 3) (hv : rad v = 1) :
    rad (v - skyDir 0) ^ 2 = 2 * (1 - v 2) := by
  have h := rad_skyDrop_sq (v - skyDir 0)
  rw [show skyDrop (v - skyDir 0) = skyDrop v - skyDrop (skyDir 0) from rfl,
    skyDrop_skyDir, sub_zero, rad_skyDrop_sq, hv, Pi.sub_apply, Chart.north] at h
  linarith only [h]

theorem near_rad {n : ℕ} {v : Hy (V n)} {u : V n} :
    Near (𝓝 u) v ↔ rad (v - u) ≺ 1 := by
  rw [near_nhds_iff]
  simp only [dist_eq_norm]
  constructor
  · have he : Ev (0 ≤ rad (v - u) ∧ rad (v - u) ≤ √n * ‖v - u‖) :=
      .of_forall ⟨rad_nonneg _, rad_le _⟩
    intro h; ugrow [he, h]
  · exact Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _)))

def blur (spread : ℝ) (u : SkyPt) :=
  |u.1| + (rad (u.2 - skyDir 0) / spread)

lemma continuous_blur (s : ℝ) : Continuous (blur s) :=
  continuous_fst.abs.add
    ((continuous_rad.comp (continuous_snd.sub continuous_const)).div_const s)

namespace Pier

variable {p : Pier} {u : Hy SkyPt}

theorem spotted_gap (hu : Ev (rad u.2 = 1)) :
    p.Spotted u ↔ u.1 ≺ 1 ∧ 1 - u.2 2 ≺ p.spread ^ 2 := by
  refine and_congr_right fun _ => ?_
  have he : Ev (rad (u.2 - skyDir 0) ^ 2 = 2 * (1 - u.2 2)) :=
    hu.mono (fun h => north_gap _ h)
  constructor <;> intro h <;> ugrow [he, h]

lemma Spotted.transfer {v : Hy SkyPt} (h : p.Spotted u)
    (ht : u.1 - v.1 ≺ 1) (hd : rad (u.2 - v.2) ≺ p.spread) :
    p.Spotted v := by
  refine ⟨by simpa using h.1.sub ht, Bound.trans_strict ?_ (h.2.add hd)⟩
  refine .of_le (.of_forall (rad_nonneg _)) (.of_forall ?_)
  intro i
  simpa using rad_sub_le (u.2 - skyDir 0) (u.2 - v.2)

lemma Spotted.congr {v : Hy SkyPt} (h : p.Spotted u) (he : Ev (u = v)) :
    p.Spotted v :=
  ⟨Bound.trans_strict (Bound.rfl.congr (he.mono fun e => congrArg Prod.fst e) (.of_forall rfl)) h.1,
    Bound.trans_strict (Bound.rfl.congr
      (he.mono fun e => congrArg (fun w => rad (w.2 - skyDir 0)) e) (.of_forall rfl)) h.2⟩

namespace Core

variable (G : p.Core) {d : ℝ}
include G

theorem L_pos : 0 < p.L := by
  obtain ⟨i, h, e⟩ := (G.core.and G.eqL).exists_point
  exact e ▸ h.L_pos

theorem small : 16 * p.L < 1 / 8 := by
  obtain ⟨i, h, e⟩ := (G.core.and G.eqL).exists_point
  exact e ▸ h.small

theorem range (hd : p.Range d) : Ev (p.c.Range d) := by
  filter_upwards [G.eqL] with i h
  rw [Cove.Range, h]
  exact hd

theorem top (hd : p.Range d) : Ev (d < p.c.maxT) := (G.range hd).mono fun h => h.top

theorem spread_pos : Ev (0 < p.spread) := G.spread_mem.mono fun h => h.1

theorem spread_limited : p.spread ≲ 1 :=
  .of_le (G.spread_pos.mono fun h => h.le) (G.spread_mem.mono fun h => h.2)

theorem spotting (h : p.Spotted u) : Spotting u :=
  (near_zero_iff.mpr h.1).prodMk
    (near_rad.mpr (h.2.trans_bound G.spread_limited))

theorem north (h : p.Spotted u) : Near (𝓝 1) (u.2 2) := by
  rw [← Chart.north]
  exact (Near.snd (G.spotting h)).apply 2

theorem spotted_domePoint (l : Hy Label) :
    p.Spotted (domePoint l) ↔ l.1 ≺ 1 ∧ rad l.2 ≺ p.spread := by
  refine and_congr_right fun _ => ?_
  constructor
  · apply Bound.trans_strict
    refine .of_le (.of_forall (rad_nonneg _)) (.of_forall ?_)
    intro i
    have h := rad_skyDrop_sq (skyDir l.2 - skyDir 0)
    rw [show skyDrop (skyDir l.2 - skyDir 0) = skyDrop (skyDir l.2) - skyDrop (skyDir 0)
      from rfl, skyDrop_skyDir, skyDrop_skyDir, sub_zero] at h
    apply le_of_sq_le_sq _ (rad_nonneg _)
    rw [h]
    exact sub_le_self _ (sq_nonneg _)
  · intro h
    have hlt := (h.trans_bound G.spread_limited).lt
    have e : Ev (0 ≤ rad (skyDir l.2 - skyDir 0) ^ 2 ∧
        rad (skyDir l.2 - skyDir 0) ^ 2 ≤ 2 * rad l.2 ^ 2) := by
      filter_upwards [hlt] with i hi
      rw [abs_of_nonneg (rad_nonneg _), abs_one] at hi
      refine ⟨sq_nonneg _, ?_⟩
      have hr := rad_skyDir hi.le
      have hq := rad_skyDrop_sq (skyDir l.2)
      rw [hr, skyDrop_skyDir] at hq
      rw [north_gap _ hr]
      nlinarith only [hq, sq_nonneg (rad l.2), skyDir_pos hi, sq_nonneg (1 - skyDir l.2 2)]
    change rad (skyDir l.2 - skyDir 0) ≺ p.spread
    ugrow [e, h]

theorem spotted_iff (hu : Ev (rad u.2 = 1)) :
    p.Spotted u ↔ ∃ l : Hy Label, l.1 ≺ 1 ∧ rad l.2 ≺ p.spread ∧ Ev (u = domePoint l) := by
  have e (l : Hy Label) (he : Ev (u = domePoint l)) :
      p.Spotted u ↔ l.1 ≺ 1 ∧ rad l.2 ≺ p.spread := by
    rw [←G.spotted_domePoint]
    exact ⟨fun h => h.congr he, fun h => h.congr (he.mono fun e => e.symm)⟩
  constructor
  · intro h
    obtain ⟨l, _, he⟩ := (Chart.spotting_iff hu).mp (G.spotting h)
    obtain ⟨a, b⟩ := (e l he).mp h
    exact ⟨l, a, b, he⟩
  · rintro ⟨l, a, b, he⟩
    exact (e l he).mpr ⟨a, b⟩

variable {s : Half} {z : Hy (V 4)}

theorem active_sight (hd : p.Range d) (hz : Ev (punct d z)) (hr : rz z ≺ 1) :
    p.Active s z ↔ p.Spotted (sight s z) := by
  have hc : Ev (signed s z ∈ p.circle) :=
    hz.mono fun h => ⟨signed_mem s (dia_mono hd.2.le h.1) (rad_pos_iff.mp h.2), (Chart.sight_dome h).2⟩
  have hr' : (signed s z).r ≺ 1 := by
    change s.sign * rz z ≺ 1
    ugrow [hr]
  have hu : rad ((p.c.origin s z).2 - (sight s z).2) ≺ p.spread := G.sharp hc hr'
  have ht : (sight s z).1 - (p.c.origin s z).1 ≺ 1 := by
    have e : Ev (|(sight s z).1 - (p.c.origin s z).1| ≤ 1.05 * |(signed s z).r|) := by
      filter_upwards [G.core, G.top hd, hz] with i g hd h
      exact g.star.launch_time (signed_mem s (dia_mono hd.le h.1) (rad_pos_iff.mp h.2))
    ugrow [e, hr']
  constructor
  · intro h
    apply Spotted.transfer h _ hu
    have h' : -((sight s z).1 - (p.c.origin s z).1) ≺ 1 := by ugrow [ht]
    simpa only [neg_sub] using h'
  · intro h
    apply h.transfer ht
    simpa only [rad_sub_comm] using hu

theorem active_north (hd : p.Range d) (hz : Ev (punct d z)) (ha : p.Active s z) :
    Ev (0.98 < (sight s z).2 2) := by
  have hn := (G.north ha).mem (Ioi_mem_nhds (show 0.99 < (1 : ℝ) by norm_num))
  filter_upwards [G.core, G.top hd, hz, hn] with i g hd h n
  have ht : (p.c.origin s z).2 2 - (sight s z).2 2 < 0.01 :=
    lt_of_le_of_lt ((le_abs_self _).trans
      ((norm_le_pi_norm ((p.c.origin s z).2 - (sight s z).2) 2).trans (norm_le_rad _)))
      (g.sight_close hd.le h)
  linarith only [mem_Ioi.mp n, ht]

theorem active_unique (hd : p.Range d) (hz : Ev (punct d z)) {t : Half}
    (hs : p.Active s z) (ht : p.Active t z) : s = t := by
  obtain ⟨i, a, b⟩ := ((G.active_north hd hz hs).and (G.active_north hd hz ht)).exists_point
  cases s <;> cases t <;> try rfl
  all_goals simp [sight, Half.sign] at a b; linarith only [a, b]

theorem spotted_blur : p.Spotted u ↔ Near (𝓝 0) (blur p.spread u) := by
  rw [near_zero_iff, Spotted]
  unfold blur
  have h : Ev (0 ≤ rad (u.2 - skyDir 0)) := .of_forall (rad_nonneg _)
  constructor
  · rintro ⟨a, b⟩; ugrow [a, b, h, G.spread_pos]
  · intro a; constructor <;> ugrow [a, h, G.spread_pos]

theorem unspotted (hu : ¬p.Spotted u) :
    ∃ A : Hy (Set SkyPt), Ev (A ∈ 𝓝 u) ∧
      ∀ v : Hy SkyPt, Ev (v ∈ A) → ¬p.Spotted v := by
  rw [G.spotted_blur] at hu
  have h : ¬∀ A : Set ℝ, A ∈ 𝓝 0 → Ev (blur p.spread u ∈ A) :=
    fun h => hu (fun A => h A)
  push Not at h
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨C, hC, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset hA
  refine ⟨blur p.spread ⁻¹' Cᶜ, (ev_not.mpr h).mono ?_, ?_⟩
  · exact fun h => (continuous_blur _).continuousAt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds (mt (@hsub _) h))
  · exact fun v hv ha => ev_not.mp hv ((G.spotted_blur.mp ha).mem hC)

theorem away (hd : p.Range d) (hz : Ev (punct d z)) (ha : ¬p.Active s z) :
    ∃ A : Hy (Set (V 4)), Ev (A ∈ 𝓝 z) ∧
      ∀ y : Hy (V 4), Ev (y ∈ A) → ¬p.Active s y := by
  obtain ⟨U, hU, h⟩ := G.unspotted ha
  refine ⟨p.c.origin s ⁻¹' U, ?_, fun y hy => h _ hy⟩
  filter_upwards [G.core, G.top hd, hz, hU] with i g hd hz h
  exact (g.origin_cd hd.le hz).continuousAt.preimage_mem_nhds h

end Core
end Pier

/-! ## Compact margins -/

def diaClosed (d : ℝ) := {z : V 4 | |z 0| + 2 * rad (sp z) ≤ d}

lemma diaClosed_inside {d d' : ℝ} (h : d < d') : diaClosed d ⊆ dia d' :=
  fun _ hz => lt_of_le_of_lt hz h

lemma dia_subset_diaClosed (d : ℝ) : dia d ⊆ diaClosed d :=
  fun z hz => (show |z 0| + 2 * rad (sp z) < d from hz).le

lemma compact_diaClosed (d : ℝ) : IsCompact (diaClosed d) := by
  refine (((isCompact_Icc (a := -d) (b := d)).prod (isCompact_rad_le d)).image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset ?_ ?_
  · exact isClosed_le ((continuous_apply _).abs.add
      (continuous_const.mul (continuous_rad.comp continuous_sp))) continuous_const
  · intro z hz
    change |z 0| + 2 * rad (sp z) ≤ d at hz
    refine ⟨(z 0, sp z), ⟨abs_le.mp ?_, ?_⟩, tx_sp _⟩
    · linarith only [hz, rad_nonneg (sp z)]
    · change rad (sp z) ≤ d
      linarith only [hz, abs_nonneg (z 0), rad_nonneg (sp z)]

def pbox (d : ℝ) : Set Pnt :=
  Icc (-d) d ×ˢ Icc (-(d / 2)) (d / 2) ×ˢ {v | rad v = 1}

lemma compact_pbox (d : ℝ) : IsCompact (pbox d) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_rad_eq _))

def pdisc (d : ℝ) : Set Pnt :=
  pbox d ∩ {p | |p.t| + 2 * |p.r| ≤ d}

lemma compact_pdisc (d : ℝ) : IsCompact (pdisc d) :=
  (compact_pbox d).inter_right
    (isClosed_le (continuous_fst.abs.add (continuous_const.mul continuous_snd.fst.abs))
      continuous_const)

lemma pdisc_inside {d d' : ℝ} (h : d < d') : pdisc d ⊆ Fleet.polar d' := by
  intro p hp
  have hu : rad p.u = 1 := hp.1.2.2
  exact ⟨lt_of_le_of_lt hp.2 h, rad_pos_iff.mp (hu.symm ▸ zero_lt_one)⟩

lemma circle_subset (p : Pier) : p.circle ⊆ pdisc (15 * p.L) := by
  intro q h
  exact ⟨⟨abs_le.mp (by linarith only [h.1.1, abs_nonneg q.r]),
    abs_le.mp (by linarith only [h.1.1, abs_nonneg q.t]), h.2⟩, h.1.1.le⟩

/-! ## More tame jets at base budget -/

section
open scoped SmoothBranching.Ultra.JGrow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma shadow [ProperSpace F] {x : Hy E} {f : Hy (E → F)}
    (h : TameAt .base f x) : ∃ y, Near (𝓝 y) (f x) := by
  obtain ⟨C, _, e⟩ := Budget.bound_base.mp h.val
  exact exists_near_of_norm_le (C := C) (by simpa using e)

/-- Apply a standard globally smooth map to jets at base budget. -/
lemma tame_map [ProperSpace F] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : Hy E} {f : Hy (E → F)} (h : TameAt .base f x)
    {g : F → G} (hg : ContDiff ℝ ∞ g) : TameAt .base (g ∘ f) x :=
  let ⟨_, e⟩ := shadow h
  h.comp_left (.of_near (.of_forall fun _ => hg.contDiffAt) e)

variable {β : Budget} {x : Hy (V 4)}

lemma pd_tame {f : Hy (V 4 → E)} (h : TameAt β f x) (i) : TameAt β (pd i f) x := by
  unfold pd
  jgrow [h.fderiv]

lemma j2_tame {f : Hy (V 4 → E)} (h : TameAt β f x) : TameAt β (j2 f) x :=
  (h.prodMk (.pi fun i => pd_tame h i)).prodMk
    (.pi fun i => .pi fun j => pd_tame (pd_tame h j) i)

lemma jacmat_tame {f : Hy (V 4 → V 4)} (h : TameAt β f x) : TameAt β (jacmat f) x :=
  .pi fun i => .pi fun j => (pd_tame h j).apply i

end

namespace Pier.Core

variable {p : Pier} (G : p.Core) {x z : Hy (V 4)}
include G

lemma state (hx : Ev (x ∈ p.c.diamond (15 * p.L))) : TameAt .base p.c.state x :=
  (G.param hx).prodMk (j2_tame (G.base hx))

lemma state_good (hx : Ev (x ∈ p.c.diamond (15 * p.L))) :
    ∃ y, Near (𝓝 y) (p.c.state x) ∧ Reduced.Good y.2.1.1 :=
  let ⟨y, hy⟩ := shadow (G.state hx)
  let ⟨_, e, h⟩ := G.base_good hx
  ⟨y, hy, (e.unique hy.snd.fst.fst) ▸ h⟩

lemma lc (hx : Ev (x ∈ p.c.diamond (15 * p.L))) : TameAt .base p.c.lc x := by
  obtain ⟨y, hy, h⟩ := G.state_good hx
  apply (G.state hx).comp_left (g := Reduced.form.lin)
  apply JAt.of_near _ hy
  filter_upwards [continuous_snd.fst.fst.continuousAt
    (Reduced.isOpen_good.mem_nhds h)] with z hz
  exact (Reduced.form_smoothAt (w := (z.1, z.2.1.1)) hz).lin (z := z)

lemma metric_germ (hx : Ev (x ∈ p.c.diamond (15 * p.L))) :
    Ev (p.c.g =ᶠ[𝓝 x] Reduced.decode ∘ p.c.base) := by
  filter_upwards [G.core, G.eqL, hx] with i g e hx
  rw [← e] at hx
  exact g.metric_germ (p.c.diamond_mono g.margin.le hx)

lemma metric (hx : Ev (x ∈ p.c.diamond (15 * p.L))) : TameAt .base p.c.g x :=
  (tame_map (G.base hx) (contDiff_iff_contDiffAt.mpr fun _ =>
    Reduced.decode_cd contDiffAt_id)).congr (G.metric_germ hx)

private def weight (u : Ten ℝ) := (-(Reduced.decode u)⁻¹ 0 0)⁻¹

omit G in
private lemma weight_cd {u} (h : Reduced.Good u) :
    ContDiffAt ℝ ∞ weight u ∧ 0 < weight u :=
  let g := (Reduced.sliced_decode _).mpr h
  let v := neg_pos.mpr g.inv_neg
  ⟨(((Reduced.decode_cd contDiffAt_id).matrix_inv g.det_ne).matrix_elem 0 0).neg.inv v.ne',
    inv_pos.mpr v⟩

private lemma weight_eq (hx : Ev (x ∈ p.c.diamond (15 * p.L))) :
    Ev (p.c.psScale =ᶠ[𝓝 x] weight ∘ p.c.base) :=
  (G.metric_germ hx).mono fun h => h.mono fun y e => by rw [Cove.psScale, e]; rfl

lemma psScale (hx : Ev (x ∈ p.c.diamond (15 * p.L))) : TameAt .base p.c.psScale x :=
  let ⟨_, e, h⟩ := G.base_good hx
  ((G.base hx).comp_left (.of_near
    (Eventually.mono (Reduced.isOpen_good.mem_nhds h) fun _ h' => (weight_cd h').1) e)).congr
    (G.weight_eq hx)

lemma psScale_lower (hx : Ev (x ∈ p.c.diamond (15 * p.L))) :
    1 ≲ p.c.psScale x := by
  obtain ⟨u, e, h⟩ := G.base_good hx
  have q : Near (𝓝 (weight u)) (p.c.psScale x) :=
    (e.map_nhds (weight_cd h).1.continuousAt).congr
      ((G.weight_eq hx).mono fun h => h.self_of_nhds.symm)
  by_contra he
  exact (weight_cd h).2.ne' (q.unique (near_zero_iff.mpr he))

lemma chart_det (hz : Ev (z ∈ dia (15 * p.L))) :
    ∃ J, Near (𝓝 J) (jacmat p.c.chart z) ∧ J.det ≠ 0 := by
  have hx : Ev (p.c.chart z ∈ p.c.diamond (15 * p.L)) :=
    hz.mono fun h => ⟨_, h, rfl⟩
  obtain ⟨J, e⟩ := shadow (jacmat_tame (G.chart hz))
  obtain ⟨K, v⟩ := shadow (jacmat_tame (G.toChart hx))
  have he : K * J = 1 := by
    apply ((v.prodMk e).map_nhds continuous_mul.continuousAt).eq_of_const
    filter_upwards [G.core, G.eqL, hz] with i g h hz
    rw [← h] at hz
    exact g.jacmat_mul (dia_mono g.margin.le hz)
  refine ⟨J, e, fun h => ?_⟩
  simpa [h] using congrArg Matrix.det he

end Pier.Core

/-! ## Constant families -/

namespace Cove

def fixed (f : Cove) (w : ℝ) (ω' : Scale) : Pier :=
  ⟨f, f.L, w, ω'⟩

namespace Core
open SmoothBranching.Ultra.Extensions

variable {f : Cove} (G : f.Core) {w : ℝ}
include G

theorem compact_image {d : ℝ} (hd : d < f.maxT) :
    IsCompact (f.chart '' diaClosed d) :=
  (compact_diaClosed d).image_of_continuousOn fun _ hz =>
    (G.chart_cd (diaClosed_inside hd hz)).continuousAt.continuousWithinAt

theorem fixed (hw : w ∈ Ioc 0 1) (ω' : Scale) :
    (f.fixed w ω').Core := by
  have i := diaClosed_inside G.margin
  have j : _ ⊆ f.diamond f.maxT := image_mono i
  have c := G.compact_image G.margin
  have k : f.diamond (15 * f.L) ⊆ _ := image_mono (dia_subset_diaClosed _)
  have d := compact_pdisc (15 * f.L)
  have u := pdisc_inside G.margin
  have v := circle_subset (f.fixed w ω')
  refine
    { eqL := .of_forall rfl
      core := .of_forall G
      spread_mem := .of_forall hw
      spread_slim := ?_
      chart h := .of_compact (compact_diaClosed _) (fun _ h => G.chart_cd (i h))
        (h.mono fun h => dia_subset_diaClosed _ h)
      toChart h := .of_compact c (fun _ h => G.toChart_cd (j h)) (h.mono fun h => k h)
      base h := .of_compact c (fun _ h => G.base_cd (j h)) (h.mono fun h => k h)
      param h := .of_compact c (fun _ h => G.param_cd (j h)) (h.mono fun h => k h)
      launch h := .of_compact d (fun _ h => G.star.launch_cd (u h)) (h.mono fun h => v h)
      k h := .of_compact d (fun _ h => G.star.k_cd (u h)) (h.mono fun h => v h)
      hes h := .of_compact d (fun _ h => G.star.hes_cd (u h)) (h.mono fun h => v h)
      factor h := .of_compact d (fun _ h => G.star.factor_cd (u h)) (h.mono fun h => v h)
      phaseRem h := .of_compact d (fun _ h => G.star.phaseRem_cd (u h)) (h.mono fun h => v h)
      boxRem h := .of_compact d (fun _ h => G.star.boxRem_cd (u h)) (h.mono fun h => v h)
      base_good := ?_
      factor_lower := ?_
      sharp := ?_
      route := ?_ }
  · change 1 ≲[ω'.slim] w
    ugrow [hw.1]
  · intro x h
    obtain ⟨y, hy, hn⟩ := c.exists_near (h.mono fun h => k h)
    exact ⟨_, hn.map_nhds (G.base_cd (j hy)).continuousAt, G.base_good (j hy)⟩
  · intro q h hr
    obtain ⟨p, hp, hn⟩ := d.exists_near (h.mono fun h => v h)
    have he : p.r = 0 := hn.snd.fst.unique (near_zero_iff.mpr hr)
    have hm := hn.map_nhds (G.star.launch_cd (u hp)).continuousAt
    have ep : p.normal = p := Prod.ext rfl (Prod.ext rfl (dir_eq hp.1.2.2))
    rw [G.star.launch_face (u hp) he, ep] at hm
    have h' := (hm.snd.snd.sub hn.snd.snd).map_nhds continuous_rad.continuousAt
    rw [sub_self, rad_zero] at h'
    exact (near_zero_iff.mp h').trans_bound (show 1 ≲ w by ugrow [hw.1])
  · intro q h
    change 1 ≲ f.cone.factor q
    obtain ⟨p, hp, hn⟩ := d.exists_near (h.mono fun h => v h)
    by_contra he
    have e := (hn.map_nhds (G.star.factor_cd (u hp)).continuousAt).unique (near_zero_iff.mpr he)
    exact (G.star.factor_pos (u hp)).ne' e
  · intro q h
    change TameAt .base f.cone.route q
    refine .of_compact (compact_pbox (15 * f.L)) ?_ (h.mono ?_)
    · intro p hp
      have hr : |p.r| ≤ _ := abs_le.mpr hp.2.1
      have hu : rad p.u = 1 := hp.2.2
      exact G.star.route_cd ⟨(abs_le.mpr hp.1).trans_lt G.margin,
        by linarith only [hr, G.L_pos], rad_pos_iff.mp (hu.symm ▸ zero_lt_one)⟩
    · exact fun h => ⟨abs_le.mp h.1.le, abs_le.mp
        (by linarith only [show 2 * |q.r| < 15 * f.L from h.2.1]), h.2.2⟩

end Core
end Cove

end Polar.Reef
end

/-! ## Specialization to a fixed key -/

namespace GlobalK.Key
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Set Filter SmoothBranching.Stab.Port Branching.Stab.Laser.Polar SmoothBranching.Stab.Laser.Polar Polar.Reef
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

def cove (K : Key) (i : Fin K.count) : Cove :=
  ⟨K.fleet.L, K.base, K.param, K.fleet.g, K.fleet.chart i, K.fleet.toChart i,
   K.fleet.center i, K.fleet.clock i, K.fleet.cone i⟩

def pier (K : Key) (i : Fin K.count) : Pier :=
  (K.cove i).fixed K.fleet.width K.ω

namespace Core

variable {K : Key} (G : K.Core)
include G

theorem cove (i : Fin K.count) : (K.cove i).Core where
  L_pos := G.geometry.L_pos
  small := G.geometry.small
  star := { G.geometry.star i with }
  diamond_open := G.geometry.diamond_open i
  chart_cd := G.geometry.chart_cd i
  toChart_cd := G.geometry.toChart_cd i
  left_inv := G.geometry.left_inv i
  chart_ortho := G.geometry.chart_ortho i
  chart_center _ := K.fleet.chart_center ..
  chart_time _ := K.fleet.chart_time ..
  clock_cd := G.geometry.clock_cd i
  clock_pos := G.geometry.clock_pos i
  clock_mono := G.geometry.clock_mono i
  metric h := G.metric (G.geometry.diamond i h)
  base_good h := G.base_good (G.geometry.diamond i h)
  base_cd h := G.base_cd (G.geometry.diamond i h)
  param_cd h := G.param_cd (G.geometry.diamond i h)
  wave h := G.wave (G.geometry.diamond i h)
  k_face {t u} ht hu := by
    change |t| < K.fleet.maxT at ht
    let p : Pnt := (t, 0, u)
    have hp : p ∈ Fleet.polar K.fleet.maxT :=
      ⟨by simpa [p, Pnt.t, Pnt.r] using ht, rad_pos_iff.mp (hu.symm ▸ zero_lt_one)⟩
    let z := K.fleet.aim i p
    have hz : z.atTime K.fleet.g (K.fleet.clock i p.t) = z := by
      change z.atTime K.fleet.g z.t = z
      rw [Sky.atTime, Bichar.ray, Evolution.flow_self]
      exact Prod.ext (tx_sp z.1) rfl
    change _ *ᵥ (K.fleet.cone i).k p = _
    have h := G.geometry.star i
    rw [← (h.shooting hp).2.2, h.launch_face hp rfl,
      show p.normal = p from Prod.ext rfl (Prod.ext rfl (dir_eq hu)), hz]
    change _ *ᵥ Bichar.wav _ (Node.momentum _ _ t (dir u)) = _
    rw [dir_eq hu]
    exact (G.geometry.axis i t ht).frame_wav hu

theorem width_bound : 4 * K.fleet.width ≤ K.fleet.L / 100 := by
  by_contra! h
  have hp := G.geometry.L_pos
  have hw := G.geometry.width_pos
  have h' := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)
  have hm : (K.fleet.L / 100, 0) ∈ K.fleet.labels := by
    unfold Fleet.labels Fleet.size
    simp only [mem_ofPred_eq, rad_zero]
    rw [div_lt_iff₀ (by positivity)]
    linarith only [h']
  exact (G.geometry.short hm).not_ge (le_abs_self _)

theorem width_small : 4 * K.fleet.width < 1 / 8 := by
  have h := G.geometry.small
  unfold Fleet.maxT at h
  linarith only [h, G.width_bound]

theorem pier (i : Fin K.count) : (K.pier i).Core :=
  (G.cove i).fixed ⟨G.geometry.width_pos, by linarith only [G.width_small]⟩ _

theorem spotted (i : Fin K.count) (u : Hy SkyPt) :
    (K.pier i).Spotted u ↔ Spotting u := by
  refine ⟨(G.pier i).spotting, fun h => ⟨near_zero_iff.mp (Near.fst h),
    (near_rad.mp (Near.snd h)).trans_bound ?_⟩⟩
  change 1 ≲ K.fleet.width
  ugrow [G.geometry.width_pos]

theorem active (i : Fin K.count) (s : Half) (z : Hy (V 4)) :
    (K.pier i).Active s z ↔ Active K i s z :=
  G.spotted i _

end Core
end GlobalK.Key

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
