module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Forge.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox

/-!
# Meridian geometry

Proof of `MeridianTheory` (`Arch.Core.Meridian`).
See ADS rgeo (*The excursion from an equatorial pocket*).

* I. Steering and separation (`solved`, `reel`, `velocity`).
* II. Swept areas: labeling, analysis of switches.
* III. Secant method: separation and crossing estimates
  for pairs; completes `spread`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped KSolve ZoomCalc.KTrigBox

open Ultra ZoomCalc Geod Set Meridian
open ZoomCalc.Cart (size)

variable [Request] [Design] [Block] [Zoom]
variable {f : Forge K} {dw : ℝ}

/-!
## I. Plotting the core arch

Given estimates about geodesics and their variations
(`Arch.Core.Meridian`), solve the steering problems
of `Pilot` and study the resulting core arch in the
meridian. See ADS rgeo, *Shooting with clearance* and
*Resolving the turn*.

* First, some coarse estimates about profiles of turning rays,
  and slopes.
* Numerical tests for the joint contraction. We start very
  close to a solution. In particular, quite coarse information
  is enough to control the solver's Jacobian through the box.
* Numerical tests for solving for the graph on the descent
  (the hook).
* Traces. Why, for example, we keep positive Y even for a bit
  past a hit, quantitatively. This gives `Solved`, thus
  `Drawn`.
* Under the reversal hypothesis (`Mirror`), force strict
  positivity of the turn velocity and separation throughout.
-/

/-! ### Arithmetic conveniences -/

namespace Meridian

def power (h : f.Estimate dw) : ℝ → K := h.dial.choose

theorem power_dial (h : f.Estimate dw) : KSolve.Dial f.d (power h) :=
  let s := h.dial.choose_spec
  ⟨s.2.2.1, s.2.1, s.1, s.2.2.2.1.symm, h.d_le⟩

theorem power_m (h : f.Estimate dw) : f.m = power h (s 400 / 1000) :=
  h.dial.choose_spec.2.2.2.2.1

attribute [sb_meridian_expand]
  Prod.fst_add Prod.fst_neg Prod.fst_sub Prod.fst_zero Prod.smul_fst
  Prod.snd_add Prod.snd_neg Prod.snd_sub Prod.snd_zero Prod.smul_snd
  Prod.ext_iff BigZ.size_prod Cart.size_k max_le_iff
  smul_eq_mul mul_zero zero_mul one_mul mul_one sub_zero add_zero zero_sub zero_add
  mem_setOf mem_prod mem_Icc uIcc
  pointAt vectorAt headingAt Function.uncurry Alloy.spot vector
  Dial.turn Dial.turnWith Dial.box Dial.center
  adjust Dial.fix change response
  turns window steps interval span mouth buffer latitudes
  core μ breadth δ toe tip gap cap cross lineSpot lineVel

attribute [sb_meridian_basic]
  mem_setOf mem_Icc uIcc interval
  μ breadth δ toe tip gap cap

end Meridian

open Lean in
/-- `ksolve` inequalities, expanding coordinatewise. Optionally
give an `Estimate` to work with powers of `f.m` and `f.d` as well.
`merid-`: more basic expansion; e.g. treat an entire size
or cross product as an atom. -/
local macro &"merid" basic:("-")? h:(ppSpace colGt ident)? " [" hs:term,* "]" : tactic => do
  let hs := hs.getElems
  let xs ← hs.mapM fun _ => withFreshMacroScope do
    return mkIdent (← MonadQuotation.addMacroScope `h)
  let run ← match h with
    | none => `(tactic| ksolve [$xs,*])
    | some h => `(tactic| ksolve (dial := power_dial $h) [$xs,*] with [power_m $h])
  let setup ← (xs.zip hs).mapM fun (x,h) => `(tactic| have $x:ident := $h)
  let normalize ←
    if basic.isSome then
      `(tactic| simp -failIfUnchanged only [OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Forge.Meridian.sb_meridian_basic] at $xs* ⊢)
    else
      `(tactic| simp -failIfUnchanged only [OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Forge.Meridian.sb_meridian_expand] at $xs* ⊢)
  let steps := setup ++ #[normalize, run]
  `(tactic| ($steps:tactic*))

/-! ### Through the window

We have one coarse round profile throughout. In particular,
on each side Y is strictly monotone, and so is
R − νt (subtracting a linear trend).
-/

namespace Meridian

section
omit [Request] [Design] [Block]

theorem center_value : crown ∈ Icc 0.9967 0.9968 := by
  unfold crown pitch pitchWith; ktrigbox

theorem sinh_cosh {t} (ht : t ∈ interval) :
    |Round.sinh t| ≤ 2.4 ∧ Round.cosh t ∈ Icc 0.999999 2.6 := by
  ktrigbox [ht]

/-- Coarse envelope. -/
structure Drift (f : Forge K) (p : Turn K) (t : K) : Prop where
  y : |f.Y p t - K.cos t| ≤ 0.004
  y' : |f.Y' p t + K.sin t| ≤ 0.004
  y'' : |(along f.vectorAt (p,t)).1 + K.cos t| ≤ 0.004
  vy : |f.Y' p t| ≤ 1
  r' : |f.R' p t + 0.03 * Round.sinh t| ≤ 0.001
  vr : |f.R' p t| ≤ 0.1
  ar : |t| ≤ 1.4 → (along f.vectorAt (p,t)).2 ∈ Icc (-0.08) (-0.029)

theorem Drift.ay {p t} (d : Drift f p t) : |(along f.vectorAt (p,t)).1| ≤ 1.01 := by
  ksolve [d.y'']

private theorem sine_opts {a s r : K} (hs : |s| ≤ 1)
    (err : |a + crown * s| ≤ r) (small : r ≤ 1e-9) :
    |a + s| ≤ 0.004 ∧ |a| ≤ 1 := by
  merid [hs, err, small, center_value]

/-- The same radial comparison for values and velocities. -/
private theorem radial_opts {a p v s c r : K}
    (hp : |p - 0.05010973885| ≤ 1e-5) (hv : |v| ≤ 1e-5)
    (hs : |s| ≤ 2.6) (hc : |c| ≤ 2.6)
    (err : |a - ((p-0.08)*s + v*c)| ≤ r) (small : r ≤ 1e-9) :
    |a + 0.03 * s| ≤ 0.0005 := by
  ksolve [hp,hv,hs,hc,err,small]

end
end Meridian

namespace Estimate

variable (h : f.Estimate dw)
include h

theorem small : f.m^980 ≤ 1e-9 := by
  merid h []

theorem drift {p t} (hp : p ∈ f.turns) (ht : t ∈ interval) : Drift f p t := by
  have s := h.shape (inside hp ht)
  have c : |K.cos t| ≤ 1 := by ksolve []
  have v := sine_opts (by ksolve []) s.vy h.small
  have z := sinh_cosh ht
  have S : |Round.sinh t| ≤ 2.6 := z.1.trans (by norm_num)
  have C : |Round.cosh t| ≤ 2.6 := abs_le.mpr ⟨le_trans (by norm_num) z.2.1,z.2.2⟩
  have b := radial_opts hp.2.1 hp.2.2 S C s.vr h.small
  refine ⟨?_, v.1, (sine_opts c s.ay h.small).1, v.2, b.trans (by norm_num), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    refine (sine_opts (by rwa [abs_neg]) ?_ h.small).1
    rw [mul_neg, ← sub_eq_add_neg]
    exact s.y
  · ksolve [b,S]
  · intro u
    have a := radial_opts (a := f.R p t - 0.08) hp.2.1 hp.2.2 C S
      (by rw [sub_sub, ← add_assoc]; exact s.r) h.small
    merid h [a, z.2, s.polar u]

end Estimate

namespace Meridian

section
omit [Request] [Design] [Block]

theorem cosine {t : K} (ht : |t| ≤ 1) :
    0.53 ≤ K.cos t := by ktrigbox [abs_le.mp ht]

theorem Drift.at_y {p t} (d : Drift f p t) (ht : |t| ≤ 1) :
    (along f.vectorAt (p,t)).1 ∈ Icc (-1.01) (-0.5) := by
  merid [d.y'', cosine ht]

theorem zero_time : (0:K) ∈ interval := ⟨by norm_num,by norm_num⟩

theorem absolute {t u : K} (h : u ∈ uIcc 0 t) : |u| ≤ |t| := by
  merid [h]

/-- Linear cones about the turn. -/
@[sb_meridian_expand]
def slopes (f : Forge K) (p : Turn K) (t : K) : Prop :=
  |f.Y' p t + 0.75*t| ≤ 0.35 * |t| ∧
  |f.R' p t - p.2.2 + 0.055*t| ≤ 0.04 * |t|

/-- Away from the turn. -/
private theorem cones_far {t} (ht : t ∈ interval) (hu : 1 ≤ |t|) :
    |K.sin t - 0.75*t| ≤ 0.34 * |t| ∧
    |0.03 * Round.sinh t - 0.055*t| ≤ 0.038 * |t| := by
  have m : t ∈ Icc 1 1.6 ∨ t ∈ Icc (-1.6) (-1) := by merid [ht,hu]
  rcases m with m|m <;> ktrigbox 3 [m]

end
end Meridian

theorem Estimate.slopes [ArcTheory] [IntegrationTheory]
    (h : f.Estimate dw) {p t} (hp : p ∈ f.turns) (ht : t ∈ interval) :
    slopes f p t := by
  rcases le_total 1 |t| with far|near
  · have d := h.drift hp ht
    merid [d.y', d.r', hp.2.2, cones_far ht far, far]
  · -- Obtain the signs near zero by mean values.
    have trail := h.vector.ready.time hp
    have o := (h.origin hp).vector
    constructor
    · obtain ⟨u,hu,n,m⟩ := trail.fst.between zero_time ht
      merid [m, o, (h.drift hp hu).at_y ((absolute n).trans near)]
    · obtain ⟨u,hu,n,m⟩ := trail.snd.between zero_time ht
      merid [m, o, (h.drift hp hu).ar (((absolute n).trans near).trans (by norm_num))]

/-! ### Steering

Implement the contraction tests of the Pilot. We need only

* small residual at the center (the actual endpoint errors
  there are really very small),
* a convincingly small operator norm for the update.

For the latter, the 2.5's below loosely model how the two
radial variables influence the endpoints on the two sides.
The solve only needs a very coarse approximation (including
for cross-talk between radial variables and times).
-/

namespace Meridian

section
omit [Request] [Design] [Block]

/-- Model accuracy at center. -/
private def centered (t : K) : Prop :=
  |K.cos t| ≤ 1e-12 ∧
  |0.075 - 0.02989026115 * Round.cosh t| ≤ 2e-12

private theorem centered_dial :
    centered (Dial.center (A := K)).1.1 ∧ centered (Dial.center (A := K)).1.2 := by
  simp only [centered, Dial.center]
  ktrigbox

/-- Model slopes on ascent (sign positive), descent (negative). -/
private def region (t σ : K) : Prop :=
  |K.sin t + σ| ≤ 0.01 ∧
  |Round.cosh t - 2.5| ≤ 0.02 ∧
  |Round.sinh t + 2.5 * σ| ≤ 0.21

private theorem regions [GenericTheory] {q : Dial K} (hq : q ∈ Dial.box) :
    region q.1.1 1 ∧ region q.1.2 (-1) := by
  have m : q.1.1 ∈ Icc (-1.571) (-1.57) ∧ q.1.2 ∈ Icc 1.57 1.571 := by merid [hq]
  unfold region
  constructor
  · ktrigbox [m.1]
  · ktrigbox [m.2]

end
end Meridian

namespace Estimate

variable (h : f.Estimate dw)
include h

theorem targets : f.up.1 ∈ Icc (f.m^1955) (f.m^1945) ∧
    f.down.1 ∈ Icc (f.m^1955) (f.m^1945) := by
  merid h [h.y_high, h.y_low, h.step]

variable [GenericTheory]

private theorem samples {q : Dial K} (hq : q ∈ Dial.box) :
    (q.turn,q.1.1) ∈ f.window ∧ (q.turn,q.1.2) ∈ f.window := by
  merid h [hq]

private theorem center_spot {t} (ct : centered t)
    (ht : (Dial.center.turn,t) ∈ f.window)
    {z : Spot K} (y : z.1 ∈ Icc (f.m^1955) (f.m^1945)) (r : |z.2 - 0.005| ≤ 1e-13) :
    size (f.spot Dial.center.turn t - z) ≤ 5e-12 := by
  have s := h.shape ht
  merid h [ct.1, ct.2, y, r, center_value, s.y, s.r]

private theorem rate {p t σ} (hp : (p,t) ∈ f.window) (reg : region t σ)
    {u : Turn K} (hu : size u ≤ 1) (z : u.1 = 0) {a : K} (ha : |a| ≤ 1) :
    |(change f p t u a).1 - σ * a| ≤ 0.1 ∧
    |(change f p t u a).2 - 2.5 * (u.2.1 - σ * u.2.2)| ≤ 0.5 := by
  have d := h.drift hp.1 (abs_le.mp hp.2)
  have b := (h.shape hp).shift (show u ∈ f.steps by merid h [hu,z])
  constructor
  · merid h [ha, d.y', reg.1, z, b.y]
  · merid [hu, ha, d.vr, reg.2, b.r]

theorem helm : Helm f where
  sampleL hq := (h.samples hq).1
  sampleR hq := (h.samples hq).2
  residual := by
    have m := h.samples Helm.center
    merid [h.center_spot centered_dial.1 m.1 h.targets.1 h.up_R,
      h.center_spot centered_dial.2 m.2 h.targets.2 h.down_R]
  change hq w hw := by
    have unit : size ((0 : K), w.2) ≤ 1 ∧ |w.1.1| ≤ 1 ∧ |w.1.2| ≤ 1 := by merid [hw]
    have m := h.samples hq
    have r := regions hq
    merid [h.rate m.1 r.1 unit.1 rfl unit.2.1,
      h.rate m.2 r.2 unit.1 rfl unit.2.2]

variable [IntegrationTheory] [ArcTheory]

theorem box : f.dial ∈ Dial.box := (h.helm.shoots h).1

theorem core : f.core ∈ f.turns := h.helm.core h

end Estimate

/-! ### Hook tests -/

omit [Request] [Design] [Block] in
theorem Meridian.shoulder {y} (hy : y ∈ buffer) :
    K.sin y ∈ Icc 0.28 0.84 := by ktrigbox [hy]

theorem Estimate.reel [GenericTheory] [IntegrationTheory] [ArcTheory]
    (h : f.Estimate dw) : Reel f where
  core := h.core
  end_lo hy := by
    unfold Meridian.reel
    have d := h.drift h.core (show 0.5 ∈ interval by merid [])
    merid [shoulder hy, d.y, show 0.87 ≤ K.cos 0.5 by ktrigbox]
  end_hi hy := by
    unfold Meridian.reel
    have d := h.drift h.core (show 1.4 ∈ interval by merid [])
    merid [shoulder hy, d.y, show K.cos 1.4 ≤ 0.2 by ktrigbox]
  slope {t} ht := by
    have d := h.drift h.core (Reel.time_range ht)
    merid [d.y', d.vy, show 0.45 ≤ K.sin t by ktrigbox [ht]]

/-! ### First traces

On the whole span (so also through a little past the hits on
both sides), we stay in bounds. We give the same estimates
simultaneously for a little band of launch parameters. In
particular, Y stays positive; on either side it even controls
the remaining time to the respective endpoint.
-/

namespace Meridian

/-- Central band (a little thicker than the pencils we'll use). -/
@[sb_meridian_expand]
def central (f : Forge K) (p : Turn K) : Prop :=
  size (p - f.core) ≤ 4*f.breadth

omit [Request] [Design] [Block] in
private theorem outer_cosh {t : K} (ht : |t| ≤ 1.570797) :
    Round.cosh t ≤ 2.5093 := by ktrigbox [abs_le.mp ht]

end Meridian

namespace Estimate

variable [IntegrationTheory] [GenericTheory] [ArcTheory]
variable (h : f.Estimate dw)
include h

theorem times :
    f.dial.1.1 ∈ Icc (-1.5707969) (-1.570796) ∧
    f.dial.1.2 ∈ Icc 1.570796 1.5707969 := by
  merid [h.box]

theorem both : f.dial.1.1 ∈ f.span ∧ f.dial.1.2 ∈ f.span := by
  merid h [h.times]

theorem span_limit {t} (ht : t ∈ f.span) : |t| ≤ 1.570797 := by
  merid h [ht,h.times]

theorem duration : f.span ⊆ interval :=
  fun _ ht => abs_le.mp ((h.span_limit ht).trans (by norm_num))

omit [IntegrationTheory] [ArcTheory] in
theorem central_core : central f f.core := by
  unfold central
  rw [sub_self, Cart.size_zero]
  merid h []

private theorem central_params {p} (hp : central f p) :
    |p.1 - crown| ≤ f.m^994 ∧ |p.2.1 - 0.05010973885| ≤ 2e-9 ∧ |p.2.2| ≤ 2e-9 := by
  merid h [hp,h.box]

theorem center_turn {p} (hp : central f p) : p ∈ f.turns :=
  let s := h.central_params hp
  ⟨s.1, s.2.1.trans (by norm_num), s.2.2.trans (by norm_num)⟩

omit [GenericTheory] in
private theorem remaining {p} (hp : p ∈ f.turns)
    {t u} (ht : t ∈ interval) (hy : f.m^1956 ≤ f.Y p t)
    (hu : u ∈ uIcc 0 t) :
    f.m^1956 ≤ f.Y p u ∧ |t-u| ≤ 100 * f.Y p u := by
  have tu := uIcc_subset_Icc zero_time ht hu
  rcases le_total |u| 1 with l|r
  · -- Plenty of height here.
    merid h [ht, tu, (h.drift hp tu).y, cosine l]
  · -- On the tail we have definite slope out to the endpoint.
    obtain ⟨v,m,n,e⟩ := (h.time hp).fst.between ht tu
    have gain : 0.1 * |t-u| ≤ f.Y' p v * (u-t) := by
      rcases mem_uIcc.mp hu with ⟨a,b⟩|⟨b,a⟩
      · rw [uIcc_of_ge b] at n
        rw [abs_of_nonneg a] at r
        rw [abs_of_nonneg (sub_nonneg.mpr b)]
        merid [r,b,n.1,(h.slopes hp m).1]
      · rw [uIcc_of_le b] at n
        rw [abs_of_nonpos a] at r
        rw [abs_of_nonpos (sub_nonpos.mpr b)]
        merid [r,b,n.2,(h.slopes hp m).1]
    merid h [hy,e,gain]

/-- Just beyond an endpoint. -/
private theorem extension {p} (hp : central f p)
    {v t} (hv : v ∈ f.span) (hy : f.m^1955 ≤ f.Y f.core v)
    (ht : t ∈ f.span) (near : |t-v| ≤ 4*f.toe) :
    f.m^1956 ≤ f.Y p t := by
  have a := inside h.core (h.duration hv)
  have b := inside (h.center_turn hp) (h.duration ht)
  have small : size ((p,t) - (f.core,v)) ≤ 4*f.toe := by merid h [hp,near]
  have moved := (h.point.lip a b).trans
    (mul_le_mul_of_nonneg_left small (h.point.coin a).nc)
  merid h [moved,hy]

theorem high {p} (hp : central f p) {t} (ht : t ∈ f.span) :
    f.m^1956 ≤ f.Y p t := by
  have ends := (h.helm.shoots h).2
  have up : f.m^1955 ≤ f.Y f.core f.dial.1.1 := by merid [ends.1,h.targets.1.1]
  have down : f.m^1955 ≤ f.Y f.core f.dial.1.2 := by merid [ends.2,h.targets.2.1]
  rcases le_total t 0 with l|r
  · have m : f.dial.1.1 - 4*f.toe ∈ f.span := left_mem_Icc.mpr (ht.1.trans ht.2)
    have e := h.extension hp h.both.1 up m (by merid h [])
    exact (h.remaining (h.center_turn hp) (h.duration m) e
      (mem_uIcc_of_ge ht.1 l)).1
  · have m : f.dial.1.2 + 4*f.toe ∈ f.span := right_mem_Icc.mpr (ht.1.trans ht.2)
    have e := h.extension hp h.both.2 down m (by merid h [])
    exact (h.remaining (h.center_turn hp) (h.duration m) e
      (mem_uIcc_of_le r ht.2)).1

theorem left {p} (hp : central f p) {t u} (ht : t ∈ f.span)
    (hu : u ∈ uIcc 0 t) : |t-u| ≤ 100 * f.Y p u :=
  (h.remaining (h.center_turn hp) (h.duration ht) (h.high hp ht) hu).2

theorem trace {p} (hp : central f p) {t} (ht : t ∈ f.span) :
    f.Trace p t := by
  have a := h.duration ht
  have b := inside (h.center_turn hp) a
  have s := h.shape b
  have hol : HolAt (f.spot p) t := ⟨_,h.time_hol b le_rfl⟩
  have m := h.span_limit ht
  have r := (h.central_params hp).2
  have c := sinh_cosh a
  have e : f.m^980 ≤ 1e-7 := h.small.trans (by norm_num)
  have rad : |f.R p t - (0.08 - 0.02989026115 * Round.cosh t)| ≤ 1e-7 := by
    merid h [r, c, s.r]
  refine ⟨m.trans (by norm_num), s.reaches, s.frame, s.hol_pos, s.deriv,
    hol.fst, hol.snd, s.y.trans e, s.vy.trans e, rad, ?_, ⟨h.high hp ht,?_⟩, ?_⟩
  · merid h [r, c, s.vr]
  · merid h [s.y, center_value]
  · merid [rad, outer_cosh m, c.2.1]

/-- Tilt and its compensation identity. -/
theorem compensation :
    |f.tilt| ≤ 1 ∧
    (along f.vectorAt (f.core,0)).2 - f.tilt * (along f.vectorAt (f.core,0)).1 = 0 := by
  have t := (h.vector.ready.time h.core).speed zero_time
  have d := h.drift h.core zero_time
  have y : difZ (f.Y' f.core) 0 1 = _ := t.fst.difZ
  have r : difZ (f.R' f.core) 0 1 = _ := t.snd.difZ
  unfold Forge.tilt
  rw [r,y]
  merid [d.at_y (by norm_num), d.ar (by norm_num)]

theorem also {v : K} (hv : |v| ≤ 1e-6) :
    (f.core.1,f.core.2.1,v) ∈ f.turns :=
  ⟨h.core.1, h.core.2.1, hv.trans (by norm_num)⟩

theorem solved : f.Solved where
  box := h.box
  sky := (h.helm.shoots h).2.1
  ground := (h.helm.shoots h).2.2
  west := (h.origin h.core).west
  launch := (h.origin h.core).launch
  path _ := h.trace h.central_core
  seeds _ hv :=
    let o := h.origin (h.also hv)
    ⟨o.seed,o.west⟩
  tilt := h.compensation.1

end Estimate

/-! ### Separation

We now assume `Mirror`: reflect ascent to another descending
trajectory, with altered turn velocity but the same Y and R
at the turn. This is how to see through the errors in round
approximations here: the actual separation we need to see could be
**much** smaller than those errors.

Compare any two points on the arch, times `u ≤ t`:

`ΔR = γ * ΔY + ν * k`,

where γ lies between .005 and 1, ν is R velocity at the
turn, and k is comparable to t − u.

* Same side: immediate by cones on velocity (we can take k
  equal to t − u).
* Opposite: reflect the ascending point. Step along the
  descending arc as in the first case to choose γ. It remains
  to compare at equal times but different turn velocities.
  Fortunately the variation in turn velocity gives linear
  growth (bounded below, close enough to the round case)
  in R − γ Y.

With our endpoint constraints this forces ν strictly positive,
then separation throughout.
-/

namespace Meridian

section
omit [Request] [Design] [Block]

@[sb_meridian_expand]
abbrev angles := Icc (0.005 : K) 1

@[sb_meridian_expand]
def ν (f : Forge K) : K := f.core.2.2

@[sb_meridian_expand]
def offset (f : Forge K) (γ u t : K) :=
  (f.R f.core t - f.R f.core u) - γ * (f.Y f.core t - f.Y f.core u)

/-- Same-side projected difference. -/
def aligned (f : Forge K) (u t : K) : Prop :=
  ∃ γ ∈ angles, offset f γ u t = ν f * (t-u)

private theorem reverse {t u} (h : aligned f t u) : aligned f u t :=
  let ⟨_,m,e⟩ := h
  ⟨_,m,by merid [e]⟩

private theorem interpolate {x y z : K}
    (h : (x - 0.005*y ≤ z ∧ z ≤ x - 1*y) ∨
         (z ≤ x - 0.005*y ∧ x - 1*y ≤ z)) :
    ∃ γ ∈ angles, x - γ*y = z := by
  by_cases e : y = 0
  · exact ⟨1, by merid [], by merid [h,e]⟩
  · exact ⟨(x-z)/y, by merid [h,e], sub_eq_iff_eq_add'.mpr (by rw [div_mul_cancel₀ _ e]; ring)⟩

private theorem between {u t}
    (h : (offset f 0.005 u t ≤ ν f * (t-u) ∧ ν f * (t-u) ≤ offset f 1 u t) ∨
         (ν f * (t-u) ≤ offset f 0.005 u t ∧ offset f 1 u t ≤ ν f * (t-u))) :
    aligned f u t := interpolate h

def separated (f : Forge K) (u t : K) : Prop :=
  ∃ γ ∈ angles, ∃ k ∈ Icc (0.5 * (t-u)) (10 * (t-u)),
    offset f γ u t = ν f * k

private theorem of_aligned {u t} (ut : u ≤ t) (a : aligned f u t) : separated f u t :=
  let ⟨_,m,e⟩ := a
  ⟨_,m,_,by merid [ut],e⟩

@[sb_meridian_expand]
def impulse : Turn K := (0,0,1)

@[sb_meridian_expand]
def vary (f : Forge K) (v : K) : Turn K :=
  (f.core.1,f.core.2.1,v)

end

end Meridian

namespace Estimate

variable [IntegrationTheory] [GenericTheory] [ArcTheory]
variable (h : f.Estimate dw)
include h

theorem slow : |ν f| ≤ 1e-9 := by merid [h.box]

private theorem rate_mean {u t} (hu : u ∈ interval) (ht : t ∈ interval) (ut : u ≤ t) (γ) :
    ∃ v ∈ Icc u t, Meridian.slopes f f.core v ∧
      offset f γ u t = (f.R' f.core v - γ * f.Y' f.core v) * (t-u) := by
  obtain ⟨v,hv,m,e⟩ := ((h.time h.core).project γ).between hu ht
  rw [uIcc_of_le ut] at m
  exact ⟨_,m,h.slopes h.core hv,by merid [e]⟩

private theorem align {u t} (hu : u ∈ interval) (ht : t ∈ interval) (ut : u ≤ t)
    (side : 0 ≤ u ∨ t ≤ 0) : aligned f u t := by
  obtain ⟨a,m,l,p⟩ := h.rate_mean hu ht ut 0.005
  obtain ⟨b,n,r,q⟩ := h.rate_mean hu ht ut 1
  have d := sub_nonneg.mpr ut
  apply Meridian.between
  rw [p,q]
  rcases side with s|s
  · exact .inl ⟨mul_le_mul_of_nonneg_right (by merid [l, s.trans m.1]) d,
      mul_le_mul_of_nonneg_right (by merid [r, s.trans n.1]) d⟩
  · exact .inr ⟨mul_le_mul_of_nonneg_right (by merid [l, m.2.trans s]) d,
      mul_le_mul_of_nonneg_right (by merid [r, n.2.trans s]) d⟩

variable [TransferTheory] [FilterTheory]

private theorem linear_growth {γ} (hc : γ ∈ angles) {p} (hp : p ∈ f.turns)
    {t} (ht : t ∈ interval) :
    ∃ k ∈ Icc (0.9 : K) 3,
      (pulse f.pointAt impulse (p,t)).2 - γ * (pulse f.pointAt impulse (p,t)).1 = k * t := by
  have i : impulse ∈ f.steps := by merid h []
  obtain ⟨v,m,_,e⟩ := ((h.phase hp i).project γ).between zero_time ht
  rw [sub_zero,(h.origin hp).point_shift] at e
  simp only [impulse,mul_zero,sub_zero] at e
  refine ⟨_,?_,e⟩
  have s := (h.shape (inside hp m)).shift i
  merid h [hc, s.vr, s.vy, (sinh_cosh m).2]

private theorem compare_v {γ} (hc : γ ∈ angles) {v : K} (hv : |v| ≤ 1e-6)
    {w} (hw : w ∈ interval) :
    ∃ k ∈ Icc (0.9 : K) 3,
      (f.R f.core w - γ * f.Y f.core w) -
        (f.R (vary f v) w - γ * f.Y (vary f v) w) = k * w * (ν f - v) := by
  have b := h.slow.trans (by norm_num : (1e-9:K) ≤ 1e-6)
  have x : Trail (Icc (-1e-6) 1e-6) (fun a => (vary f a,w)) (fun _ => (impulse,0)) :=
    .pair (.pair (.const _) (.pair (.const _) .id)) (.const _)
  have y := h.point.ready.track x (fun _ m => inside (h.also (abs_le.mpr m)) hw)
  obtain ⟨a,m,_,e⟩ := (y.project γ).between (abs_le.mp hv) (abs_le.mp b)
  obtain ⟨k,l,g⟩ := h.linear_growth hc (h.also (abs_le.mpr m)) hw
  exact ⟨_,l,by rw [← g]; exact e⟩

theorem separation (mirror : f.Mirror) {u t}
    (hu : u ∈ f.span) (ht : t ∈ f.span) (ut : u ≤ t) :
    separated f u t := by
  have hi := h.duration ht
  by_cases side : 0 ≤ u ∨ t ≤ 0
  · exact of_aligned ut (h.align (h.duration hu) hi ut side)
  push Not at side
  obtain ⟨r,s,m⟩ := mirror
  have p : 0 ≤ -u*r := by merid [s,side.1]
  have w : -u*r ∈ interval := by merid [s,h.span_limit hu]
  have b : |-(ν f/r)| ≤ 1e-6 := by merid [s,h.slow]
  have aligned : aligned f (-u*r) t := by
    rcases le_total (-u*r) t with l|l
    · exact h.align w hi l (.inl p)
    · exact reverse (h.align hi w l (.inl side.2.le))
  obtain ⟨γ,g,e⟩ := aligned
  obtain ⟨k,kr,d⟩ := h.compare_v g b w
  rw [show k * (-u*r) * (ν f - -(ν f/r)) = ν f * (-u * (k * (r+1))) by
    have n : r ≠ 0 := by merid [s]
    field_simp; ring] at d
  refine ⟨_,g,t - u * (k*(r+1) - r), ?_, ?_⟩
  · have q : k*(r+1) - r ∈ Icc (0.5 : K) 10 := by merid [s,kr]
    merid [side,q]
  · have a : f.spot f.core u = f.spot (vary f (-(ν f/r))) (-u*r) :=
      m u hu side.1.le
    unfold offset
    have hy : f.Y f.core u = f.Y _ _ := congrArg Prod.fst a
    have hr : f.R f.core u = f.R _ _ := congrArg Prod.snd a
    rw [hr,hy]
    merid [e,d]

/-- Apply separation between the two targets to force ν strictly positive. -/
theorem velocity (mirror : f.Mirror) : f.d^s 610.2 ≤ ν f := by
  have t := h.times
  obtain ⟨γ,g,k,m,e⟩ := h.separation mirror h.both.1 h.both.2 (by merid [t])
  have bounds : k ∈ Icc (1 : K) 32 := by merid [m,t]
  have diff : f.down.2 - f.up.2 - γ * (f.down.1 - f.up.1) = ν f * k := by
    rw [← h.solved.sky, ← h.solved.ground]
    exact e
  merid h [diff, h.step, h.slant, g, bounds]

theorem ahead (mirror : f.Mirror) {u t} (hu : u ∈ f.span) (ht : t ∈ f.span)
    (ut : u ≤ t) :
    0.5 * f.d^s 610.2 * (t-u) ≤ f.R f.core t - f.R f.core u +
      |f.Y f.core t - f.Y f.core u| := by
  obtain ⟨γ,g,k,m,e⟩ := h.separation mirror hu ht ut
  have lower : 0.5 * f.d^s 610.2 * (t-u) ≤ offset f γ u t := by
    rw [e]
    merid h [m.1, ut, h.velocity mirror]
  merid [lower, g]

theorem apart (mirror : f.Mirror) {u t} (hu : u ∈ f.span) (ht : t ∈ f.span) :
    0.25 * f.d^s 610.2 * |t-u| ≤ size (f.spot f.core t - f.spot f.core u) := by
  rcases le_total u t with l|r
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    merid [h.ahead mirror hu ht l]
  · rw [abs_of_nonpos (sub_nonpos.mpr r)]
    merid [h.ahead mirror ht hu r]

end Estimate

/-!
## II. Sweeping out the switches

Pointwise area calculations, and single-pencil estimates.
See ADS rgeo; in particular, see the determinant sign
tests in *Resolving the turn*, and *Subdividing a free
side* (here with explicit choices of three copies). Assuming
the profile estimates (`Arch.Core.Meridian`) and,
where needed, reversibility (`Mirror`).

* Swept areas (`Meridian.sweep`) at core.
* Positive area for labeling direction (`line_area`),
  using tilt and positive turn velocity.
* Transfer to pencils; profiles with shifts (`needle`).
* Hook estimates, in particular comparing with other
  layers using separation and the profile (`Estimate.hook`).
* Sign patterns of sweep in directions between copies
  (`sweep_ad`, `sweep_ae`, `sweep_de`). Besides signs away
  from crossings, we get estimates on derivatives near
  crossings to ensure transversality. These are the
  linearized tests, before secant analysis.
-/

/-! ### Cross products and areas -/

namespace Meridian

section
omit [Request] [Design] [Block]

theorem cross_sub_left (x y z : Spot K) :
    cross (x-y) z = cross x z - cross y z := by merid []
theorem cross_add_left (x y z : Spot K) :
    cross (x+y) z = cross x z + cross y z := by merid []
theorem cross_add_right (x y z : Spot K) :
    cross x (y+z) = cross x y + cross x z := by merid []
theorem cross_smul_left (x y : Spot K) (a : K) :
    cross (a • x) y = a * cross x y := by merid []
theorem cross_smul_right (x y : Spot K) (a : K) :
    cross x (a • y) = a * cross x y := by merid []
theorem cross_flip (x y : Spot K) :
    cross x y = -cross y x := by merid []
theorem cross_self (x : Spot K) : cross x x = 0 := by merid []

variable [GenericTheory]

theorem bound_cross_of {x y : Spot K} {a b}
    (hx : size x ≤ a) (hy : size y ≤ b) : |cross x y| ≤ 2*a*b := by
  merid [hx,hy]

theorem bound_cross (x y : Spot K) : |cross x y| ≤ 2 * size x * size y :=
  bound_cross_of le_rfl le_rfl

theorem cross_change (x y a b : Spot K) :
    |cross x y - cross a b| ≤
      2 * size (x-a) * size y + 2 * size a * size (y-b) := by
  rw [show cross x y - cross a b = cross (x-a) y + cross a (y-b) by merid []]
  exact (abs_add_le ..).trans (add_le_add (bound_cross ..) (bound_cross ..))

end

section
variable (f : Forge K)

/-- Velocity and acceleration along the core. -/
def v0 (t : K) := f.vector f.core t
def a0 (t : K) := along f.vectorAt (f.core,t)

/-- Variations along the core. -/
def p0 (w : Turn K) (t : K) := pulse f.pointAt w (f.core,t)
def q0 (w : Turn K) (t : K) := pulse f.vectorAt w (f.core,t)

/-- Swept area and its derivative. -/
def sweep (w : Turn K) (t : K) := cross (v0 f t) (p0 f w t)
def sweep' (w : Turn K) (t : K) := cross (a0 f t) (p0 f w t) + cross (v0 f t) (q0 f w t)

end

attribute [sb_meridian_expand] v0 a0 p0 q0 sweep sweep'

end Meridian

namespace Estimate

variable (h : f.Estimate dw)
include h

variable [IntegrationTheory] [GenericTheory] [ArcTheory]

theorem sample {t} (ht : t ∈ interval) : (f.core,t) ∈ f.window :=
  inside h.core ht

theorem course_trace :
    Trail interval (v0 f) (a0 f) := h.vector.ready.time h.core

theorem cruise {t} (ht : t ∈ interval) :
    size (v0 f t) ≤ 1 ∧ size (a0 f t) ≤ (f.m^6)⁻¹ := by
  have d := h.drift h.core ht
  merid h [d.vy, d.vr, d.ay, (h.shape (h.sample ht)).ar]

theorem shift_limit {w} (hw : w ∈ f.steps) {t} (ht : t ∈ interval) :
    size (p0 f w t) ≤ 11 ∧ size (q0 f w t) ≤ 11 := by
  have s := (h.shape (h.sample ht)).shift hw
  merid h [hw, sinh_cosh ht, s.y, s.vy, s.r, s.vr]

theorem sweep_limit {w} (hw : w ∈ f.steps) {t} (ht : t ∈ interval) :
    |sweep f w t| ≤ 22 ∧ |sweep' f w t| ≤ (f.m^7)⁻¹ := by
  have v := h.cruise ht
  have s := h.shift_limit hw ht
  unfold sweep sweep'
  merid- h [bound_cross_of v.1 s.1, bound_cross_of v.2 s.1, bound_cross_of v.1 s.2]

section
variable [TransferTheory] [FilterTheory]

theorem pulse_trace {w} (hw : w ∈ f.steps) : Trail interval (p0 f w) (q0 f w) :=
  h.phase h.core hw

theorem sweep_trace {w} (hw : w ∈ f.steps) : Trail interval (sweep f w) (sweep' f w) :=
  h.course_trace.area (h.pulse_trace hw)

end

/-! ### Directions, copies

Three shifted pencils of rays, with labeling along
`f.line`, and inter-copy shifts determined by `f.step`.
First we check sizes of the perturbations of the core.
-/

theorem line_coords :
    f.line.1 = f.μ ∧ |f.line.2.1| ≤ f.μ ∧ f.line.2.2 = 1 :=
  ⟨rfl, by unfold line lineWith; merid h [h.solved.tilt], rfl⟩

theorem line_step :
    f.line ∈ f.steps := by merid h [h.line_coords]

theorem step_e_coords :
    (f.step .e).1 = -0.0000125 * f.μ ∧
    |(f.step .e).2.1 + 0.0000675| ≤ 1e-15 ∧ (f.step .e).2.2 = 0.0001 := by
  simp only [step, stepWith, lineWith]
  merid h [h.solved.tilt]

theorem step_coords (i : Copy) :
    |(f.step i).1| ≤ 0.01 * f.μ ∧
    (f.step i).2.1 ∈ Icc (-1) 0 ∧ |(f.step i).2.2| ≤ 0.0001 := by
  cases i with
  | e => merid h [h.step_e_coords]
  | a | d =>
    simp only [step, stepWith]
    merid h []

theorem step_step (i : Copy) :
    f.step i ∈ f.steps := by merid h [h.step_coords i]

theorem delta_step (i j : Copy) :
    f.step i - f.step j ∈ f.steps := by
  merid h [h.step_coords i, h.step_coords j]

theorem bent (i : Copy) {x} (hx : |x| ≤ f.breadth) :
    central f (f.bend i x) := by
  show central f (f.core + x • f.line + f.δ • f.step i)
  merid h [hx,h.line_step,h.step_step i]

theorem bent_sample (i : Copy) {x} (hx : |x| ≤ f.breadth) {t} (ht : t ∈ interval) :
    (f.bend i x,t) ∈ f.window :=
  inside (h.center_turn (h.bent i hx)) ht

/-! ### The line determinant

We need a strictly positive lower bound on the area
swept for the line direction.

Split into components:

* In `R − tilt * Y`, velocity changes with **quadratic**
  error from the value at turn (by choice of tilt). And the
  line variation in this component starts at zero and grows
  at a definite rate.
* In `Y`, velocity is comparable to -t. And the line variation
  is tiny, comparable near turn to μ.

So in the area, one term gives a definite t². On the other,
with the tiny multiplier, we can afford the quadratic error
in replacing velocity by its value at turn, known positive.
-/

variable [TransferTheory] [FilterTheory]

private theorem accel_combo {s} (hs : s ∈ interval) (near : |s| ≤ 1) :
    |(a0 f s).2 - f.tilt * (a0 f s).1| ≤ 2*f.m⁻¹*|s| := by
  have tr : Trail interval (a0 f)
      (fun t => along (along f.vectorAt) (f.core,t)) :=
    (h.vector.grad (0,1)).time h.core
  obtain ⟨t,m,l,e⟩ := (tr.project f.tilt).between zero_time hs
  rw [sub_zero, show (a0 f 0).2 - f.tilt * (a0 f 0).1 = 0 from h.compensation.2,
    sub_zero] at e
  rw [e,abs_mul]
  have j := (h.shape (h.sample m)).jerk
    (((absolute l).trans near).trans (by norm_num))
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  merid h [j,h.solved.tilt]

private theorem velocity_combo {t} (ht : t ∈ interval) :
    |(v0 f t).2 - f.tilt * (v0 f t).1 - ν f| ≤ 2*f.m⁻¹*t^2 := by
  rcases le_total 1 |t| with far|near
  · have z : 1 ≤ t^2 := by merid [far]
    merid h [(h.cruise ht).1, h.solved.tilt, h.slow, z]
  · obtain ⟨s,m,l,e⟩ := (h.course_trace.project f.tilt).between zero_time ht
    rw [sub_zero, show v0 f 0 = (0,ν f) from (h.origin h.core).vector] at e
    simp only [mul_zero, sub_zero] at e
    rw [e, abs_mul, ← sq_abs t, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((h.accel_combo m ((absolute l).trans near)).trans
        (mul_le_mul_of_nonneg_left (absolute l) (by merid- h [])))
      (abs_nonneg _)

private theorem line_combo {t} (ht : t ∈ interval) :
    ∃ k ∈ Icc (0.9 : K) 3,
      (p0 f f.line t).2 - f.tilt * (p0 f f.line t).1 = k * t := by
  obtain ⟨s,m,_,e⟩ := ((h.pulse_trace h.line_step).project f.tilt).between zero_time ht
  have o : p0 f f.line 0 = (f.μ, f.tilt * f.μ) := (h.origin h.core).point_shift _
  rw [o] at e
  simp only [sub_self, sub_zero] at e
  refine ⟨_,?_,e⟩
  have b := (h.shape (h.sample m)).shift h.line_step
  merid h [b.vy,b.vr,h.solved.tilt,h.line_coords,sinh_cosh m]

omit [TransferTheory] [FilterTheory] in
private theorem line_first {t} (ht : t ∈ interval) :
    |(p0 f f.line t).1| ≤ 2*f.μ ∧
    0.5*f.μ - t^2 ≤ (p0 f f.line t).1 := by
  have b := ((h.shape (h.sample ht)).shift h.line_step).y
  rw [h.line_coords.1] at b
  have u : |(p0 f f.line t).1| ≤ 2*f.μ := by merid h [b]
  refine ⟨u,?_⟩
  rcases le_total |t| 1 with near|far
  · merid h [b,cosine near]
  · merid- h [u,far]

theorem line_area (mirror : f.Mirror) {t} (ht : t ∈ interval) :
    f.d^s 610.8 ≤ sweep f f.line t := by
  obtain ⟨k,m,e⟩ := h.line_combo ht
  -- Definite t² term.
  have g : 0.3*t^2 ≤ -(v0 f t).1 * (k*t) := by
    have u : 0.4*t^2 ≤ -(v0 f t).1 * t := by merid [(h.slopes h.core ht).1]
    merid- [m,u]
  -- ν term, also positive.
  have a := h.line_first ht
  have d := h.velocity mirror
  have g₀ : 0.5*f.μ*ν f - 0.01*t^2 ≤ (p0 f f.line t).1 * ν f := by
    have pos : 0 ≤ ν f := by merid- h [d]
    merid- h [h.slow, mul_le_mul_of_nonneg_right a.2 pos]
  -- Quadratic error.
  have err : |(p0 f f.line t).1 * ((v0 f t).2 - f.tilt * (v0 f t).1 - ν f)| ≤ 0.01*t^2 := by
    merid- h [a.1,h.velocity_combo ht]
  rw [← e] at g
  unfold sweep cross
  merid- h [g,g₀,err,d]

end Estimate

namespace Meridian

omit [Request] [Design] [Block] in
theorem pulse_add [ArcTheory] {F : ShotPt K → Spot K} {x} (h : HolAt F x)
    (a b : K) (u v : Turn K) :
    pulse F (a • u + b • v) x = a • pulse F u x + b • pulse F v x := by
  unfold pulse
  rw [show ((a • u + b • v,0) : ShotPt K) = a • (u,0) + b • (v,0) by
        exact Prod.ext rfl (by simp),
      h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul]

theorem bend_shift (f : Forge K) (i : Copy) (x) :
    f.bend i x - f.core = x • f.line + f.δ • f.step i := by
  show f.core + x • f.line + f.δ • f.step i - f.core = _
  rw [add_assoc, add_sub_cancel_left]

end Meridian

/-! ### Single ray estimates -/

namespace Estimate

variable [IntegrationTheory] [GenericTheory] [ArcTheory]
variable (h : f.Estimate dw)
include h

private theorem pulse_line {t} (ht : t ∈ interval) {p} (hp : (p,t) ∈ f.window) :
    size (pulse f.pointAt f.line (p,t) - (0,Round.sinh t)) ≤ 1e-7 := by
  have s := (h.shape hp).shift h.line_step
  merid h [s.y,s.r,h.line_coords,sinh_cosh ht]

private theorem pulse_step {t} (ht : t ∈ interval) {p} (hp : (p,t) ∈ f.window) (i : Copy) :
    size (pulse f.pointAt (f.step i) (p,t)) ≤ 10 := by
  have s := (h.shape hp).shift (h.step_step i)
  merid h [s.y,s.r,h.step_coords i,sinh_cosh ht]

omit h [Request] [Design] [Block] in
private theorem offset_bound {F} (r : Ready f F)
    {p q t} (u : (p,t) ∈ f.window) (w : (q,t) ∈ f.window) {z : Spot K} {c}
    (d : ∀ b, (b,t) ∈ f.window → size (pulse F (q-p) (b,t) - z) ≤ c) :
    size (F (q,t) - F (p,t) - z) ≤ c := by
  have m : MapsTo (fun a => (p + a • (q-p), t)) (Icc (0:K) 1) f.window :=
    fun _ ha => ⟨(segment u w ha).1,u.2⟩
  have a := r.track (.pair (.affine ..) (.const _)) m
  rw [sub_right_comm]
  simpa only [one_smul, zero_smul, add_sub_cancel, add_zero, zero_add, sub_zero] using
    (a.sub (.affine 0 z)).size_unit (fun _ ha => d _ (m ha))

/-- Integrate in turn parameters. Though there are two
small scales we can follow just one segment; subtract off the
known model change from core. -/
theorem profile (i : Copy) {x} (hx : |x| ≤ f.breadth) {t} (ht : t ∈ interval) :
    size (f.lineSpot i x t - f.spot f.core t - (0,x * Round.sinh t)) ≤
      1e-7 * |x| + 10*f.δ := by
  let z : Spot K := (0,Round.sinh t)
  rw [← show x • z = (0,x * Round.sinh t) from Prod.ext (by simp [z]) rfl]
  refine offset_bound h.point.ready (h.sample ht) (h.bent_sample i hx ht) (fun p n => ?_)
  rw [bend_shift, pulse_add (h.point.ready.hol n), add_sub_right_comm, ← smul_sub]
  refine (Cart.size_add_le ..).trans ?_
  rw [Cart.size_smul,Cart.size_smul]
  have mn : 0 ≤ f.δ := by merid- h []
  rw [abs_of_nonneg mn, mul_comm 10, mul_comm (1e-7:K)]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.pulse_line ht n) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h.pulse_step ht n i) mn)

omit h [IntegrationTheory] [GenericTheory] [ArcTheory] [Request] [Design] [Block] in
private theorem affine_map (a b c : Turn K) (z : Spot K) :
    HolAt (fun y : Spot K => (a + y.1 • b + c, y.2)) z :=
  .pair (.add (.add (.const _) (.smul HolAt.id.fst (.const _))) (.const _)) HolAt.id.snd

private theorem hol (i : Copy) {x} (hx : |x| ≤ f.breadth) {t} (ht : t ∈ interval) :
    HolAt (Function.uncurry (f.lineSpot i)) (x,t) := by
  have m := h.point.ready.hol (h.bent_sample i hx ht)
  have a : HolAt (fun z : Spot K => (f.bend i z.1, z.2)) (x,t) :=
    affine_map f.core f.line (f.δ • f.step i) _
  exact HolAt.comp (f:=fun z : Spot K => (f.bend i z.1,z.2)) (g:=f.pointAt) m a

theorem direction (i : Copy) {x} (hx : |x| ≤ f.breadth) {t} (ht : t ∈ interval) :
    f.lineDir i x t = pulse f.pointAt f.line (f.bend i x,t) := by
  have m := h.point.ready.hol (h.bent_sample i hx ht)
  have a : HasDifZ (fun b => f.core + b • f.line) x 1 f.line :=
    (Trail.affine f.core f.line).speed (mem_univ _)
  have b : HasDifZ (fun b => (f.bend i b,t)) x 1 (f.line,0) :=
    .pair ((a.add (.const _)).congr_value (add_zero _)) (.const _)
  exact (b.comp m).difZ

/-- A central bend shifts the data only within the pencil scale. -/
theorem shift_size (i : Copy) {x} (hx : |x| ≤ f.breadth) (t : K) :
    size ((f.bend i x,t) - (f.core,t)) ≤ 4*f.breadth := by
  rw [BigZ.size_prod, Prod.fst_sub, Prod.snd_sub, sub_self, Cart.size_zero]
  exact max_le (h.bent i hx) (by merid- h [])

theorem near_velocity (i : Copy) {x} (hx : |x| ≤ f.breadth) {t} (ht : t ∈ interval) :
    size (f.lineVel i x t - v0 f t) ≤ f.d^s 616.9 :=
  (h.vector.lip (h.sample ht) (h.bent_sample i hx ht)).trans (by
    merid- h [h.shift_size i hx t])

theorem near_spot (i : Copy) {x} (hx : |x| ≤ f.breadth) {t} (ht : t ∈ interval) :
    size (f.lineSpot i x t - f.spot f.core t) ≤ f.d^s 616.9 :=
  (h.point.lip (h.sample ht) (h.bent_sample i hx ht)).trans (by
    merid- h [h.shift_size i hx t])

variable [TransferTheory] [FilterTheory]

theorem near_dir (i : Copy) {x} (hx : |x| ≤ f.breadth) {t} (ht : t ∈ interval) :
    size (f.lineDir i x t - p0 f f.line t) ≤ f.d^s 616.9 := by
  rw [h.direction i hx ht]
  refine (h.point.grad_lip (h.sample ht) (h.bent_sample i hx ht) (f.line,0)).trans ?_
  have u : size (f.line,(0:K)) ≤ 2 := by merid [h.line_step.1]
  merid- h [h.shift_size i hx t, u, Cart.size_nonneg (f.line,(0:K))]

/-- Transfer strict positivity of the area out to the pencils. -/
theorem area (mirror : f.Mirror) (i : Copy) {x} (hx : |x| ≤ f.breadth)
    {t} (ht : t ∈ interval) :
    f.d^s 610.9 ≤ cross (f.lineVel i x t) (f.lineDir i x t) := by
  have e := h.near_velocity i hx ht
  have a := h.near_dir i hx ht
  have b : size (f.lineDir i x t) ≤ 12 := by
    have z := Cart.size_add_le (f.lineDir i x t - p0 f f.line t) (p0 f f.line t)
    rw [sub_add_cancel] at z
    merid- h [a,z,(h.shift_limit h.line_step ht).1]
  have d := h.line_area mirror ht
  unfold sweep at d
  merid- h [cross_change (f.lineVel i x t) (f.lineDir i x t) (v0 f t) (p0 f f.line t),
    a,b,d,e,(h.cruise ht).1, Cart.size_nonneg (v0 f t), Cart.size_nonneg (f.lineDir i x t)]

theorem needle (mirror : f.Mirror) (i : Copy) {x} (hx : |x| ≤ f.breadth)
    {t} (ht : t ∈ f.span) :
    f.Needle i x t :=
  have m := h.duration ht
  have a := h.area mirror i hx m
  ⟨h.trace (h.bent i hx) ht, h.hol i hx m, (show f.d^s 611 ≤ _ by merid- h [a]),
    (h.direction i hx m).symm ▸ h.pulse_line m (h.bent_sample i hx m), h.profile i hx m⟩

end Estimate

/-! ### Reading at a shoulder

By profile, R changes from core by label × sinh, up to
a small error. And Y changes by just the small error.
This allows using the reference graph on descent: if
Y matches closely enough we can still read R relative
to the graph this way (with a slightly bigger error).

But on ascent, when Y matches, R is far below the graph
by core separation.
-/

namespace Estimate

variable [IntegrationTheory] [GenericTheory] [ArcTheory]
variable (h : f.Estimate dw)
include h

private theorem shoulder_compare {t u : K} (ht : t ∈ interval) (hu : u ∈ mouth)
    (desc : 0 ≤ t) (low : f.Y f.core t ≤ 0.85) :
    |f.R f.core t - f.R f.core u| ≤ |f.Y f.core t - f.Y f.core u| := by
  have lo : 0.4 ≤ t := by
    by_contra! bad
    have z : 0.9 ≤ K.cos t := by ktrigbox [And.intro desc bad.le]
    merid [z,(h.drift h.core ht).y,low]
  obtain ⟨a,m,l,e⟩ := (h.time h.core).fst.between (Reel.time_range hu) ht
  obtain ⟨b,n,_,d⟩ := (h.time h.core).snd.between (Reel.time_range hu) ht
  change f.R f.core t - f.R f.core u = f.R' f.core b * _ at d
  change f.Y f.core t - f.Y f.core u = f.Y' f.core a * _ at e
  rw [d,e,abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_right ((h.drift h.core n).vr.trans ?_) (abs_nonneg _)
  have p : 0.4 ≤ a := by merid [lo,l,hu]
  merid [p,(h.slopes h.core m).1]

variable [TransferTheory] [FilterTheory] [ElemTheory]

theorem hook (mirror : f.Mirror) : f.Hook dw where
  lifts := h.reel.lifts h
  hol hy := by
    have cost : 0 ≤ fee dw 607 ∧ fee dw 604 ≤ fee dw 607 := by
      unfold fee
      have u : 0 ≤ dw := h.now.elim (fun q => q.ge) (fun q => zero_le_one.trans q.ge)
      exact ⟨mul_nonneg u (Nat.cast_nonneg _), mul_le_mul_of_nonneg_left (by price []) u⟩
    exact h.reel.hol h cost.1 cost.2 (by merid [hy])
  curve := h.reel.curve h
  compare i {y x t} hy hx ht match_y := by
    obtain ⟨u,m,e,_⟩ := h.reel.curve h hy
    have n := h.duration ht
    have near := h.near_spot i hx n
    have low : f.Y f.core t ≤ 0.85 := by
      merid h [near, match_y, shoulder (Reel.angle_range hy)]
    constructor
    · intro desc
      merid h [e, h.profile i hx n, match_y, h.shoulder_compare n m desc low]
    · intro ascend
      have p : u ∈ f.span := by merid h [m,h.times]
      merid h [m, ascend, e, near, match_y, h.ahead mirror ht p (by merid [m,ascend])]

end Estimate

/-! ### Changes of exposure

To see the desired switches between copies, apply the sweep
functional at the core to directions **between** pencils.
Recall that positive area for a shift means positive equivalent
label (moving along a pencil to larger labels also makes
positive area). Thus when two outer faces are compared at
a common point, we can read off the ordering from the sign.
And near a crossing we'll use also a *derivative* bound.

Here are the sign calculations at the linearized level, for
a later secant argument.
-/

namespace Meridian

/-- Sign pattern for AD and AE. -/
def falling (f : Forge K) (w : Turn K) (t l r : K) : Prop :=
  (t ≤ l → f.d^s 615.1 ≤ sweep f w t) ∧
  (r ≤ t → sweep f w t ≤ -(f.d^s 615.1)) ∧
  (|sweep f w t| < f.d^s 615.1 → sweep' f w t ≤ -1e-6)

/-- Sign pattern for DE. -/
def rising_falling (f : Forge K) (w : Turn K) (t : K) : Prop :=
  (-2*f.tip ≤ t → t ≤ 0.81 → f.d^s 615.1 ≤ sweep f w t) ∧
  ((t ≤ -0.01 ∨ 0.83 ≤ t) → sweep f w t ≤ -(f.d^s 615.1)) ∧
  (|sweep f w t| < f.d^s 615.1 → t < 0 → 1e-6 ≤ sweep' f w t) ∧
  (|sweep f w t| < f.d^s 615.1 → 0 ≤ t → sweep' f w t ≤ -1e-6)

section
omit [Request] [Design] [Block]

theorem cosh_wins {t} (ht : t ∈ interval) :
    |Round.sinh t| + 0.1 ≤ Round.cosh t := by
  have ok : ExpOK 2 := by simpa only [map_ofNat] using ExpOK.real 2
  have e : (Round.cosh t - Round.sinh t) * (Round.cosh t + Round.sinh t) = 1 := by
    have z : K.exp t * K.exp (-t) = 1 := by
      rw [← K.exp_add (ok.of_le (by merid [ht])) (ok.of_le (by merid [ht])),
        add_neg_cancel, K.exp_zero]
    unfold Round.cosh Round.sinh
    merid [z]
  merid [e,sinh_cosh ht]

private theorem factor {x t c r : K} (r0 : 0 ≤ r)
    (h : |x + c*t| ≤ r * |t|) :
    ∃ y, |y - c| ≤ r ∧ x = -y*t := by
  by_cases z : t = 0
  · exact ⟨c, by rwa [sub_self, abs_zero], by merid [h,z]⟩
  · refine ⟨-(x/t), ?_, by rw [neg_neg,div_mul_cancel₀ _ z]⟩
    rw [show -(x/t) - c = -((x+c*t)/t) by rw [add_div,mul_div_cancel_right₀ _ z]; ring, abs_neg, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr z)).mpr h

end
end Meridian

namespace Estimate

variable [IntegrationTheory] [GenericTheory] [ArcTheory]
variable (h : f.Estimate dw)
include h

/-- The two small vertical components of a variation. -/
theorem thin {w} (hw : w ∈ f.steps) {t} (ht : t ∈ interval) :
    |(p0 f w t).1| ≤ 3*f.μ ∧ |(q0 f w t).1| ≤ 3*f.μ := by
  have b := (h.shape (h.sample ht)).shift hw
  merid h [hw.2, b.y, b.vy]

private theorem slopes0 {t} (ht : t ∈ interval) :
    ∃ y ∈ Icc (0.4 : K) 1.1, (v0 f t).1 = -y*t ∧
      ∃ z ∈ Icc (0 : K) 1, (v0 f t).2 - ν f = -z*t :=
  let s := h.slopes h.core ht
  let ⟨_,a,b⟩ := factor (by norm_num) s.1
  let ⟨_,c,d⟩ := factor (by norm_num) s.2
  ⟨_,by merid- [a],b,_,by merid- [c],d⟩

/-- Derivative check when we're around a putative switch.
Basically we can just differentiate the leading term, dropping
the product of radial velocity with tiny vertical variation. -/
private theorem lead' {w} (hw : w ∈ f.steps) {t} (ht : t ∈ interval)
    (near : |t| ≤ 1) :
    ∃ y ∈ Icc (0.4 : K) 1.1, ∃ c ∈ Icc (0.5 : K) 1.01,
      |sweep' f w t - (c * (p0 f w t).2 + (y*t) * (q0 f w t).2)| ≤ 1e-12 := by
  have d := h.drift h.core ht
  have ar : (a0 f t).2 ∈ Icc (-0.08) (-0.029) := d.ar (near.trans (by norm_num))
  have vr : |(v0 f t).2| ≤ 0.1 := d.vr
  obtain ⟨_,a,b,_⟩ := h.slopes0 ht
  refine ⟨_,a,-(a0 f t).1,by merid [d.at_y near],?_⟩
  unfold sweep' cross
  rw [b]
  merid- h [ar, vr, h.thin hw ht]

variable [TransferTheory] [FilterTheory]

/-- Sweep = turn value plus linear behavior. After
taking out a factor t, the coefficient is basically a
definite positive multiple of the radial variation. -/
private theorem lead {w} (hw : w ∈ f.steps) {t} (ht : t ∈ interval) :
    ∃ y ∈ Icc (0.4 : K) 1.1, ∃ z, |z - y * (p0 f w t).2| ≤ 1e-12 ∧
      sweep f w t = ν f * w.1 + t*z := by
  obtain ⟨y,a,b,k,m,n⟩ := h.slopes0 ht
  -- Small vertical variation with known starting value
  -- and small derivative.
  have o : (p0 f w 0).1 = w.1 :=
    congrArg Prod.fst ((h.origin h.core).point_shift _)
  obtain ⟨u,l,_,e⟩ := (h.pulse_trace hw).fst.between zero_time ht
  rw [o,sub_zero] at e
  refine ⟨_,a,y * (p0 f w t).2 + ν f * (q0 f w u).1 - k * (p0 f w t).1, ?_, ?_⟩
  · merid- h [(h.thin hw l).2,(h.thin hw ht).1,m,h.slow]
  · unfold sweep cross
    rw [b,sub_eq_iff_eq_add.mp n,sub_eq_iff_eq_add.mp e]
    merid- []

/-! #### A against D or E

The coefficient always gives a definite negative. A against D
has zero sweep at turn. A against E has a (small) positive value,
moving the switch to descent.
-/

private theorem drops {w} (hw : w ∈ f.steps)
    (x : w.2.1 ∈ Icc (-1) (-0.99)) (v : |w.2.2| ≤ 0.0001)
    {l r} (lim : -0.01 ≤ l ∧ r ≤ 0.01)
    (turn : ∀ z ∈ Icc (-4 : K) (-0.3),
      f.d^s 615.1 ≤ ν f * w.1 + l*z ∧ ν f * w.1 + r*z ≤ -(f.d^s 615.1))
    {t} (ht : t ∈ interval) : falling f w t l r := by
  have sh := (h.shape (h.sample ht)).shift hw
  have p : (p0 f w t).2 ∈ Icc (-3) (-0.9) := by merid [x,v,sh.r,sinh_cosh ht]
  obtain ⟨_,a,z,b,e⟩ := h.lead hw ht
  have down : z ∈ Icc (-4 : K) (-0.3) := by merid- [a,b,p]
  have neg : z ≤ 0 := down.2.trans (by norm_num)
  have d := turn z down
  have left (u : t ≤ l) : f.d^s 615.1 ≤ sweep f w t := by
    rw [e]
    exact d.1.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right u neg))
  have right (u : r ≤ t) : sweep f w t ≤ -(f.d^s 615.1) := by
    rw [e]
    exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right u neg)).trans d.2
  refine ⟨left,right,fun small => ?_⟩
  have m : |t| ≤ 0.01 :=
    let k := abs_lt.mp small
    abs_le.mpr ⟨lim.1.trans (le_of_not_ge (fun g => k.2.not_ge (left g))),
      (le_of_not_ge (fun g => k.1.not_ge (right g))).trans lim.2⟩
  obtain ⟨y,c,_,u,d⟩ := h.lead' hw ht (m.trans (by norm_num))
  have yt : |y*t| ≤ 0.02 := by merid- [c,m]
  have q : |(q0 f w t).2| ≤ 11 := by merid [(h.shift_limit hw ht).2]
  generalize y*t = z at yt d
  merid- [p,yt,q,u,d]

omit [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] h
    [Request] [Design] [Block] in
theorem fixed_steps :
    f.step .a = (0,-1,0) ∧ f.step .d = 0 := ⟨rfl,rfl⟩

theorem sweep_ad {t} (ht : t ∈ interval) :
    falling f (f.step .a - f.step .d) t (-f.tip) f.tip := by
  have u := h.delta_step .a .d
  rw [fixed_steps.1,fixed_steps.2,sub_zero] at u ⊢
  refine h.drops u (by merid []) (by merid []) (by merid- h []) (fun z m => ?_) ht
  merid h [m]

private theorem height (mirror : f.Mirror) :
    ν f * (-(f.step .e).1) ∈ Icc (10 * f.tip) 1e-13 := by
  rw [h.step_e_coords.1]
  merid- h [h.slow,h.velocity mirror]

theorem sweep_ae (mirror : f.Mirror) {t} (ht : t ∈ interval) :
    falling f (f.step .a - f.step .e) t (2*f.tip) 0.01 := by
  have u := h.delta_step .a .e
  rw [fixed_steps.1] at u ⊢
  refine h.drops u (by merid [h.step_e_coords.2.1]) (by merid [h.step_e_coords.2.2])
    (by merid- h []) (fun z m => ?_) ht
  simp only [Prod.fst_sub,zero_sub]
  merid- h [m,h.height mirror]

/-! #### D against E

Again a tiny positive sweep at turn. Now the radial
variation of interest is roughly

`0.0001 * (0.675 * cosh t - sinh t)`.

Positive up to about time 0.82, then negative. So
DE switch once very close to turn, once in (.81,.83).
These are both simple switches; near the second one,
what counts is that this variation is decreasing.
-/

section
omit [TransferTheory] [FilterTheory]

private theorem stages (w : Turn K) (hw : w ∈ f.steps)
    (x : |w.2.1 - 0.0000675| ≤ 1e-15) (v : w.2.2 = -0.0001)
    {t} (ht : t ∈ interval) :
    (q0 f w t).2 ≤ -3e-5 ∧
    |(p0 f w t).2| ≤ 0.001 ∧
    |(p0 f w t).2 - (0.0000675*Round.cosh t - 0.0001*Round.sinh t)| ≤ 1e-12 := by
  have sh := (h.shape (h.sample ht)).shift hw
  merid [x,v,sh.vr,sh.r,sinh_cosh ht,cosh_wins ht]

end

private theorem markers (w : Turn K) (hw : w ∈ f.steps)
    (x : |w.2.1 - 0.0000675| ≤ 1e-15) (v : w.2.2 = -0.0001)
    {t} (ht : t ∈ interval) :
    (t ≤ 0 → 5e-5 ≤ (p0 f w t).2) ∧
    (t ≤ 0.81 → 5e-7 ≤ (p0 f w t).2) ∧
    (0.81 ≤ t → (p0 f w t).2 ≤ 1e-6) ∧
    (0.83 ≤ t → (p0 f w t).2 ≤ -5e-7) := by
  have g (a) (m : a ∈ interval) := h.stages w hw x v m
  have d : AntitoneOn (fun a => (p0 f w a).2) interval := by
    intro a ha b hb hab
    obtain ⟨_,m,_,e⟩ := (h.pulse_trace hw).snd.between ha hb
    exact sub_nonpos.mp (e.le.trans (mul_nonpos_of_nonpos_of_nonneg
      ((g _ m).1.trans (by norm_num)) (sub_nonneg.mpr hab)))
  have at0 : (p0 f w 0).2 = w.2.1 :=
    congrArg Prod.snd ((h.origin h.core).point_shift w)
  have l : 0.81 ∈ interval := by merid- []
  have r : 0.83 ∈ interval := by merid- []
  have left : (p0 f w 0.81).2 ∈ Icc 5e-7 1e-6 := by
    have u : 0.0000675*Round.cosh 0.81 - 0.0001*Round.sinh 0.81 ∈ Icc 6e-7 9e-7 := by ktrigbox
    merid- [u,(g _ l).2.2]
  have right : (p0 f w 0.83).2 ≤ -5e-7 := by
    have u : 0.0000675*Round.cosh 0.83 - 0.0001*Round.sinh 0.83 ≤ -6e-7 := by ktrigbox
    merid- [u,(g _ r).2.2]
  exact ⟨fun a => le_trans (by merid- [at0,x]) (d ht zero_time a),
    fun a => left.1.trans (d ht l a),
    fun a => (d l ht a).trans left.2,
    fun a => (d r ht a).trans right⟩

private theorem twice (w : Turn K) (hw : w ∈ f.steps)
    (x : |w.2.1 - 0.0000675| ≤ 1e-15) (v : w.2.2 = -0.0001)
    (high : ν f * w.1 ∈ Icc (10 * f.tip) 1e-13)
    {t} (ht : t ∈ interval) : rising_falling f w t := by
  obtain ⟨q,p,_⟩ := h.stages w hw x v ht
  obtain ⟨large,pos,switch,neg⟩ := h.markers w hw x v ht
  obtain ⟨_,a,z,b,e⟩ := h.lead hw ht
  have up (l : t ≤ 0.81) : z ∈ Icc 1e-7 1 := by merid- [a,b,pos l,p]
  have yes (l : -2*f.tip ≤ t) (r : t ≤ 0.81) :
      f.d^s 615.1 ≤ sweep f w t := by
    merid- h [l,e,high.1,up r]
  have no (out : t ≤ -0.01 ∨ 0.83 ≤ t) :
      sweep f w t ≤ -(f.d^s 615.1) := by
    rcases out with l|r
    · merid- h [l,e,high.2,(up (l.trans (by norm_num))).1]
    · have d : z ≤ -1e-7 := by merid- [a,b,neg r]
      merid- h [d,r,e,high.2]
  refine ⟨yes,no,fun little neg_t => ?_,fun little nn => ?_⟩
  · -- First switch; derivative positive.
    have close : -0.01 ≤ t := le_of_not_ge fun g =>
      (abs_lt.mp little).1.not_ge (no (.inl g))
    obtain ⟨y,c,_,m,d⟩ := h.lead' hw ht (by merid- [neg_t,close])
    have yt : y*t ≤ 0 := by merid- [c,neg_t]
    generalize y*t = j at yt d
    merid- [yt,m,d,q,large neg_t.le]
  · -- Second switch; derivative negative.
    have l : 0.81 ≤ t := le_of_not_ge fun g =>
      (abs_lt.mp little).2.not_ge (yes (by merid- h [nn]) g)
    have r : t ≤ 0.83 := le_of_not_ge fun g =>
      (abs_lt.mp little).1.not_ge (no (.inr g))
    obtain ⟨y,c,_,m,d⟩ := h.lead' hw ht (by merid- [l,r])
    have yt : 0.3 ≤ y*t := by merid- [c,l]
    generalize y*t = j at yt d
    merid- [yt,m,d,q,switch l]

theorem sweep_de (mirror : f.Mirror) {t} (ht : t ∈ interval) :
    rising_falling f (f.step .d - f.step .e) t := by
  have w := h.delta_step .d .e
  rw [fixed_steps.2,zero_sub] at w ⊢
  exact h.twice _ w (by merid [h.step_e_coords.2.1]) (by merid [h.step_e_coords.2.2])
    (h.height mirror) ht

end Estimate

/-!
## III. Meridian separation and crossings

Here we go from linearized area and sign tests
to estimates on pairs of actual rays — robust crossings,
angle, metric separation. This finishes `MeridianTheory`.

We treat both single-pencil and inter-pencil separation by
one secant analysis.

* For a nontrivial pair, scale the time difference, label
  difference and inter-pencil shift to a unit vector (`a,b,c`).
* If the difference of the two meridian points is very small
  on that scale, then so is a **linearization at core**.
  Indeed we first get that the times are close, by the
  core separation theorem itself.
* But the two directions for time and label are linearly
  independent, quantitatively. So c cannot be too small.
  This already gives single-pencil inverse Lipschitz.
* For points nearly meeting between pencils we also get the
  signs. Large signed sweep gives a strict label ordering.
  And when labels also nearly agree, the derivative of sweep
  feeds directly into transversality of velocities.
* Angle separation, i.e. separation of headings, including
  at near meetings with different labels, via the round
  Jacobi profiles.
-/

namespace Meridian

/-- inter-pencil step size -/
def tax (f : Forge K) (i j : Copy) := if i = j then 0 else f.δ

/-- A secant with unusually small change of meridian position.
Includes also the tighter bound in the case of distinct
copies, our crossing tolerance. The normalization scale F
is the sum of absolute values of steps in three directions. -/
structure Secant (f : Forge K) (dw : ℝ) (i j : Copy) (x y t u F a b c : K) : Prop where
  h : f.Estimate dw
  mirror : f.Mirror
  hx : |x| ≤ f.breadth
  hy : |y| ≤ f.breadth
  ht : t ∈ f.span
  hu : u ∈ f.span
  pos : 0 < F
  scale : F = |x-y| + |t-u| + tax f i j
  time : F * a = t-u
  label : F * b = x-y
  step : F * c = tax f i j
  near : size (f.lineSpot i x t - f.lineSpot j y u) ≤ f.d^s 614 * F
  tight : i ≠ j → size (f.lineSpot i x t - f.lineSpot j y u) ≤ f.d^s 623

namespace Secant

variable {i j : Copy} {x y t u F a b c : K}

theorem start (h : f.Estimate dw) (mirror : f.Mirror)
    (hx : |x| ≤ f.breadth) (hy : |y| ≤ f.breadth) (ht : t ∈ f.span) (hu : u ∈ f.span)
    (scale : F = |x-y| + |t-u| + tax f i j) (pos : 0 < F)
    (near : size (f.lineSpot i x t - f.lineSpot j y u) ≤ f.d^s 614 * F)
    (tight : i ≠ j → size (f.lineSpot i x t - f.lineSpot j y u) ≤ f.d^s 623) :
    ∃ a b c, Secant f dw i j x y t u F a b c :=
  have slope (w : K) : F * (w / F) = w := by rw [mul_div_cancel₀ w pos.ne']
  ⟨_,_,_,h,mirror,hx,hy,ht,hu,pos,scale,slope _,slope _,slope _,near,tight⟩

/-- Inter-pencil direction between our two copies. -/
def diff (_z : Secant f dw i j x y t u F a b c) : Turn K := f.step i - f.step j

variable (z : Secant f dw i j x y t u F a b c)
include z

theorem toll : tax f i j ∈ Icc 0 f.δ := by
  unfold tax
  split <;> merid- z.h []

theorem norm : |a| + |b| + c = 1 ∧ 0 ≤ c := by
  have l : 0 ≤ c := nonneg_of_mul_nonneg_right (z.step.ge.trans' z.toll.1) z.pos
  refine ⟨mul_left_cancel₀ z.pos.ne' ?_,l⟩
  rw [mul_add, z.step, mul_add, mul_one]
  conv_lhs =>
    rw [← abs_of_pos z.pos, ← abs_mul, ← abs_mul, z.time, z.label]
  rw [add_comm |t-u|]
  exact z.scale.symm

/-- Secant direction, turn-data part. -/
def move : Turn K := b • f.line + c • z.diff

theorem vector :
    (f.bend i x,t) - (f.bend j y,u) = F • (z.move,a) := by
  refine Prod.ext ?_ z.time.symm
  change f.bend i x - f.bend j y = F • z.move
  unfold move diff
  rw [← sub_sub_sub_cancel_right _ _ f.core, bend_shift, bend_shift,
    add_sub_add_comm, ← sub_smul, ← smul_sub, smul_add,
    smul_smul, smul_smul, z.label, z.step]
  unfold tax
  split
  · subst j
    rw [sub_self, smul_zero, smul_zero]
  · rfl

/-- Linearizations at core of point, velocity and heading,
at the first secant time t. -/
def P : Spot K := p0 f z.move t + a • v0 f t
def Q : Spot K := q0 f z.move t + a • a0 f t
def H : Spot K := pulse f.headingAt z.move (f.core,t) + a • along f.headingAt (f.core,t)

variable [IntegrationTheory] [GenericTheory] [ArcTheory]

theorem test : t ∈ interval := z.h.duration z.ht

theorem motion : z.move ∈ f.steps := by
  unfold move diff
  merid z.h [z.h.line_step,z.h.delta_step i j,z.norm]

theorem P_split :
    z.P = (b • p0 f f.line t + c • p0 f z.diff t) + a • v0 f t := by
  unfold P move p0
  rw [pulse_add (z.h.point.ready.hol (z.h.sample z.test))]

theorem Q_split :
    z.Q = (b • q0 f f.line t + c • q0 f z.diff t) + a • a0 f t := by
  unfold Q move q0
  rw [pulse_add (z.h.vector.ready.hol (z.h.sample z.test))]

theorem Q_bound : size z.Q ≤ (f.m^7)⁻¹ := by
  unfold Q
  refine (Cart.size_add_le ..).trans ?_
  rw [Cart.size_smul]
  merid- z.h [z.norm,(z.h.shift_limit z.motion z.test).2,(z.h.cruise z.test).2]

theorem sweep_relation :
    cross (v0 f t) z.P = b * sweep f f.line t + c * sweep f z.diff t := by
  rw [z.P_split]
  simp only [cross_add_right,cross_smul_right,cross_self,mul_zero,add_zero,sweep]

/-- With z.P small, we can retrace the derivative of sweep
in terms of the cross-velocity of a crossing pair. -/
theorem crossing_relation :
    cross z.Q (v0 f t) = cross (a0 f t) z.P -
      (b * sweep' f f.line t + c * sweep' f z.diff t) := by
  rw [z.P_split, cross_flip z.Q, z.Q_split]
  simp only [cross_add_right, cross_smul_right, sweep']
  rw [cross_flip (v0 f t) (a0 f t)]
  merid- []

/-! ### The heading test

At core, suppose both position and heading variation are
very small (including time variation here). First use just
their vertical components. Since vertical variations from
`move` are tiny, this forces the time variation to be tiny too.
Thus even accounting for a loss in acceleration estimates
we can now ignore time variation.

Then the radial variations are given by a hyperbolic
matrix acting on the last two components of `move`. So
those must be small. But the label and inter-pencil
directions are robustly independent in these two
components.
-/

private theorem clearance (ne : i ≠ j) :
    0.00006 ≤ |z.diff.2.1| := by
  have m := z.h.step_e_coords.2.1
  unfold diff
  cases i <;> cases j <;> try exact (ne rfl).elim
  all_goals
    merid [m,Estimate.fixed_steps (f:=f)]

private theorem time_test (p : size z.P ≤ f.m^9) (q : size z.H ≤ f.m^9) :
    |a| ≤ f.m^8 := by
  rcases le_total 1 |t| with far|near
  · have d : 0.4 ≤ |(v0 f t).1| := by
      merid [far,(z.h.slopes z.h.core z.test).1]
    unfold P at p
    merid z.h [d,p,(z.h.thin z.motion z.test).1]
  · have sh := z.h.shape (z.h.sample z.test)
    have d : (along f.headingAt (f.core,t)).1 ≤ -0.5 := by
      merid- z.h [cosine near,center_value,sh.ahy]
    unfold H at q
    merid z.h [d,q,(sh.shift z.motion).hy,z.motion.2]

private theorem radial_test (p : size z.P ≤ f.m^9) (q : size z.H ≤ f.m^9) :
    |z.move.2.1| ≤ 1e-12 ∧ |z.move.2.2| ≤ 1e-12 := by
  have a₀ := z.time_test p q
  have sh := z.h.shape (z.h.sample z.test)
  have m := sh.shift z.motion
  have l : |z.move.2.1 * Round.cosh t + z.move.2.2 * Round.sinh t| ≤ 2e-15 := by
    unfold P at p
    merid z.h [a₀,p,m.r,(z.h.cruise z.test).1]
  have r : |z.move.2.1 * Round.sinh t + z.move.2.2 * Round.cosh t| ≤ 2e-15 := by
    unfold H at q
    merid z.h [a₀,q,m.hr,sh.ahr]
  merid- [l,r,cosh_wins z.test]

theorem heading_test (ne : i ≠ j) (p : size z.P ≤ f.m^9) : f.m^9 < size z.H := by
  by_contra! q
  obtain ⟨l,r⟩ := z.radial_test p q
  unfold move at l r
  have s : c ≤ 0.01 := by
    have small : |f.line.2.1| ≤ 1e-10 := by merid- z.h [z.h.line_coords.2.1]
    merid [l,z.norm,z.clearance ne,small]
  have g : |z.diff.2.2| ≤ 2 := by
    unfold diff
    merid [(z.h.delta_step i j).1]
  merid z.h [s,r,g,z.norm,z.h.line_coords.2.2,z.time_test p q]

/-! ### Shortness, then linearization

By separation at core, the time gap fits within a
slightly inflated pencil radius. Thus we can work
with a common linearization for the whole secant.
-/

variable [TransferTheory] [FilterTheory]
open ZoomCalc.BigZ

theorem short : F ≤ f.d^s 616.8 := by
  have d := z.h.apart z.mirror z.hu z.ht
  have l := z.h.near_spot i z.hx z.test
  have r := z.h.near_spot j z.hy (z.h.duration z.hu)
  rw [size_sub_rev] at l
  have m : 0.25 * f.d^s 610.2 * |t-u| ≤
      f.d^s 616.9 + (f.d^s 614 * F + f.d^s 616.9) :=
    d.trans ((size_sub_le_size_sub_add_size_sub ..).trans (add_le_add l
      ((size_sub_le_size_sub_add_size_sub ..).trans (add_le_add z.near r))))
  merid- z.h [m,z.scale,z.toll,z.hx,z.hy]

theorem chord {g} (hg : f.Smooth dw g) :
    size (F⁻¹ • (g (f.bend i x,t) - g (f.bend j y,u)) -
      (pulse g z.move (f.core,t) + a • along g (f.core,t))) ≤ f.d^s 616.5 := by
  have l := z.h.bent_sample i z.hx z.test
  have r := z.h.bent_sample j z.hy (z.h.duration z.hu)
  refine (hg.chord_rel r l (z.h.sample z.test) z.pos z.vector).trans ?_
  have m : size (z.move,a) ≤ 2 := by merid [z.motion.1,z.norm]
  have n : size ((f.bend i x,t) - (f.bend j y,u)) ≤ 2*F := by
    rw [z.vector,Cart.size_smul,abs_of_pos z.pos,mul_comm]
    exact mul_le_mul_of_nonneg_right m z.pos.le
  have p : size ((f.bend j y,u) - (f.core,t)) ≤ 2*F + 4*f.breadth :=
    (size_sub_le_size_sub_add_size_sub ..).trans (add_le_add
      ((size_sub_rev ..).le.trans n) (z.h.shift_size i z.hx t))
  merid- z.h [m,n,p,z.short,Cart.size_nonneg (z.move,a)]

theorem chord_size {g} (hg : f.Smooth dw g) {r}
    (m : size (g (f.bend i x,t) - g (f.bend j y,u)) ≤ r * F) :
    size (pulse g z.move (f.core,t) + a • along g (f.core,t)) ≤ f.d^s 616.5 + r := by
  refine (size_le_size_sub_add ..).trans (add_le_add ((size_sub_rev ..).le.trans (z.chord hg)) ?_)
  rw [Cart.size_smul, abs_inv, abs_of_pos z.pos]
  exact (inv_mul_le_iff₀ z.pos).mpr ((mul_comm r F) ▸ m)

theorem P_size {r} (m : size (f.lineSpot i x t - f.lineSpot j y u) ≤ r * F) :
    size z.P ≤ f.d^s 616.5 + r := by
  have d := z.chord_size z.h.point m
  rw [(z.h.shape (z.h.sample z.test)).speed] at d
  exact d

/-! ### Invertibility in a single pencil

In a secant with unusually little position change,
the linearized displacement P at core is small too.
Crossing this with each column (velocity and
label variation), by the lower bound on sweep for
the label variation the **third direction** must
contribute.
-/

theorem area_bounds :
    sweep f f.line t ∈ Icc (f.d^s 610.8) 22 :=
  ⟨z.h.line_area z.mirror z.test, (le_abs_self _).trans (z.h.sweep_limit z.h.line_step z.test).1⟩

theorem contribution : f.d^s 613 ≤ c := by
  by_contra! little
  have d : z.diff ∈ f.steps := z.h.delta_step i j
  have two : size (b • p0 f f.line t + a • v0 f t) ≤ f.d^s 612.9 := by
    rw [show b • p0 f f.line t + a • v0 f t = z.P - c • p0 f z.diff t by
          rw [z.P_split, add_right_comm, add_sub_cancel_right]]
    refine (size_sub_le ..).trans ?_
    rw [Cart.size_smul]
    merid- z.h [z.P_size z.near,z.norm.2,little,(z.h.shift_limit d z.test).1]
  have g := bound_cross_of (z.h.cruise z.test).1 two
  have k := bound_cross_of two (z.h.shift_limit z.h.line_step z.test).1
  rw [cross_add_right,cross_smul_right,cross_smul_right,cross_self] at g
  rw [cross_add_left,cross_smul_left,cross_self,cross_smul_left] at k
  have m := z.area_bounds.1
  unfold sweep at m
  merid- z.h [g,k,m,z.norm.1,little]

theorem distinct : i ≠ j := by
  intro e
  have a := z.step
  rw [tax, ite_eq_left e] at a
  merid- z.h [a,z.pos,z.contribution]

/-! ### Distinct pencils: crossings

We now have `δ ≤ F` by definition, so at crossing
tolerance we can bound P still more sharply.
-/

theorem length : F ∈ Icc f.δ (f.d^s 620.9) := by
  have p := z.step
  have l := z.scale
  rw [tax,ite_eq_right z.distinct] at p l
  merid- z.h [p,l,z.contribution]

theorem meeting : size z.P ≤ f.d^s 616.4 :=
  (z.P_size (r := f.d^s 616.5)
    ((z.tight z.distinct).trans (by merid- z.h [z.length.1]))).trans (by merid- z.h [])

theorem angle :
    f.gap ≤ size (f.heading (f.bend i x) t - f.heading (f.bend j y) u) := by
  by_contra! g
  have hi := z.heading_test z.distinct (z.meeting.trans (by merid- z.h []))
  have lo : size z.H ≤ f.d^s 616.5 + f.d^s 616.5 :=
    z.chord_size z.h.heading (g.le.trans (by merid- z.h [z.length.1]))
  merid- z.h [hi,lo]

/-- The label-ordering test. Since P is small, in area the
inter-pencil part must be canceled by the label part.
This gives a definite label ordering off crossings. -/
theorem balance :
    |b * sweep f f.line t + c * sweep f z.diff t| ≤ f.d^s 616.3 := by
  rw [← z.sweep_relation]
  exact (bound_cross_of (z.h.cruise z.test).1 z.meeting).trans (by merid- z.h [])

theorem lower_label (g : f.d^s 615.1 ≤ sweep f z.diff t) :
    x + f.gap < y := by
  have k : b ≤ -(f.d^s 615.2) := by
    merid- z.h [g,z.balance,z.area_bounds,z.contribution]
  merid- z.h [k,z.label,z.length.1]

theorem higher_label (g : sweep f z.diff t ≤ -(f.d^s 615.1)) :
    y + f.gap < x := by
  have k : f.d^s 615.2 ≤ b := by
    merid- z.h [g,z.balance,z.area_bounds,z.contribution]
  merid- z.h [k,z.label,z.length.1]

theorem little (g : |x-y| ≤ f.gap) : |sweep f z.diff t| < f.d^s 615.1 := by
  apply abs_lt.mpr
  exact ⟨lt_of_not_ge (fun n => by merid- [g,z.higher_label n]),
    lt_of_not_ge (fun n => by merid- [g,z.lower_label n])⟩

/-- Transfer the velocity part of the test back from core.
Crossing the two velocities, we can use their **difference**
in one column, so have good precision even compared to F. -/
theorem velocity :
    |F⁻¹ * cross (f.lineVel i x t) (f.lineVel j y u) - cross z.Q (v0 f t)| ≤
      f.d^s 616.4 := by
  have e : size (F⁻¹ • (f.lineVel i x t - f.lineVel j y u) - z.Q) ≤ f.d^s 616.5 :=
    z.chord (g:=f.vectorAt) z.h.vector
  rw [show cross (f.lineVel i x t) (f.lineVel j y u) =
      cross (f.lineVel i x t - f.lineVel j y u) (f.lineVel i x t) by
    rw [cross_sub_left,cross_self,zero_sub,cross_flip]]
  rw [← cross_smul_left]
  refine (cross_change ..).trans ?_
  have g := z.h.near_velocity i z.hx z.test
  have l : size (f.lineVel i x t) ≤ 2 := (size_le_size_sub_add _ (v0 f t)).trans (by
    merid- z.h [g,(z.h.cruise z.test).1])
  merid- z.h [e,g,l,z.Q_bound,Cart.size_nonneg z.Q,Cart.size_nonneg (f.lineVel i x t)]

/-- At crossings the sweep derivative controls
transversality and gives its sign. Use that both position
and label nearly agree. -/
theorem rate (g : |x-y| ≤ f.gap) :
    |F⁻¹ * cross (f.lineVel i x t) (f.lineVel j y u) + c * sweep' f z.diff t| ≤
      f.d^s 616.3 := by
  have l : |b| ≤ f.d^s 621.9 := by merid- z.h [z.label,g,z.length.1]
  have p := bound_cross_of (z.h.cruise z.test).2 z.meeting
  merid- z.h [l,(z.h.sweep_limit z.h.line_step z.test).2,p,z.crossing_relation,z.velocity]

theorem falling_cross (g : |x-y| ≤ f.gap) (r : sweep' f z.diff t ≤ -1e-6) :
    f.gap ≤ cross (f.lineVel i x t) (f.lineVel j y u) := by
  refine le_trans (show f.gap ≤ F * f.d^s 614 by merid- z.h [z.length.1]) ?_
  rw [← le_inv_mul_iff₀ z.pos]
  merid- z.h [z.rate g,z.contribution,r]

theorem rising_cross (g : |x-y| ≤ f.gap) (r : 1e-6 ≤ sweep' f z.diff t) :
    f.gap ≤ cross (f.lineVel j y u) (f.lineVel i x t) := by
  refine le_trans (show f.gap ≤ F * f.d^s 614 by merid- z.h [z.length.1]) ?_
  rw [← le_inv_mul_iff₀ z.pos, cross_flip]
  merid- z.h [z.rate g,z.contribution,r]

private theorem falling_skew {l r} (d : falling f z.diff t l r) :
    (t ≤ l → x + f.gap < y) ∧
    (r ≤ t → y + f.gap < x) ∧
    (|x-y| ≤ f.gap → f.gap ≤ cross (f.lineVel i x t) (f.lineVel j y u)) :=
  ⟨fun m => z.lower_label (d.1 m), fun m => z.higher_label (d.2.1 m),
    fun g => z.falling_cross g (d.2.2 (z.little g))⟩

theorem skew : f.Skew i j x y t u where
  dist := by merid- z.h [z.scale,z.toll.1,z.length.2]
  angle _ := z.angle
  ad := by
    rintro rfl rfl
    exact z.falling_skew (z.h.sweep_ad z.test)
  ae := by
    rintro rfl rfl
    exact z.falling_skew (z.h.sweep_ae z.mirror z.test)
  de := by
    rintro rfl rfl
    obtain ⟨p,n,l,r⟩ := z.h.sweep_de z.mirror z.test
    exact ⟨fun a b => z.lower_label (p a b), fun d => z.higher_label (n d),
      fun g d => z.rising_cross g (l (z.little g) d),
      fun g d => z.falling_cross g (r (z.little g) d)⟩

end Secant
end Meridian

/-! ### Spread and conclusion -/

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]

namespace Estimate

variable (h : f.Estimate dw) (mirror : f.Mirror)
include h mirror

variable {i j : Copy} {x y t u : K}

/-- Inverse Lipschitz in a single pencil. -/
theorem close (i : Copy)
    (hx : |x| ≤ f.breadth) (ht : t ∈ f.span) (hy : |y| ≤ f.breadth) (hu : u ∈ f.span) :
    f.d^s 614 * (|x-y| + |t-u|) ≤ size (f.lineSpot i x t - f.lineSpot i y u) := by
  by_contra! bad
  have pos : 0 < |x-y| + |t-u| := by merid- h [(Cart.size_nonneg _).trans_lt bad]
  obtain ⟨_,_,_,z⟩ := Secant.start h mirror hx hy ht hu
    (by simp only [tax, ↓reduceIte, add_zero]) pos bad.le (fun ne => (ne rfl).elim)
  exact z.distinct rfl

theorem skew (hx : |x| ≤ f.breadth) (ht : t ∈ f.span) (hy : |y| ≤ f.breadth) (hu : u ∈ f.span)
    (g : size (f.lineSpot i x t - f.lineSpot j y u) ≤ f.d^s 623) :
    f.Skew i j x y t u := by
  by_cases e : i = j
  · subst j
    constructor
    · merid- h [(h.close mirror i hx ht hy hu).trans g]
    · exact fun ne => (ne rfl).elim
    all_goals rintro rfl ⟨⟩
  · have d : tax f i j = f.δ := ite_eq_right e
    obtain ⟨_,_,_,z⟩ := Secant.start (i:=i) (j:=j) h mirror hx hy ht hu rfl
      (by merid- h [d]) (g.trans (by merid- h [d])) (fun _ => g)
    exact z.skew

theorem spread [ElemTheory] : f.Spread dw where
  velocity := h.velocity mirror
  needle hx := h.needle mirror _ hx
  skew := h.skew mirror
  close hx ht hy hu := by
    rw [le_div_iff₀' (by merid- h [])]
    exact h.close mirror _ hx ht hy hu
  hook := h.hook mirror
  area hx ht := h.area mirror _ hx (h.duration ht)
  left hx := h.left (h.bent _ hx)

end Estimate

omit [Request] [Design] [Block] [Zoom] in
theorem Meridian.provider [ElemTheory] : MeridianTheory where
  solve := Estimate.solved
  spread h m := h.spread m
  etcher := ⟨Meridian.etch, fun h x y g => h.etch h.helm h.reel x y g⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.Forge.Meridian.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Forge
