module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIExterior
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage

/-!
# Geometric changes on the cylinder

Kinematics of the change to retarded gauges (ADS `xlocal`,
"Changing representatives with the past held fixed").
Two operations on geometric data:

* `resplit`: given raw fields (`I,A,W`) and an arbitrary potential `c`,
  get action fields (split CEFE with the conjugate variable). The useful
  high field, `d₀c + F`, has an algebraic formula before differentiating `c`.
* `changeRaw`: change points and frames of raw fields using a parameter
  `σ` valued in the stabilizer of the infinity tractor.
  This uses the projective developing map on the background cylinder;
  `step`, `rotor`, `tilt` describe the kinematics in pointwise coordinates.
  `drive` solves exactly for the vertical derivative of `σ` to prescribe
  the vertical connection component (no derivative loss).

Identities are off-shell: we get covariance of the full error,
not just preservation of solutions. We track compact geometry and
tangential traces at the wall.

Compare `Raw` (opposite operation `toRaw`; pullback to coordinates),
`Gauge` (`high`, equations with retarded homotopy).

* `SplitAPI` resplitting, pointwise recovery, trace transmission.
* `Kinematics` and `ChangeAPI` point-frame changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open CEFE Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Connection departure from empty. -/
def diff (u : Raw) : Frm TAlg := u.A - ESU.A₀

def Fixes (p : ESU) (s : TAlg) : Prop := s.act (ESU.I₀ p) = 0

structure RawGood (p : ESU) (u : Raw) : Prop where
  infEq : u.I = ESU.I₀ p
  fixes : ∀ i, Fixes p (diff u i)

/-- Tangential traces (applied to differences). -/
structure RawEdge (p : ESU) (δ : Raw) : Prop where
  vanishes : pull₁ (tangent p) δ.A = 0
  trace : traceTwo p δ.r

/-- The split connection departure. -/
def splitConn (c : Frm LorAlg) (u : Raw) :=
  diff u - insertJ₁ u.I c

/-- Algebraic expression for `d₀c + F` in terms of raw data and potential. -/
def splitHigh (c : Frm LorAlg) (u : Raw) :=
  u.r - rShift u.I (splitConn c u) c

/-- Action phase via splitting. Here `dc` denotes `d₀c`, the high exterior derivative. -/
def resplitAt (c : Frm LorAlg) (dc : Two LorAlg) (u : Raw) : Phase :=
  let a := splitConn c u
  let F := splitHigh c u - dc
  (a, conjugateB (u.I, ESU.A₀ + a, F, c), c, F)

def resplit (c : ESU → Frm LorAlg) (u : ESU → Raw) (p : ESU) :=
  resplitAt (c p) (highDiff c p) (u p)

def toPhaseError (c : Frm LorAlg) (r : Res) :=
  toDiv c (toUnsplit (-c) r)

/-- Polynomial recovery of `connDiff a` from action fields and error. -/
def recConn (z : Split) (r : Res) :=
  r.F - tSquare (z.U - ESU.A₀) - map₂ (couple z.I) z.m

/-- Background high curvature term `d₀ d₀ c`. -/
def highSquare (c : Frm LorAlg) :=
  w21 TAlg.op (-tSquare ESU.A₀) c +
  w12 TAlg.op ESU.A₀ (w11 TAlg.op ESU.A₀ c)

/-- Polynomial recovery of `highDiff₂ (d₀c + F)`. -/
def recHigh (z : Split) (r : Res) :=
  highSquare z.a + (r.G - z.gLow 0 + w12 TAlg.op ESU.A₀ z.b)

/-- Pair of high fields `c,F`. -/
abbrev HighPair := Frm LorAlg × Two LorAlg

/-- Triple `a,c,F`. -/
abbrev Reduced := Frm TAlg × HighPair

def packSplit (I : Tcr) (x : Reduced) : Split :=
  (I, ESU.A₀ + x.1, x.2.2, x.2.1)

/-- Continuous linear map abbreviation to stabilize topology instances for nested maps. -/
abbrev NL (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  X →L[ℝ] Y

/-- Multilinear decomposition of the recovery polynomials. It exhibits
which terms have factors of connection or of high fields, separately. -/
structure Grading where
  B₀ : Tcr → NL Reduced (NL HighPair (Two LorAlg))
  L₁ : Tcr → NL HighPair (Tri LorAlg)
  B₁ : Tcr → NL Reduced (NL HighPair (Tri LorAlg))
  T₁ : Tcr → NL (Frm TAlg) (NL Reduced (NL HighPair (Tri LorAlg)))
  L₂ : Tcr → NL HighPair (Two TAlg × Two TAlg)
  B₂ : Tcr → NL (Frm TAlg) (NL Reduced (Two TAlg × Two TAlg))
  smooth_B₀ : ContDiff ℝ ∞ B₀
  smooth_L₁ : ContDiff ℝ ∞ L₁
  smooth_B₁ : ContDiff ℝ ∞ B₁
  smooth_T₁ : ContDiff ℝ ∞ T₁
  smooth_L₂ : ContDiff ℝ ∞ L₂
  smooth_B₂ : ContDiff ℝ ∞ B₂
  shift (I) (x : Reduced) : rShift I x.1 x.2.1 = B₀ I x x.2
  high (I x r) : recHigh (packSplit I x) r =
    r.G + (L₁ I x.2 + B₁ I x x.2 + T₁ I x.1 x x.2)
  conn (I x r) : (recConn (packSplit I x) r, conjugateB (packSplit I x)) =
    (r.F,0) + (L₂ I x.2 + B₂ I x.1 x)

set_option genSizeOf false in
set_option genInjectivity false in
class SplitAPI : Prop where
  /- Smooth coefficients and triangular errors. -/
  smooth_splitConn : ContDiff ℝ ∞ (fun x : Frm LorAlg × Raw => splitConn x.1 x.2)
  smooth_splitHigh : ContDiff ℝ ∞ (fun x : Frm LorAlg × Raw => splitHigh x.1 x.2)
  smooth_rShift : ContDiff ℝ ∞
    (fun x : Tcr × Frm TAlg × Frm LorAlg => rShift x.1 x.2.1 x.2.2)
  smooth_resplitAt : ContDiff ℝ ∞
    (fun x : Frm LorAlg × Two LorAlg × Raw => resplitAt x.1 x.2.1 x.2.2)
  smooth_recConn : ContDiff ℝ ∞ (fun x : Split × Res => recConn x.1 x.2)
  smooth_recHigh : ContDiff ℝ ∞ (fun x : Split × Res => recHigh x.1 x.2)
  smooth_toPhaseError :
    ContDiff ℝ ∞ (fun x : Frm LorAlg × Res => toPhaseError x.1 x.2)
  smooth_toRawError :
    ContDiff ℝ ∞ (fun x : Frm LorAlg × Res => toRawError x.1 x.2)
  linear_toPhaseError (c) : IsLinearMap ℝ (toPhaseError c)
  linear_toRawError (c) : IsLinearMap ℝ (toRawError c)
  toPhaseError_toRawError (c r) : toPhaseError c (toRawError c r) = r
  toRawError_toPhaseError (c r) : toRawError c (toPhaseError c r) = r
  toPhaseError_zero_potential (r) : toPhaseError 0 r = r
  toRawError_zero_potential (r) : toRawError 0 r = r

  /- Resplitting and pointwise recovery. -/
  good_toRaw {p} {f : ESU → Phase} (hf : (f p).Good p) : RawGood p (toRaw f p)
  good_resplitAt {p u} (h : RawGood p u) (c dc) : (resplitAt c dc u).Good p
  solder_resplitAt (c dc u) : (resplitAt c dc u).solder = u.cof
  splitConn_toRaw (f : ESU → Phase) (p) : splitConn (f p).c (toRaw f p) = (f p).a
  splitHigh_toRaw (f : ESU → Phase) (p) :
    splitHigh (f p).c (toRaw f p) = highDiff (fun x => (f x).c) p + (f p).F
  resplit_toRaw {p} {f : ESU → Phase} (hf : (f p).Good p) :
    resplit (fun x => (f x).c) (toRaw f) p = f p
  toRaw_resplit {u : ESU → Raw} {p} (h : (u p).I = ESU.I₀ p) (c) :
    toRaw (resplit c u) p = u p
  cmAt_resplit {c : ESU → Frm LorAlg} {u} {p} {k} (hk : k ≤ ∞)
      (hc : CmAt ESU (k+1) c p) (hu : CmAt ESU k u p) :
    CmAt ESU k (resplit c u) p
  /-- Covariance at the closure of an interior region; `u` is allowed to have
  arbitrary extensions off the region. -/
  phaseError_resplit {c} {u : ESU → Raw} {p}
      (hc : CmAt ESU 3 c p) (hu : CmAt ESU 2 u p)
      (hp : p ∈ closure (interior {x | (u x).I = ESU.I₀ x})) (Y) :
    phaseError (resplit c u) p Y = toPhaseError (c p) (rawError u p Y)
  connDiff_eq {f} {p} (hf : CmAt ESU 1 f p) :
    connDiff (fun x => (f x).a) p = recConn (toSplit f p) (residual f p)
  highDiff₂_highDiff {c} {p} (hc : CmAt ESU 2 c p) :
    highDiff₂ (highDiff c) p = highSquare (c p)
  highDiff₂_eq {f} {p} (hf : CmAt ESU 2 f p) :
    highDiff₂ (fun x => highDiff (fun y => (f y).c) x + (f x).F) p =
      recHigh (toSplit f p) (residual f p)

  grading : Nonempty Grading

  /- Wall traces. -/
  traceOne_insert_time {p c} (hz : ESU.z p = 0) (hc : traceOne p c) :
    insertJ (ESU.I₀ p) (c 0) = 0
  trace_highDiff {c} {p : ESU} {t : ℝ} (hc : CmAt ESU 1 c p)
      (htrace : ∀ x : ESU, x.1 ≤ t → ESU.z x = 0 → traceOne x (c x))
      (hp : p.1 ≤ t) (hz : ESU.z p = 0) :
    traceTwo p (highDiff c p)
  trace_rShift {p c} {a : Frm TAlg} (hz : ESU.z p = 0) (ht : traceOne p c)
      (ha : ∀ i, Fixes p (a i)) : traceTwo p (rShift (ESU.I₀ p) a c)
  /-- Edge for comparisons to backgrounds with zero potential. -/
  edge_iff {f g : ESU → Phase} {p}
      (hz : ESU.z p = 0) (hf : (f p).Good p) (hg : ∀ x, (g x).c = 0)
      (hc : traceOne p (f p).c) (hdc : traceTwo p (highDiff (fun x => (f x).c) p)) :
    Edge p (f p - g p) ↔ RawEdge p (toRaw f p - toRaw g p)

  rawEdge_zero (p) : RawEdge p 0
  rawEdge_sub {p a b} : RawEdge p a → RawEdge p b → RawEdge p (a-b)
  rawEdge_add {p a b} : RawEdge p a → RawEdge p b → RawEdge p (a+b)

  /- Auxiliary calculus. -/
  slab_thick (t) : iSlab (Iic t) ⊆ closure (interior (iSlab (Iic t)))
  connDiff₀_zero_on {σ} (h : Cm ESU ∞ σ) {s : Set ESU}
      (hs : s ⊆ closure (interior s)) (he : EqOn σ 0 s) :
    EqOn (connDiff₀ σ) 0 s
  highDiff_eqOn {a b} (ha : Cm ESU ∞ a) (hb : Cm ESU ∞ b) {s : Set ESU}
      (hs : s ⊆ closure (interior s)) (he : EqOn a b s) :
    EqOn (highDiff a) (highDiff b) s
  tangent_time {E : Type} [AddCommGroup E] [Module ℝ E] (p) (a : Frm E) :
    pull₁ (tangent p) a 0 = a 0
  fixes_add {p a b} : Fixes p a → Fixes p b → Fixes p (a+b)
  fixes_sub {p a b} : Fixes p a → Fixes p b → Fixes p (a-b)
  fixes_insert (p b) : Fixes p (insertJ (ESU.I₀ p) b)
  connDiff₀_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    connDiff₀ (a-b) p = connDiff₀ a p - connDiff₀ b p
  connDiff_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    connDiff (a-b) p = connDiff a p - connDiff b p
  connDiff₂_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    connDiff₂ (a-b) p = connDiff₂ a p - connDiff₂ b p
  highDiff₀_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    highDiff₀ (a-b) p = highDiff₀ a p - highDiff₀ b p
  highDiff_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    highDiff (a-b) p = highDiff a p - highDiff b p
  highDiff₂_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    highDiff₂ (a-b) p = highDiff₂ a p - highDiff₂ b p
  smooth_diff : ContDiff ℝ ∞ diff
  cm_phase_c {f : ESU → Phase} (hf : Cm ESU ∞ f) : Cm ESU ∞ (fun x => (f x).c)

/-! ## Change of points and frames -/

/-- Global smooth extensions of local kinematics. On a radius ball, we use
the Cayley parametrization for the projective action on the developing map.
Positive displacement convention (new domain moved into old). -/
class Kinematics where
  radius : ℝ
  /-- Displacement in time × unit quaternions. -/
  step : TAlg → ESU
  /-- Parabolic frame rotation. -/
  rotor : TAlg → Mat 6 6
  /-- The Maurer-Cartan coefficient in the background connection transform. -/
  tilt : TAlg → TAlg ≃ₗ[ℝ] TAlg

export Kinematics (radius step rotor tilt)

section
variable [Kinematics]

/-- Image via change with parameter `s`. -/
def via (s : TAlg) (p : ESU) : ESU :=
  ((step s).1 + p.1, (step s).2 * p.2)

def moved (σ : ESU → TAlg) (p : ESU) : ESU := via (σ p) p

/-- Multiplier on solder. -/
def multiplier (s : TAlg) := gaugeM (rotor s)

/-- Derivative of displacement map, in the canonical cylinder frame.
Here `v` represents `connDiff₀ σ`. -/
def jacWarp (s : TAlg) (v : Frm TAlg) :=
  (multiplier s)⁻¹ * (1 + legsMat (legs (fun i => tilt s (v i))))

/-- New connection departure for old departure `a`. -/
def diffWarp (s : TAlg) (v a : Frm TAlg) : Frm TAlg :=
  fun i => tilt s (v i) + gaugeA (rotor s) 0 (pull₁ (jacWarp s v) a i)

/-- Pointwise formula, with old fields sampled at moved point. -/
def warp (s : TAlg) (v : Frm TAlg) (u : Raw) : Raw :=
  (gaugeI (rotor s) u.I, ESU.A₀ + diffWarp s v (diff u),
   map₂ (gaugeR (rotor s)) (pull₂ (jacWarp s v) u.r))

def changeRaw (σ : ESU → TAlg) (u : ESU → Raw) (p : ESU) : Raw :=
  warp (σ p) (connDiff₀ σ p) (u (moved σ p))

def errorWarp (s : TAlg) (v : Frm TAlg) (r : Res) : Res :=
  gaugeRes (rotor s) (pullRes (jacWarp s v) r)

def currentWarp (s : TAlg) (v : Frm TAlg) (Y : Current) :=
  gaugeCurrent (rotor s) (pull₃ (jacWarp s v) Y)

def cofr (a : Frm TAlg) := 1 + legsMat (legs a)

/-- Solve for row `v i` to attain target `b`. -/
def driveRow (s : TAlg) (a : Frm TAlg) (i : Fin 4) (b : TAlg) : TAlg :=
  let w := (cofr a)⁻¹ *ᵥ (multiplier s)⁻¹ *ᵥ (b.e + ESU.leg i)
  (tilt s).symm (b - gaugeA (rotor s) 0 (∑ j, w j • a j))

/-- Right side for vertical evolution of `σ` itself. -/
def drive (s : TAlg) (a : Frm TAlg) (b : TAlg) :=
  driveRow s a 0 b - (ESU.A₀ 0).br s

end

set_option genSizeOf false in
set_option genInjectivity false in
class ChangeAPI [Kinematics] : Prop where
  radius_pos : 0 < radius
  rotor_gauge (s) : Cartan.IsGauge (rotor s)
  factor_pos (s) : 0 < Cartan.factor (rotor s)

  /- Base values. -/
  step_zero : step 0 = (0,1)
  via_zero (p) : via 0 p = p
  rotor_zero : rotor 0 = 1
  tilt_zero (b) : tilt 0 b = b
  jacWarp_zero : jacWarp 0 0 = 1
  diffWarp_zero (v) : diffWarp 0 v 0 = v
  warp_zero (u) : warp 0 0 u = u
  errorWarp_zero (r) : errorWarp 0 0 r = r

  /- Smoothness of coefficients (extensions valid everywhere). -/
  smooth_step_time : ContDiff ℝ ∞ (fun s => (step s).1)
  smooth_step_space : ContDiff ℝ ∞ (fun s => (step s).2.val)
  smooth_rotor : ContDiff ℝ ∞ rotor
  smooth_tilt : ContDiff ℝ ∞ (fun x : TAlg × TAlg => tilt x.1 x.2)
  smooth_tilt_symm : ContDiff ℝ ∞ (fun x : TAlg × TAlg => (tilt x.1).symm x.2)
  smooth_factor : ContDiff ℝ ∞ (fun s => Cartan.factor (rotor s))
  smooth_multiplier : ContDiff ℝ ∞ multiplier
  smooth_jacWarp : ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg => jacWarp x.1 x.2)
  smooth_diffWarp :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg × Frm TAlg => diffWarp x.1 x.2.1 x.2.2)
  smooth_warp :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg × Raw => warp x.1 x.2.1 x.2.2)
  smooth_errorWarp :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg × Res => errorWarp x.1 x.2.1 x.2.2)
  smooth_currentWarp :
    ContDiff ℝ ∞ (fun x : TAlg × Frm TAlg × Current => currentWarp x.1 x.2.1 x.2.2)
  linear_errorWarp (s v) : IsLinearMap ℝ (errorWarp s v)
  currentWarp_of_zero (s v) : currentWarp s v 0 = 0
  smooth_driveRow (i) {x : TAlg × Frm TAlg × TAlg} (h : (cofr x.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : TAlg × Frm TAlg × TAlg => driveRow y.1 y.2.1 i y.2.2) x
  smooth_drive {x : TAlg × Frm TAlg × TAlg} (h : (cofr x.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : TAlg × Frm TAlg × TAlg => drive y.1 y.2.1 y.2.2) x

  /- Pointwise geometry, with no size restriction on the jet.
  In particular for stabilizing parameters the conformal factor
  takes old defining function to new (positive, through the wall). -/
  I_via {p s} (hs : Fixes p s) :
    gaugeI (rotor s) (ESU.I₀ (via s p)) = ESU.I₀ p
  z_via {p s} (hs : Fixes p s) :
    Cartan.factor (rotor s) * ESU.z (via s p) = ESU.z p
  diff_warp (s v u) : diff (warp s v u) = diffWarp s v (diff u)
  cofr_diff (u) : cofr (diff u) = u.cof
  cof_warp (s v u) :
    (warp s v u).cof = multiplier s * u.cof * jacWarp s v
  metric_warp (s v u) :
    (warp s v u).metric =
      Cartan.factor (rotor s) ^ 2 • SmoothBranching.pull u.metric (jacWarp s v)
  fixes_diffWarp {p s} {v a : Frm TAlg} (hs : Fixes p s)
      (hv : ∀ i, Fixes p (v i)) (ha : ∀ i, Fixes (via s p) (a i)) :
    ∀ i, Fixes p (diffWarp s v a i)
  good_warp {p s} {v : Frm TAlg} {u} (hs : Fixes p s)
      (hv : ∀ i, Fixes p (v i)) (hu : RawGood (via s p) u) :
    RawGood p (warp s v u)

  /- Vertical solve and wall traces. -/
  driveRow_iff {a} (h : (cofr a).det ≠ 0) (s v i b) :
    diffWarp s v a i = b ↔ v i = driveRow s a i b
  drive_zero {a} (h : (cofr a).det ≠ 0) : drive 0 a (a 0) = 0
  fixes_drive {p s b} {a : Frm TAlg} (hs : Fixes p s)
      (ha : ∀ i, Fixes (via s p) (a i)) (hb : Fixes p b) :
    Fixes p (drive s a b)
  warp_trace {p v} (hv : pull₁ (tangent p) v = 0) (u) :
    pull₁ (tangent p) (warp 0 v u).A = pull₁ (tangent p) u.A ∧
    pull₂ (tangent p) (warp 0 v u).r = pull₂ (tangent p) u.r

  /- Changes on fields. -/
  cdAt_moved {σ p k} (hk : k ≤ ∞) (hσ : CmAt ESU k σ p) :
    CdAt ESU ESU k (moved σ) p
  cmAt_changeRaw {σ u p k} (hk : k ≤ ∞)
      (hσ : CmAt ESU (k+1) σ p) (hu : CmAt ESU k u (moved σ p)) :
    CmAt ESU k (changeRaw σ u) p
  drive_iff {σ} {u : ESU → Raw} {p} (h : (u (moved σ p)).cof.det ≠ 0) (b) :
    diff (changeRaw σ u p) 0 = b ↔
    Ederiv 0 σ p = drive (σ p) (diff (u (moved σ p))) b
  fixes_connDiff₀ {σ p} (h : CmAt ESU 1 σ p)
      (hp : p ∈ closure (interior {x | Fixes x (σ x)})) :
    ∀ i, Fixes p (connDiff₀ σ p i)
  good_changeRaw {σ p} {u : ESU → Raw} (hσ : CmAt ESU 1 σ p)
      (hp : p ∈ closure (interior {x | Fixes x (σ x)}))
      (hu : RawGood (moved σ p) (u (moved σ p))) :
    RawGood p (changeRaw σ u p)
  trace_connDiff₀ {σ p} {t : ℝ} (hσ : CmAt ESU 1 σ p)
      (hw : ∀ x : ESU, x.1 ≤ t → ESU.z x = 0 → σ x = 0)
      (hp : p.1 ≤ t) (hz : ESU.z p = 0) :
    pull₁ (tangent p) (connDiff₀ σ p) = 0
  edge_changeRaw {σ p} {t : ℝ} (hσ : CmAt ESU 1 σ p)
      (hw : ∀ x : ESU, x.1 ≤ t → ESU.z x = 0 → σ x = 0)
      (hp : p.1 ≤ t) (hz : ESU.z p = 0) (u) :
    RawEdge p (changeRaw σ u p - u p)

  /- Differential geometry, in the local parametrization ball. -/
  jac_moved {σ p} (h : CmAt ESU 1 σ p) (hs : ‖σ p‖ < radius) :
    ESU.coframe (moved σ p) * jac ESU ESU (moved σ) p * ESU.frame p =
      jacWarp (σ p) (connDiff₀ σ p)
  changeRaw_eq {σ p} (h : CmAt ESU 1 σ p) (hs : ‖σ p‖ < radius) (u) :
    changeRaw σ u p =
      gaugeRawAt (rotor (σ p)) (Ed (rotor ∘ σ) p)
        (pullRawAt (jacWarp (σ p) (connDiff₀ σ p)) (u (moved σ p)))
  rawError_changeRaw {σ u p} (h : CmAt ESU 2 σ p) (hs : ‖σ p‖ < radius)
      (hu : CmAt ESU 1 u (moved σ p)) (Y) :
    rawError (changeRaw σ u) p (currentWarp (σ p) (connDiff₀ σ p) Y) =
      errorWarp (σ p) (connDiff₀ σ p) (rawError u (moved σ p) Y)

export SplitAPI
  (smooth_splitConn smooth_splitHigh smooth_rShift smooth_resplitAt smooth_recConn smooth_recHigh
   smooth_toPhaseError smooth_toRawError linear_toPhaseError linear_toRawError
   toPhaseError_toRawError toRawError_toPhaseError toPhaseError_zero_potential
   toRawError_zero_potential good_toRaw good_resplitAt solder_resplitAt splitConn_toRaw
   splitHigh_toRaw resplit_toRaw toRaw_resplit cmAt_resplit phaseError_resplit connDiff_eq
   highDiff₂_highDiff highDiff₂_eq traceOne_insert_time trace_highDiff trace_rShift edge_iff
   rawEdge_zero rawEdge_sub rawEdge_add slab_thick connDiff₀_zero_on highDiff_eqOn tangent_time
   fixes_add fixes_sub fixes_insert
   connDiff₀_sub connDiff_sub connDiff₂_sub highDiff₀_sub highDiff_sub highDiff₂_sub
   smooth_diff cm_phase_c grading)

export ChangeAPI
  (radius_pos rotor_gauge factor_pos step_zero via_zero rotor_zero tilt_zero jacWarp_zero
   diffWarp_zero warp_zero errorWarp_zero smooth_step_time smooth_step_space smooth_rotor
   smooth_tilt smooth_tilt_symm smooth_factor smooth_multiplier smooth_jacWarp smooth_diffWarp
   smooth_warp smooth_errorWarp smooth_currentWarp linear_errorWarp currentWarp_of_zero
   smooth_driveRow smooth_drive I_via z_via diff_warp cofr_diff cof_warp metric_warp
   fixes_diffWarp good_warp driveRow_iff drive_zero fixes_drive warp_trace cdAt_moved
   cmAt_changeRaw drive_iff fixes_connDiff₀ good_changeRaw trace_connDiff₀ edge_changeRaw
   jac_moved changeRaw_eq rawError_changeRaw)

/-! ## Composite operation -/

variable {f g : ESU → Phase} {u : ESU → Raw} {p : ESU} {t : ℝ}
  {σ : ESU → TAlg} {c : ESU → Frm LorAlg}

lemma cm_toRaw [RawAPI] (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (toRaw f) :=
  fun p => cmAt_toRaw le_rfl (hf p)

lemma cm_resplit [SplitAPI] (hc : Cm ESU ∞ c) (hu : Cm ESU ∞ u) :
    Cm ESU ∞ (resplit c u) :=
  fun p => cmAt_resplit le_rfl (hc p) (hu p)

variable [Kinematics]

lemma cm_changeRaw [ChangeAPI] (hσ : Cm ESU ∞ σ) (hu : Cm ESU ∞ u) :
    Cm ESU ∞ (changeRaw σ u) :=
  fun p => cmAt_changeRaw le_rfl (hσ p) (hu _)

/-- Combine change of points and frames with change of splitting on a history.
Identities stated here for smooth fields (on regions where the change is
admissible). -/
def gauging (σ : ESU → TAlg) (c : ESU → Frm LorAlg) (f : ESU → Phase) :=
  resplit c (changeRaw σ (toRaw f))

lemma cm_gauging [RawAPI] [SplitAPI] [ChangeAPI]
    (hσ : Cm ESU ∞ σ) (hc : Cm ESU ∞ c) (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (gauging σ c f) :=
  cm_resplit hc (cm_changeRaw hσ (cm_toRaw hf))

lemma gauging_c (σ c f p) : (gauging σ c f p).c = c p := rfl

lemma gauging_a (σ c f p) :
    (gauging σ c f p).a = splitConn (c p) (changeRaw σ (toRaw f) p) := rfl

lemma gauging_high (σ c f p) :
    highDiff (fun x => (gauging σ c f x).c) p + (gauging σ c f p).F =
      splitHigh (c p) (changeRaw σ (toRaw f) p) :=
  add_sub_cancel _ _

lemma changeRaw_I [ChangeAPI] (hp : Fixes p (σ p)) (f) :
    (changeRaw σ (toRaw f) p).I = ESU.I₀ p :=
  I_via hp

variable [SplitAPI] [ChangeAPI]

lemma toRaw_gauging (hp : Fixes p (σ p)) (c f) :
    toRaw (gauging σ c f) p = changeRaw σ (toRaw f) p :=
  toRaw_resplit (changeRaw_I hp f) _

lemma good_gauging (hσ : Cm ESU ∞ σ)
    (hp : p ∈ closure (interior {x | Fixes x (σ x)}))
    (hf : (f (moved σ p)).Good (moved σ p)) (c) :
    (gauging σ c f p).Good p :=
  good_resplitAt (good_changeRaw ((hσ p).of_le (by decide)) hp (good_toRaw hf)) _ _

lemma gauging_id (hσ : Cm ESU ∞ σ) (hc : Cm ESU ∞ c) (hf : Cm ESU ∞ f)
    {s : Set ESU} (hs : s ⊆ closure (interior s)) (hzero : EqOn σ 0 s)
    (hc' : EqOn c (fun x => (f x).c) s)
    (hp : p ∈ s) (hg : (f p).Good p) :
    gauging σ c f p = f p := by
  have h₁ : σ p = 0 := hzero hp
  have h₂ : connDiff₀ σ p = 0 := connDiff₀_zero_on hσ hs hzero hp
  have h₃ := highDiff_eqOn hc (cm_phase_c hf) hs hc' hp
  rw [gauging, resplit, changeRaw, moved, h₁, h₂, via_zero, warp_zero, h₃, hc' hp]
  exact resplit_toRaw hg

lemma residual_gauging [RawAPI] (hσ : Cm ESU ∞ σ)
    (hc : Cm ESU ∞ c) (hf : Cm ESU ∞ f) (hs : ‖σ p‖ < radius)
    (hp : p ∈ closure (interior {x | Fixes x (σ x)})) :
    residual (gauging σ c f) p = toPhaseError (c p)
      (errorWarp (σ p) (connDiff₀ σ p)
        (toRawError (f (moved σ p)).c (residual f (moved σ p)))) := by
  have hu := cm_toRaw hf
  have cov := rawError_changeRaw ((hσ p).of_le (by decide)) hs
    ((hu _).of_le (by decide)) 0
  rw [currentWarp_of_zero, rawError_toRaw ((hf _).of_le (by decide))] at cov
  have hx : p ∈ closure (interior {x | (changeRaw σ (toRaw f) x).I = ESU.I₀ x}) :=
    closure_mono (interior_mono (fun _ h => changeRaw_I h f)) hp
  have out := phaseError_resplit ((hc p).of_le (by decide))
    ((cm_changeRaw hσ hu p).of_le (by decide)) hx 0
  rw [cov] at out
  exact out

lemma solder_gauging [RawAPI] (σ c f p) :
    (gauging σ c f p).solder =
      multiplier (σ p) * (f (moved σ p)).solder * jacWarp (σ p) (connDiff₀ σ p) := by
  rw [gauging, resplit, solder_resplitAt, changeRaw, cof_warp, toRaw_cof]

lemma metric_gauging [RawAPI] (σ c f p) :
    (gauging σ c f p).metric =
      Cartan.factor (rotor (σ p)) ^ 2 •
        SmoothBranching.pull (f (moved σ p)).metric (jacWarp (σ p) (connDiff₀ σ p)) := by
  have e : ESU.eta = SmoothBranching.eta 4 := by
    unfold ESU.eta SmoothBranching.eta
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold Phase.metric
  rw [gauging, resplit, solder_resplitAt, changeRaw, ← toRaw_cof, e]
  exact metric_warp ..

/-- Preservation of wall conditions relative to any background with zero
potential. Trace assumptions are on the wall through time `t`. -/
lemma edge_gauging (hσ : Cm ESU ∞ σ)
    (hc : Cm ESU ∞ c) (hf : Cm ESU ∞ f) (hg : ∀ x, (g x).c = 0)
    (hw : ∀ x : ESU, x.1 ≤ t → ESU.z x = 0 → σ x = 0)
    (ht : ∀ x : ESU, x.1 ≤ t → ESU.z x = 0 → traceOne x (c x))
    (he : ∀ x : ESU, x.1 ≤ t → ESU.z x = 0 → Edge x (f x - g x))
    (hp : p ∈ closure (interior {x | Fixes x (σ x)}))
    (hpt : p.1 ≤ t) (hz : ESU.z p = 0) (hgood : (f p).Good p) :
    Edge p (gauging σ c f p - g p) := by
  have hraw : RawGood p (changeRaw σ (toRaw f) p) := by
    apply good_changeRaw ((hσ p).of_le (by decide)) hp
    rw [moved, hw p hpt hz, via_zero]
    exact good_toRaw hgood
  have hout : (gauging σ c f p).Good p := good_resplitAt hraw _ _
  have hback : toRaw (gauging σ c f) p = _ := toRaw_resplit hraw.infEq c
  have htrace : ∀ x : ESU, x.1 ≤ t → ESU.z x = 0 → traceOne x (f x).c := by
    intro x h h'
    have j : traceOne x ((f x).c - (g x).c) := (he x h h').c
    rwa [hg, sub_zero] at j
  have hold := (edge_iff hz hgood hg (htrace p hpt hz)
    (trace_highDiff ((cm_phase_c hf p).of_le (by decide)) htrace hpt hz)).mp (he p hpt hz)
  rw [edge_iff hz hout hg (ht p hpt hz)
    (trace_highDiff ((hc p).of_le (by decide)) ht hpt hz), hback,
    ← sub_add_sub_cancel (changeRaw _ _ p) (toRaw f p)]
  exact rawEdge_add (edge_changeRaw ((hσ p).of_le (by decide)) hw hpt hz _) hold

omit [SplitAPI] in
/-- Prescription of temporal split connection component. -/
lemma drive_gauging [RawAPI] (hp : Fixes p (σ p))
    (hd : (f (moved σ p)).solder.det ≠ 0) (c b) :
    (gauging σ c f p).a 0 = b ↔
      Ederiv 0 σ p = drive (σ p) (diff (toRaw f (moved σ p)))
        (b + insertJ (ESU.I₀ p) (c p 0)) := by
  rw [← toRaw_cof] at hd
  rw [← drive_iff hd, gauging_a, splitConn, changeRaw_I hp, Pi.sub_apply, sub_eq_iff_eq_add]
  rfl

lemma drive_gauging_fixes {b} (hp : Fixes p (σ p))
    (hf : (f (moved σ p)).Good (moved σ p))
    (hb : Fixes p b) (v) :
    Fixes p (drive (σ p) (diff (toRaw f (moved σ p)))
      (b + insertJ (ESU.I₀ p) v)) :=
  fixes_drive hp (good_toRaw hf).fixes (fixes_add hb (fixes_insert _ _))

lemma drive_gauging_wall [RawAPI] {w b}
    (hσ : σ p = 0) (hz : ESU.z p = 0) (hw : traceOne p w)
    (hd : (f p).solder.det ≠ 0) (hf : traceOne p (f p).c) (hb : b = (f p).a 0) :
    drive (σ p) (diff (toRaw f (moved σ p))) (b + insertJ (ESU.I₀ p) (w 0)) = 0 := by
  have ho := congrFun (splitConn_toRaw f p) 0
  change diff (toRaw f p) 0 - insertJ (ESU.I₀ p) ((f p).c 0) = _ at ho
  rw [traceOne_insert_time hz hf, sub_zero] at ho
  rw [moved, hσ, via_zero, traceOne_insert_time hz hw, add_zero, hb, ← ho]
  apply drive_zero
  rwa [cofr_diff, toRaw_cof]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter
