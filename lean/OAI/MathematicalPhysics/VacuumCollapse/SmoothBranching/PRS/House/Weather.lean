module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity.GravityUltra

/-!
# Coefficient control across station regimes

Cutset for estimates on the raw background, its smooth representatives,
oscillating metrics and negligibly perturbed metrics. Use
`h := (hRaw : D.RawOK).report` to access all estimates.

The budget ladder is

* level 1 (near-standard after a phase shift; costs of base coefficients),
* subpower (used for *smallness* of low, possibly weighted differences),
* polynomial (costs of all derivatives on oscillating coefficients).

Warmth is just pointwise zero-jet proximity to raw on the cylinder. This
guarantees nondegeneracy and both slicing properties. A film is a warm
metric priced through every ordinary order by the budget; it need not be
internally smooth. Its Fade companions are films negligibly different
in this sense; the pair has negligible change of coefficients.

For a gust the changes in first jets may not be negligible. We assess
them also in chamber variables, exploiting smallness after multiplication
by the weight.

`Cover` here is just a level-one upper bound, not a propagation property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl
open Render (VField rj1 grav gravLin divert)
open Render.Gravity (Nondeg)
open EAlg WJ
open scoped ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4
local notation "T" => Ten ℝ
local notation "lv" => Budget.level 1

section

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev CdAll (B : Budget) (f : Hy (X4 → E)) : Prop :=
  ∀ j : ℕ, f ≲g[B, cdGauge j] 1

abbrev CdTiny (B : Budget) (f : Hy (X4 → E)) : Prop :=
  ∀ j : ℕ, f ≺₀g[B, cdGauge j] 1

def JetTinyAt (B : Budget) (f : Hy (E → F)) (y : Hy E) : Prop :=
  ∀ j : ℕ, Ev (ContDiffAt ℝ j f y) ∧ jnorm j f y ≺[B] 1

end

namespace Desk

abbrev fieldOfView (y : Hy X4) : Prop := Ev (rad (sp y) ≤ 0.139)

variable (D : Desk)

/-- A level-one standard chamber point near `y` modulo a time translation
by a (possibly nonstandard) number of periods. Raw coefficients of
interest at `y` near their level-one values. -/
structure View (y z : Hy X4) : Prop where
  hy : fieldOfView y
  hz : fieldOfView z
  std : Std 1 z
  phase : ∃ j : Hy ℤ, NearStd 1 z (y + tx ((j : ℝ) * D.P) 0)
  J (b : Bool) : NearStd 1 (putJac b z) (putJac b y)
  X (b : Bool) : NearStd 1 (lensX (putAt b) z) (lensX (putAt b) y)
  H (b : Bool) : NearStd 1 (lensH (putAt b) z) (lensH (putAt b) y)
  rj1 (b : Bool) : NearStd 1 (rj1 D.raw (putAt b z)) (rj1 D.raw (putAt b y))
  j1_outU (b : Bool) : NearStd 1 (j1 (outU b D.raw) z) (j1 (outU b D.raw) y)
  param (b : Bool) : NearStd 1
    (outParam b D.dRaw (-gau D.dRaw D.raw) (grav D.raw) z)
    (outParam b D.dRaw (-gau D.dRaw D.raw) (grav D.raw) y)

/-- Coefficient facts even without differentiability of the new metric. -/
structure Warm (G : Hy Fabric) : Prop where
  near (x : Hy X4) : ‖G x - D.raw x‖ ≺[lv] 1
  good : Ev (Good G)
  slice : Ev (outSlice G)
  cart {x : Hy X4} : Ev (x ≠ 0) → ∃ z : Hy T, NearStd 1 z (G x) ∧ Ev (Sliced (mat z))
  nondeg {x : Hy X4} : Ev (x ≠ 0) → Nondeg lv (G x)
  sound (x : Hy X4) : Ev (x ≠ 0) → ∀ y : Hy T, ‖y - G x‖ ≺₀[lv] 1 →
    ‖y‖ ≲[lv] 1 ∧ Ev (Sliced (mat y)) ∧ Nondeg lv y
  put {y z : Hy X4} : D.View y z → ∀ b : Bool, NearStd 1 (D.raw (putAt b z)) (G (putAt b y))
  U {y z : Hy X4} : D.View y z → ∀ b : Bool, NearStd 1 (outU b D.raw z) (outU b G y)
  gout {y z : Hy X4} : D.View y z → ∀ b : Bool, NearStd 1 (gout b D.raw z) (gout b G y)
  boundedM (b : Bool) {y : Hy X4} : fieldOfView y → ‖outM b G y‖ ≲[lv] 1
  boundedLinv (b : Bool) {y : Hy X4} : fieldOfView y → ‖(outL b G y)⁻¹‖ ≲[lv] 1

structure Film (B : Budget) (G : Hy Fabric) : Prop extends D.Warm G where
  level : lv ≤ B
  cost : CdAll B G
  grav : CdAll B (grav G)
  gravLin {h : Hy Fabric} : CdAll B h → CdAll B (gravLin G h)
  divert {s : Hy Fabric} : CdAll B s → CdAll B (divert G s)
  chr : CdAll B (puncture fun x => chr (rj1 G x))
  gau {d : Hy VField} : CdAll B d → CdAll B (gau d G)
  cut {d c : Hy VField} : CdAll B d → CdAll B c → CdAll B (cut d G c)
  lin {d : Hy VField} {h : Hy Fabric} : CdAll B d → CdAll B h → CdAll B (lin d G h)
  band {d : Hy VField} {h : Hy Fabric} : CdAll B d → CdAll B h → CdAll B (band d G h)
  d : CdAll B D.d
  outU (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt B 1 (outU b G) y
  L (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt B 1 (outL b G) y
  M (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt B 1 (outM b G) y
  Linv (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt B 1 (fun v => (outL b G v)⁻¹) y
  Minv (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt B 1 (fun v => (outM b G v)⁻¹) y
  A (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt B 1 (outA b G) y

structure Fade (B : Budget) (H G : Hy Fabric) : Prop where
  left : D.Film B H
  right : D.Film B G
  cost : CdTiny B (H - G)
  grav : CdTiny B (grav H - grav G)
  gravLin {k h : Hy Fabric} :
    CdAll B h → CdTiny B (k - h) → CdTiny B (gravLin H k - gravLin G h)
  divert {t s : Hy Fabric} :
    CdAll B s → CdTiny B (t - s) → CdTiny B (divert H t - divert G s)
  chr : CdTiny B
    ((puncture fun x => chr (rj1 H x)) - (puncture fun x => chr (rj1 G x)))
  gau_same {d : Hy VField} : CdAll B d → CdTiny B (gau d H - gau d G)
  gau {d' d : Hy VField} : CdAll B d → CdTiny B (d' - d) → CdTiny B (gau d' H - gau d G)
  cut {d' d c' c : Hy VField} : CdAll B d → CdTiny B (d' - d) →
    CdAll B c → CdTiny B (c' - c) → CdTiny B (cut d' H c' - cut d G c)
  lin {d' d : Hy VField} {k h : Hy Fabric} : CdAll B d → CdTiny B (d' - d) →
    CdAll B h → CdTiny B (k - h) → CdTiny B (lin d' H k - lin d G h)
  band {d' d : Hy VField} {k h : Hy Fabric} : CdAll B d → CdTiny B (d' - d) →
    CdAll B h → CdTiny B (k - h) → CdTiny B (band d' H k - band d G h)
  outU (b : Bool) {y : Hy X4} : fieldOfView y → JetTinyAt B (outU b H - outU b G) y
  L (b : Bool) {y : Hy X4} : fieldOfView y → JetTinyAt B (outL b H - outL b G) y
  M (b : Bool) {y : Hy X4} : fieldOfView y → JetTinyAt B (outM b H - outM b G) y
  Linv (b : Bool) {y : Hy X4} : fieldOfView y →
    JetTinyAt B (fun v => (outL b H v)⁻¹ - (outL b G v)⁻¹) y
  Minv (b : Bool) {y : Hy X4} : fieldOfView y →
    JetTinyAt B (fun v => (outM b H v)⁻¹ - (outM b G v)⁻¹) y
  A (b : Bool) {y : Hy X4} : fieldOfView y → JetTinyAt B (outA b H - outA b G) y

/-! ### Reports -/

/-- Estimates not depending on the metric or desk. -/
structure FrameReport : Prop where
  J (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt lv 1 (putJac b) y
  X (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt lv 1 (lensX (putAt b)) y
  H (b : Bool) {y : Hy X4} : fieldOfView y → AllJetAt lv 1 (lensH (putAt b)) y
  Xinv (b : Bool) {y : Hy X4} : fieldOfView y →
    AllJetAt lv 1 (fun z => (lensX (putAt b) z)⁻¹) y
  stress (b : Bool) {y : Hy X4} : fieldOfView y →
    AllJetAt lv 1 (fun z => stressMat (lensX (putAt b) z)) y
  stressInv (b : Bool) {y : Hy X4} : fieldOfView y →
    AllJetAt lv 1 (fun z => (stressMat (lensX (putAt b) z))⁻¹) y
  param {B : Budget} {d a : Hy VField} {w : Hy Fabric} :
    lv ≤ B → CdAll B d → CdAll B a → CdAll B w →
      ∀ (b : Bool) {y : Hy X4}, fieldOfView y → AllJetAt B 1 (outParam b d a w) y
  param_sub {B : Budget} {d' d a' a : Hy VField} {w' w : Hy Fabric} {η : Hy ℝ}
    (l : lv ≤ B) (k : ℕ) :
    Ev (IsCd 1 d) → Ev (IsCd 1 a) →
    d' - d ≲g[B, cdGauge (k + 1)] η → a' - a ≲g[B, cdGauge (k + 1)] η →
    w' - w ≲g[B, cdGauge k] η →
    ∀ (b : Bool) {y : Hy X4}, fieldOfView y →
      JetAt B k η (outParam b d' a' w' - outParam b d a w) y
  param_tiny {B : Budget} {d' d a' a : Hy VField} {w' w : Hy Fabric} :
    lv ≤ B → CdAll B d → CdTiny B (d' - d) →
    CdAll B a → CdTiny B (a' - a) → CdTiny B (w' - w) →
    ∀ (b : Bool) {y : Hy X4}, fieldOfView y →
      JetTinyAt B (outParam b d' a' w' - outParam b d a w) y
  param_close {B : Budget} {d' d a' a : Hy VField} {w : Hy Fabric} :
    lv ≤ B → Ev (IsCd 1 d) → Ev (IsCd 1 a) →
    d' - d ≺₀g[B, cdGauge 1] 1 → a' - a ≺₀g[B, cdGauge 1] 1 →
    ∀ (b : Bool) {y : Hy X4}, fieldOfView y →
      ‖outParam b d' a' w y - outParam b d a w y‖ ≺[B] 1

structure ShadowReport : Prop where
  rawOK : D.RawOK
  view {y : Hy X4} : fieldOfView y → ∃ z : Hy X4, D.View y z
  view_of_near {y z : Hy X4} : fieldOfView y → fieldOfView z → NearStd 1 z y → D.View y z
  warm {G : Hy Fabric} : (∀ x : Hy X4, ‖G x - D.raw x‖ ≺[lv] 1) → D.Warm G

structure FilmReport : Prop where
  dRaw : CdAll lv D.dRaw
  d : CdAll lv D.d
  d_near : CdTiny lv (D.d - D.dRaw)
  film {B : Budget} {G : Hy Fabric} : D.Warm G → lv ≤ B → CdAll B G → D.Film B G
  enlarge {B C : Budget} {G : Hy Fabric} : D.Film B G → B ≤ C → D.Film C G
  fade {B : Budget} {H G : Hy Fabric} :
    D.Film B G → CdTiny B (H - G) → D.Fade B H G
  raw : D.Film lv D.raw
  exact : D.Film lv D.exact
  base : D.Film lv D.base
  fade_base : D.Fade lv D.base D.raw
  fade_exact : D.Fade lv D.exact D.raw
  fade_negl : D.Fade (Budget.poly 0 D.K) D.base D.exact

structure CloseReport : Prop where
  rj1_base {y z : Hy X4} : D.View y z → ∀ b : Bool,
    NearStd 1 (rj1 D.raw (putAt b z)) (rj1 D.base (putAt b y))
  j1_outU_base {y z : Hy X4} : D.View y z → ∀ b : Bool,
    NearStd 1 (j1 (outU b D.raw) z) (j1 (outU b D.base) y)
  param_base {y z : Hy X4} : D.View y z → ∀ b : Bool,
    NearStd 1
      (outParam b D.dRaw (-gau D.dRaw D.raw) (grav D.raw) z)
      (outParam b D.d (-gau D.d D.base) (grav D.base) y)
  rj1_exact {y z : Hy X4} : D.View y z → ∀ b : Bool,
    NearStd 1 (rj1 D.raw (putAt b z)) (rj1 D.exact (putAt b y))
  j1_outU_exact {y z : Hy X4} : D.View y z → ∀ b : Bool,
    NearStd 1 (j1 (outU b D.raw) z) (j1 (outU b D.exact) y)
  param_exact {y z : Hy X4} : D.View y z → ∀ b : Bool,
    NearStd 1
      (outParam b D.dRaw (-gau D.dRaw D.raw) (grav D.raw) z)
      (outParam b D.d (-gau D.d D.exact) (grav D.exact) y)

local notation "Weights" => Bool → Hy (X4 → ℝ)

structure GustReport : Prop where
  warm_gust {G : Hy Fabric} {R : Weights} : D.GustLow G R → D.Warm G
  gust {G : Hy Fabric} {R : Weights} : D.Gust G R → D.Film (Budget.poly 0 D.K) G
  close {G : Hy Fabric} {R : Weights} : D.GustLow G R →
    ∀ (b : Bool) {y : Hy X4}, fieldOfView y →
      ‖outU b G y - outU b D.base y‖ ≺[Budget.subpow 0 D.K] 1
  weight {G : Hy Fabric} {R : Weights} : Cover R → D.GustLow G R →
    ∀ (b : Bool) {y : Hy X4}, fieldOfView y →
      R b y * ‖j1 (outU b G) y - j1 (outU b D.base) y‖ ≺[Budget.subpow 0 D.K] 1
  rj1_raw {G : Hy Fabric} {R : Weights} : D.GustLow G R →
    ∀ (b : Bool) {y : Hy X4}, fieldOfView y → 1 ≲[lv] R b y →
      ‖rj1 G (putAt b y) - rj1 D.raw (putAt b y)‖ ≺[lv] 1
  j1_outU_raw {G : Hy Fabric} {R : Weights} : D.GustLow G R →
    ∀ (b : Bool) {y : Hy X4}, fieldOfView y → 1 ≲[lv] R b y →
      ‖j1 (outU b G) y - j1 (outU b D.raw) y‖ ≺[lv] 1
  gustLow_transfer {H G : Hy Fabric} {R : Weights} :
    Cover R → D.GustLow G R → Ev (Echo D.p H) →
    H - G ≺₀g[Budget.subpow 0 D.K, cdGauge 1] 1 → D.GustLow H R
  gust_transfer {H G : Hy Fabric} {R : Weights} :
    Cover R → D.Gust G R → Ev (Echo D.p H) → CdNegl D.K (H - G) → D.Gust H R
  dew_transfer {H G : Hy Fabric} :
    D.Film (Budget.poly 0 D.K) G → D.Dew G → CdNegl D.K (H - G) → D.Dew H

structure Report : Prop extends
  FrameReport, D.ShadowReport, D.FilmReport, D.CloseReport, D.GustReport

end Desk

class WeatherAPI : Prop where
  report {D : Desk} : D.RawOK → D.Report
  frame : Desk.FrameReport
  gaugeFiber_all {B : Budget} {x : Hy (X4 × Jet1 T)} :
    ‖x‖ ≲[B] 1 → Nondeg B x.2.1 → AllJetAt B 1 (fun y => gaugeFiber y.1 y.2) x
  gaugeFiber_fderiv_all {B : Budget} {x : Hy (X4 × Jet1 T)} :
    ‖x‖ ≲[B] 1 → Nondeg B x.2.1 → AllJetAt B 1 (fun y => fderiv ℝ (gaugeFiber y.1) y.2) x
  cutFiber_all {B : Budget} {x : Hy (X4 × X4 × T × Jet1 X4)} :
    ‖x‖ ≲[B] 1 → Nondeg B x.2.2.1 →
      AllJetAt B 1 (fun y => cutFiber y.1 y.2.1 y.2.2.1 y.2.2.2) x

theorem Desk.RawOK.report [WeatherAPI] {D : Desk} (h : D.RawOK) : D.Report :=
  WeatherAPI.report h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House
