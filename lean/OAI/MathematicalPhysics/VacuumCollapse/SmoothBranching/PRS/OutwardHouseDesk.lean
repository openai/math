module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# Station desk

Common data and notions of closeness at a single (possibly mixed) WKB
station in the branching construction. The period may cover smaller raw
periods. It is fixed throughout the solve. Weather notions here are the
purely field-based part of the interface; in particular the weight itself
must go on to obey propagation conditions, and the station must be
equipped for the auxiliary machine and for the split mechanism that
replaces a launch coupling.

In this file all objects on the cylinder (Cartesian metrics, stresses,
gauges) are **already** radius normalized, as in the definitions of
`grav` and `gau`. This applies also to `rj1`. `CdNegl` is smaller than all
powers, through every ordinary order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Cyl
open Render (VField rj1 grav)
open scoped ContDiff FastInstances FastInstances.Normed

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def CdSlow (K : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ j : ℕ, f ≲g[Budget.subpow 0 K, cdGauge j] 1

def CdPoly (K : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ j : ℕ, f ≲g[Budget.poly 0 K, cdGauge j] 1

def CdNegl (K : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ j : ℕ, f ≺₀g[Budget.poly 0 K, cdGauge j] 1

end

namespace House

/-- Sliced in both chambers. -/
def outSlice (g : Fabric) : Prop :=
  ∀ b y, rad (sp y) ≤ 0.139 → Sliced (gout b g y)

/-- Raw stationary data common to preparing WKB approximate solutions,
solving exactly, and comparing emissions.

* `raw`: level-one anchor, typically obtained using the shadow of the
  location on the station path.
* `exact`: actual raw vacuum metric.
* `base`: smooth representative used in the WKB solve.
* `dRaw`, `d`: level-one and smooth damping fields.
* `toll`: growth threshold for testing large gaps.

This distinction lets us treat geometric-optics objects as smooth
to infinite order without requiring a smooth vacuum input path.
-/
structure Desk where
  K : Hy ℝ
  p : Hy ℕ
  raw : Hy Fabric
  exact : Hy Fabric
  base : Hy Fabric
  dRaw : Hy VField
  d : Hy VField
  toll : Hy ℝ

namespace Desk

variable (D : Desk)

/-- Time period in outward charts. -/
def P : Hy ℝ := shift D.p

structure RawOK : Prop where
  huge : Huge 1 D.K
  p_std : Std 1 D.p
  raw_std : Std 1 D.raw
  dRaw_std : Std 1 D.dRaw
  toll_std : Std 1 D.toll
  two_le_p : Ev (2 ≤ D.p)
  one_le_toll : Ev (1 ≤ D.toll)
  echo_raw : Ev (Echo D.p D.raw)
  echo_exact : Ev (Echo D.p D.exact)
  echo_base : Ev (Echo D.p D.base)
  echo_dRaw : Ev (Echo D.p D.dRaw)
  echo_d : Ev (Echo D.p D.d)
  cd_raw (j : ℕ) : Ev (IsCd j D.raw)
  cd_exact (j : ℕ) : Ev (IsCd j D.exact)
  cd_base : Ev (IsCd ∞ D.base)
  cd_dRaw (j : ℕ) : Ev (IsCd j D.dRaw)
  cd_d : Ev (IsCd ∞ D.d)
  good_raw : Ev (Good D.raw)
  good_exact : Ev (Good D.exact)
  slice_raw : Ev (outSlice D.raw)
  vac_raw : Ev (grav D.raw = 0)
  vac_exact : Ev (grav D.exact = 0)
  exact_near (j : ℕ) : D.exact - D.raw ≺₀g[Budget.level 1, cdGauge j] 1
  base_negl : CdNegl D.K (D.base - D.exact)
  d_near (j : ℕ) : D.d - D.dRaw ≺₀g[Budget.level 1, cdGauge j] 1

/-- Weight upper bound. -/
def Cover (R : Bool → Hy (V 4 → ℝ)) : Prop :=
  ∀ b (y : Hy (V 4)), R b y ≲[Budget.level 1] 1

variable (G : Hy Fabric) (R : Bool → Hy (V 4 → ℝ))

/-- Low shock assumptions, expressed as a power saving on first jets after
multiplication by the chamber weight. -/
structure GustLow : Prop where
  echo : Ev (Echo D.p G)
  cd : Ev (IsCd 1 G)
  close : G - D.base ≺₀g[Budget.subpow 0 D.K, cdGauge 0] 1
  weight (b : Bool) (y : Hy (V 4)) (hy : Ev (rad (sp y) ≤ 0.139)) :
    R b y * ‖rj1 G (putAt b y) - rj1 D.base (putAt b y)‖ ≺[Budget.subpow 0 D.K] 1

structure Gust : Prop extends GustLow D G R where
  poly : CdPoly D.K G

/-- The target setting in the calibrated equation changes very little.
This assumption is available after the gauge residual of an approximate
solution has been checked negligible. -/
def Dew : Prop :=
  gau D.d G - gau D.d D.base ≺₀g[Budget.subpow 0 D.K, cdGauge 1] 1

end Desk

end House

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
