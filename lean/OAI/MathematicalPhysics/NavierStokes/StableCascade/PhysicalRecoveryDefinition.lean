module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.DuhamelBalance
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Epoch
public import OAI.Analysis.Calculus.JetBounds.Definition
import OAI.Analysis.Calculus.JetBounds.Basic

/-! # GH interface (Paper IV)

The outer lab argument. Compare velocity with a model, via approximate curl
agreement on a very large ball. Bootstrap the upper envelope, march the physical
clock and control higher derivatives of the lab trajectory. This also uses a
global mild equation and the seed. See `PhysicalRecovery.game` (`PhysicalRecovery/Game.lean`).

The GH output is in the form of a persistent invariant for an online strategy
against model proposals. The hypothesis needed by GH about these proposals
(small curl error) is what the local window hypotheses of the cascade certificate
are for. Conversely, GH supplies actual trajectory *inputs* meeting a set of
specifications (`Trace`).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory
open scoped ContDiff

namespace StableCascade

open scoped FastVector

/-!
## Physical trajectory interface

These properties of the *lab* trajectory are used by the GH argument
(Paper IV). `v` is the velocity used for readout and marching;
`w` is an allowed small drift, e.g. for jump stability. The nonlinear term
uses `v + w`. The vorticity equation only needs to hold from the left.
-/

/-- Right hand side of the curl evolution with drift. -/
def drivenCurlRhs (ν : ℝ) (v w : R3 → R3) (x : R3) : R3 :=
  ν • coordLaplacian (curl v) x + advect (curl (v + w)) (v + w) x - advect (v + w) (curl (v + w)) x

/-- Spatial smoothness; mild identity on the whole slab,
with general stress `F`. -/
structure Forced (ν : ℝ) (v : ℝ → R3 → R3) (F : ℝ → R3 → Mat 3 3)
    (a b : ℝ) : Prop where
  smooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (v t)
  mild : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → ∀ x,
    BoundedMild.Balance s t (v t x) (heat (ν * (t - s)) (v s) x)
      (fun r => stokes (ν * (t - r)) (F r) x)

/-- The case with drift. -/
abbrev DriftSlab (ν : ℝ) (v w : ℝ → R3 → R3) (a b : ℝ) : Prop :=
  Forced ν v (fun t => BoundedMild.tensor (v t + w t)) a b

/-- Properties needed on the physical velocity over a closed interval of time. -/
structure DriftRegularOn (ν : ℝ) (k : ℕ) (σ : ℝ) (v w : ℝ → R3 → R3) (a b : ℝ) : Prop
    extends DriftSlab ν v w a b where
  bc : ∃ C : ℝ, ∀ t ∈ Icc a b, JetBoundOn k 1 1 (v t) univ C
  small : ∀ t ∈ Icc a b, JetBoundOn k 1 1 (w t) univ σ
  sol : ∀ t ∈ Icc a b, ∀ x, coordDivergence (v t) x = 0
  pde : ∀ t ∈ Ioc a b, ∀ x,
    HasDerivWithinAt (fun s => curl (v s) x)
      (drivenCurlRhs ν (v t) (w t) x) (Iic t) t

/-- A regular physical trajectory on a positive lifespan, with continuation
from a uniform speed bound on approach to a finite end. -/
structure DriftRegular (ν : ℝ) (k : ℕ) (σ : ℝ) (life : EReal) (v w : ℝ → R3 → R3) : Prop where
  pos : 0 < life
  reg : ∀ T : ℝ, 0 ≤ T → (T : EReal) < life → DriftRegularOn ν k σ v w 0 T
  extend : ∀ T C : ℝ, 0 ≤ T →
    (∀ t ∈ Icc 0 T, (t : EReal) < life → ∀ x, ‖v t x‖ ≤ C) → (T : EReal) < life

/-! ## Invariant for the online strategy -/

/-- Right hand side of the curl evolution (real Navier–Stokes). -/
def curlRhs (ν : ℝ) (u : R3 → R3) (x : R3) : R3 :=
  ν • coordLaplacian (curl u) x + advect (curl u) u x - advect u (curl u) x

namespace PhysicalRecovery

/-- Parameters. Take `J ≥ P ^ N`, where `N` can be demanded arbitrarily
large depending only on the derivative count `k`. -/
structure Param where
  k : ℕ
  ν : ℝ
  P : ℝ
  Q : ℝ
  J : ℝ
  A : ℝ
  R : ℝ
  h : ℝ
  δ : ℝ
  B : ℝ
  order : 5 ≤ k
  B_lb : 100 ≤ B
  capacity : B ^ (16 * (k + 10)) ≤ Q
  coarse : 2 * Q ≤ P
  large : P ^ 32 ≤ J
  visc : ν ∈ Icc (1 / P) P
  active : J ≤ A
  giant : A ≤ R
  curl_pos : 0 < h
  delta_pos : 0 < δ
  small : (h + A ^ 2 / Real.sqrt R) * J ^ 20 ≤ δ ^ 3
  delta_le : δ ≤ 1 / P

/-- The radial weight in epoch coordinates. -/
def d (x : R3) : ℝ := 1 + ‖x‖

theorem one_le_d (x : R3) : 1 ≤ d x := le_add_of_nonneg_right (norm_nonneg _)

theorem d_pos (x : R3) : 0 < d x := lt_of_lt_of_le zero_lt_one (one_le_d x)

namespace Param

variable (p : Param)

theorem k_lb : 3 ≤ p.k := le_trans (by decide) p.order

theorem one_le_B : 1 ≤ p.B := le_trans (by norm_num) p.B_lb

theorem B_pos : 0 < p.B := lt_of_lt_of_le zero_lt_one p.one_le_B

theorem pow_le_Q {m : ℕ} (hm : m ≤ 16 * (p.k + 10)) : p.B ^ m ≤ p.Q :=
  (pow_le_pow_right₀ p.one_le_B hm).trans p.capacity

theorem B_le_Q : p.B ≤ p.Q := by simpa using p.pow_le_Q (m := 1) (by omega)

theorem Q_lb : 10 ≤ p.Q := le_trans (by norm_num) (p.B_lb.trans p.B_le_Q)

theorem Q_pos : 0 < p.Q := lt_of_lt_of_le (by norm_num) p.Q_lb

theorem Q_le : p.Q ≤ p.P :=
  (le_mul_of_one_le_left p.Q_pos.le one_le_two).trans p.coarse

theorem P_lb : 10 ≤ p.P := p.Q_lb.trans p.Q_le

theorem one_le_P : 1 ≤ p.P := le_trans (by norm_num) p.P_lb

theorem P_pos : 0 < p.P := lt_of_lt_of_le zero_lt_one p.one_le_P

theorem one_le_J : 1 ≤ p.J := (one_le_pow₀ p.one_le_P).trans p.large

theorem ν_pos : 0 < p.ν := lt_of_lt_of_le (one_div_pos.mpr p.P_pos) p.visc.1

theorem one_le_A : 1 ≤ p.A := p.one_le_J.trans p.active

theorem one_le_R : 1 ≤ p.R := p.one_le_A.trans p.giant

/-- Conditions on a predicted velocity in local units. -/
structure Model (w : R3 → R3) : Prop where
  jet : ∀ x, JetBoundAt 3 1 (d x) w x (p.P / d x)
  sol : ∀ x, coordDivergence w x = 0

/-- Curl test (on a ball with intermediate radius). -/
def CurlClose (u w : R3 → R3) : Prop :=
  ∀ x, d x ≤ Real.sqrt p.R → ‖curl u x - curl w x‖ ≤ p.h / d x ^ 2

/-- Velocity recovery through two derivatives (even beyond active ball). -/
def Close (u w : R3 → R3) : Prop :=
  ∀ x, d x ≤ p.A ^ 2 → JetBoundAt 2 1 (d x) (u - w) x (p.δ / d x)

theorem Close.value {p : Param} {u w} (h : p.Close u w) (x : R3) (hx : d x ≤ p.A) :
    ‖u x - w x‖ ≤ p.δ / d x :=
  (h x (hx.trans (le_self_pow₀ p.one_le_A (by decide)))).norm_le

end Param

/-!
## Kernel estimates used in the strategy

* `Interior`: recover higher and temporal regularity on a mild slab with
  a small drift, under a global velocity bound with an envelope. The
  weight radius is affine in distance, possibly
  capped; the *same* weight works across an arbitrarily long time interval.
  We need no uniform energy bound and make no use of spatial compactness.
  Losses are polynomial, also in the inverse viscosity.
* `CurlEstimate`: local velocity bound from a curl bound and a low-frequency
  error paid by velocity on a distant shell.

These replace (for the physical fields) the frequency splitting and cylinder
arguments in Subsections GH.b1 and GH.b2 of Paper IV. See also the invariant
proof for how to propagate the velocity envelope.
-/

open scoped Real

/-- Parameters for the weight radius. -/
structure Radius where
  center : R3
  base : ℝ
  cap : ℝ
  base_pos : 0 < base
  cap_pos : 0 < cap

namespace Radius

variable (r : Radius)

def toFun (x : R3) : ℝ := min r.cap (r.base + ‖x - r.center‖)

instance : CoeFun Radius (fun _ => R3 → ℝ) := ⟨toFun⟩

theorem eq (x : R3) : r x = min r.cap (r.base + ‖x - r.center‖) := rfl

theorem le_cap (x : R3) : r x ≤ r.cap := min_le_left ..

theorem pos (x : R3) : 0 < r x :=
  lt_min r.cap_pos (add_pos_of_pos_of_nonneg r.base_pos (norm_nonneg _))

theorem center_le (x : R3) : r r.center ≤ r x := by
  rw [r.eq, sub_self, norm_zero, add_zero]
  exact min_le_min le_rfl (le_add_of_nonneg_right (norm_nonneg _))

theorem triangle (x y : R3) : r x ≤ r y + ‖x - y‖ := by
  rw [r.eq y, ← min_add_add_right]
  refine le_min ((r.le_cap x).trans (le_add_of_nonneg_right (norm_nonneg _))) ?_
  apply (min_le_right _ _).trans
  rw [add_assoc, add_comm _ ‖x - y‖]
  exact add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub x y r.center)

end Radius

/-- Weighted conclusions: the velocity has degree -1, and we pay two extra
inverse lengths for the time differences. -/
structure Envelope (k : ℕ) (r : Radius) (C : ℝ) (v : ℝ → R3 → R3) (I : Set ℝ) :
    Prop where
  jet : ∀ t ∈ I, ∀ x, JetBoundAt k 1 (r x) (v t) x (C / r x)
  time {s t} : s ∈ I → t ∈ I → ∀ x,
    JetBoundAt (k - 2) 1 (r x) (v t - v s) x (C * |t - s| / r x ^ 3)

/-- A priori estimates through the initial time with polynomial losses.
For `v`, the only quantitative hypothesis along the open interval is on speed.
The drift `w` can be zero. -/
def Interior (k N : ℕ) : Prop :=
  ∀ (r : Radius) {B ν a b : ℝ} {v w : ℝ → R3 → R3},
    10 ≤ B → ν ∈ Icc (1 / B) B → DriftSlab ν v w a b →
    (∃ C : ℝ, ∀ t ∈ Icc a b, JetBoundOn k 1 1 (v t) univ C) →
    (∀ t ∈ Icc a b, ∀ x, JetBoundAt k 1 (r x) (w t) x (1 / r x)) →
    (∀ x, JetBoundAt k 1 (r x / B) (v a) x (B / r x)) →
    (∀ t ∈ Icc a b, ∀ x, ‖v t x‖ ≤ B / r x) →
    Envelope k r (B ^ N) v (Icc a b)

/-- Velocity recovery on a large ball. -/
def CurlEstimate (C : ℝ) : Prop :=
  ∀ {f : R3 → R3} {L h B : ℝ}, 0 < L → 0 ≤ h → 0 ≤ B → ContDiff ℝ 1 f →
    (∀ x, coordDivergence f x = 0) →
    (∀ x, d x ≤ L → ‖f x‖ ≤ B / d x) →
    (∀ x, d x ≤ L → ‖curl f x‖ ≤ h / d x ^ 2) →
    ∀ x, d x ≤ L / 8 → ‖f x‖ ≤ C * (h / d x + B / L)

/-! ## Full invariant -/


namespace Param

variable (p : Param)

/-- Weight radius in lab lengths; freeze at epoch `e`. -/
def weightRadius (e : Epoch) : Radius :=
  ⟨e.f.c, p.B ^ 4 * e.f.l, p.R, mul_pos (pow_pos p.B_pos _) e.f.pos,
    zero_lt_one.trans_le p.one_le_R⟩

theorem weight_eq (e) (x : R3) :
    p.weightRadius e x = min p.R (p.B ^ 4 * e.f.l + ‖x - e.f.c‖) := rfl

def hill (x : R3) := p.B ^ 4 + ‖x‖

theorem d_le (x) : d x ≤ p.hill x := add_le_add (one_le_pow₀ p.one_le_B) le_rfl

/-- Standard radius in epoch units, capped at R. -/
def core : Radius :=
  ⟨0, p.B ^ 4, p.R, pow_pos p.B_pos _, zero_lt_one.trans_le p.one_le_R⟩

theorem core_eq (x) : p.core x = min p.R (p.hill x) := by
  simp only [Radius.eq, core, sub_zero, hill]

theorem one_le_core (x) : 1 ≤ p.core x := by
  rw [core_eq]
  exact le_min p.one_le_R ((one_le_d x).trans (p.d_le x))

/-- Weighted seed condition for a smooth launch. Note the cap at the giant radius. -/
structure Start (v₀ : R3 → R3) : Prop where
  jet : ∀ x, JetBoundAt p.k 1 (p.core x) v₀ x (p.P / p.core x)
  sharp : ∀ x, JetBoundAt 1 1 (p.core x) v₀ x (p.Q / 2 / p.core x)

/-- Sharp price on the active ball (before moving time forward). -/
def Footprint (u : R3 → R3) : Prop :=
  ∀ x, p.hill x ≤ p.A → JetBoundAt 1 1 (p.hill x) u x (p.Q / 4 / p.hill x)

/-- Tests through one epoch (the last may be partial). Weight radius
frozen at that epoch; cheap first derivatives; approximate vorticity
PDE in lab coordinates (left derivatives up to right endpoint). -/
structure Trace (ε : ℝ) (v : ℝ → R3 → R3) (e : Epoch) (T : ℝ) : Prop where
  ε_nonneg : 0 ≤ ε
  nonneg : 0 ≤ e.t
  len : e.f.l ≤ 1
  envelope : Envelope p.k (p.weightRadius e) p.J v (Icc 0 (e.timeLab T))
  sharp : ∀ t ∈ Icc 0 (e.timeLab T), ∀ x,
    JetBoundAt 1 1 (p.weightRadius e x) (v t) x (p.Q / p.weightRadius e x)
  lab_smooth {t} : t ∈ Icc 0 T → ContDiff ℝ ∞ (v (e.timeLab t))
  sol {t} : t ∈ Icc 0 T → ∀ x, coordDivergence (e.rescale v t) x = 0
  vort : ∀ t ∈ Ioc e.t (e.timeLab T), ∀ x, ∃ y,
    HasDerivWithinAt (fun s => curl (v s) x) y (Iic t) t ∧
    ‖y - curlRhs p.ν (v t) x‖ * e.f.l ^ 4 ≤ ε / (p.P * p.R) ^ 4

end Param

/-- Properties supplied by GH to an induction over finer mesh points.
The predicate `I` is indexed by the current epoch and the elapsed local time. -/
structure Invariant (p : Param) (ε : ℝ) (life : EReal) (v : ℝ → R3 → R3)
    (I : Epoch → ℝ → Prop) : Prop where
  base : I .initial 0
  trace : ∀ {e T}, I e T → p.Trace ε v e T
  reached : ∀ {e T}, I e T → (e.timeLab T : EReal) < life
  restore : ∀ {e T}, I e T → ∀ {w}, p.Model w → p.CurlClose (e.rescale v T) w →
    p.Close (e.rescale v T) w
  step : ∀ {e T}, I e T → ∀ {T'}, T ≤ T' → T' ≤ 2 → T' - T ≤ 1 / p.J →
    (T < T' → p.Footprint (e.rescale v T)) → I e T'
  shift : ∀ {e T}, I e T → ∀ {e' : Epoch}, e'.t = e.timeLab T → e'.f.l ≤ e.f.l / 2 →
    dist e'.f.c e.f.c ≤ p.B ^ 3 * e.f.l → I e' 0

end StableCascade.PhysicalRecovery

end

end OAI.MathematicalPhysics.NavierStokes
