module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs

/-!
# High frequency suppression in the interior

We use an estimate for linear wave systems with scalar principal part on a
spacetime cylinder. The rays satisfy frequency-gain hypotheses robust to small
kicks. The estimate suppresses high frequency energy at sufficiently high order
over logarithmic windows (Cf. Cw and applications in Vu); this includes a direct
descent to the type-one band in the final region.

The estimate applies in two settings:

* coefficients and source of type one, up to high accuracy;
* coefficients rough, source and solution themselves small a level below.

The norm here is spacetime Sobolev, measured locally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped Extensions.Matrix

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "Mat4" => Mat 4 4

/-! ## Geometry -/

def cyl (R s t : ℝ) : Set X :=
  {x | rad (sp x) ≤ R ∧ x 0 ∈ Icc s t}

def logTime (h : ℝ) : ℝ :=
  Real.log h⁻¹

/-- Ray segment with velocity and force errors. -/
structure Track (J : Set X) (g : X → Mat4) (η s t : ℝ) (y p : ℝ → Y) : Prop where
  ord : s ≤ t
  mem : ∀ a ∈ Icc s t, tx a (y a) ∈ J
  nz : ∀ a ∈ Icc s t, p a ≠ 0
  continuous_y : ContinuousOn y (Icc s t)
  continuous_p : ContinuousOn p (Icc s t)
  vel : ∀ a ∈ Ico s t, ∃ v, HasDerivWithinAt y v (Ici a) a ∧
    ‖v - Bichar.vel (g (tx a (y a))) (p a)‖ ≤ η
  force : ∀ a ∈ Ico s t, ∃ f, HasDerivWithinAt p f (Ici a) a ∧
    ‖f - Bichar.force g (tx a (y a)) (p a)‖ ≤ η * ‖p a‖

/-- Frequency gains up to duration `C * logTime h`. -/
def Test (J : Set X) (g : X → Mat4) (h κ C Q ε : ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄ ⦃y p : ℝ → Y⦄, Track J g (logTime h ^ (-Q)) s t y p →
    t - s ≤ C * logTime h →
    ‖p t‖ ≤ h ^ (-ε / 8) * ‖p s‖ ∧
    (t - s = C * logTime h → ‖p t‖ ≤ h ^ (κ * C) * ‖p s‖)

theorem Test.mono {J J' : Set X} {g : X → Mat4} {h κ C Q ε : ℝ}
    (ht : Test J g h κ C Q ε) (hs : J' ⊆ J) : Test J' g h κ C Q ε := by
  intro s t y p track
  exact ht { track with mem := fun _ ha => hs (track.mem _ ha) }

/-- Uniform outward speed at the intermediate radius. -/
def Out (J : Set X) (g : X → Mat4) (r₁ c : ℝ) : Prop :=
  ∀ x ∈ J, rad (sp x) = r₁ → ∀ p : Y, p ≠ 0 → c ≤ sp x ⬝ᵥ Bichar.vel (g x) p

/-! ## Parameters -/

/-- Controls entering the energy level threshold. -/
structure Bounds where
  K : Set Mat4
  B : ℝ
  κ : ℝ

structure Bounds.Good (l : Bounds) : Prop where
  compact : IsCompact l.K
  sliced : ∀ G ∈ l.K, Sliced G
  B : 0 < l.B
  κ : 0 < l.κ

/-- Fixed constants, also in limit arguments. -/
structure Params where
  m : ℕ
  /-- Accuracy exponent. -/
  A : ℝ
  /-- Initial bound exponent. -/
  P₀ : ℝ
  /-- Global bound exponent. -/
  P : ℝ
  /-- Test window constant. -/
  C : ℝ
  /-- Kick smallness exponent. -/
  Q : ℝ
  /-- Window length parameter. -/
  D : ℝ
  /-- Slack in output type. -/
  ε : ℝ
  /-- Principal/reference metric closeness exponent. -/
  ρ : ℝ
  /-- Time strip width. -/
  d : ℝ
  r : ℝ
  r₁ : ℝ
  R : ℝ
  c : ℝ

structure Params.Good (q : Params) (l : Bounds) : Prop where
  A : 0 < q.A
  P₀ : 0 < q.P₀
  P : 0 < q.P
  C : 0 < q.C
  Q : 0 < q.Q
  D : q.A + q.P₀ + 10 + 100 * q.C + 100 / l.κ ≤ q.D
  ε : q.ε ∈ Ioc 0 1
  ρ : 0 < q.ρ
  d : 0 < q.d
  r : 0 < q.r
  r₁ : q.r < q.r₁
  R : q.r₁ < q.R
  c : 0 < q.c

/-! ## Windows -/

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Lower := (E × (Fin 4 → E)) →L[ℝ] E

structure Window where
  h : ℝ
  s : ℝ
  t : ℝ
  g : X → Mat4
  a : X → Mat4
  b : X → Lower E
  u : X → E
  f : X → E

variable {E}

def sob (J : Set X) (m : ℕ) (u : X → E) : ℝ :=
  (Gauge.L2 (volume.restrict J)).norm (jnorm m u)

def Nice (J : Set X) (u : X → E) : Prop :=
  ∀ x ∈ J, ContDiffAt ℝ ∞ u x

/-- Type one up to errors, through depth `N`. -/
def TypeOne (J : Set X) (m N : ℕ) (h P : ℝ) (u : X → E) : Prop :=
  ∃ v : X → E, Nice J v ∧
    (∀ k ≤ N, ∀ x ∈ J, jnorm k v x ≤ h ^ (-P - k)) ∧
    sob J m (u - v) ≤ h ^ N

namespace Window

variable (w : Window E) (q : Params)

def full : Set X :=
  cyl q.R w.s w.t

def initial : Set X :=
  cyl q.R w.s (w.s + q.d)

def target : Set X :=
  cyl q.r (w.t - 2*q.d) (w.t - q.d)

structure Good (l : Bounds) : Prop where
  h : w.h ∈ Ioo 0 1
  length : w.t - w.s ∈ Icc (q.D * logTime w.h) (2*q.D * logTime w.h)
  regular : ∀ x ∈ w.full q, Bichar.Regular w.g x
  range : ∀ x ∈ w.full q, w.g x ∈ l.K
  low_g : ∀ x ∈ w.full q, jnorm 2 w.g x ≤ l.B
  test : Test (w.full q) w.g w.h l.κ q.C q.Q q.ε
  out : Out (w.full q) w.g q.r₁ q.c
  nice_a : Nice (w.full q) w.a
  nice_b : Nice (w.full q) w.b
  nice_u : Nice (w.full q) w.u
  nice_f : Nice (w.full q) w.f
  sym : ∀ x ∈ w.full q, (w.a x).IsSymm
  pde : ∀ x ∈ w.full q, wavePrincipal (w.a x) w.u x = w.b x (w.u x, grad w.u x) + w.f x
  low_a : ∀ x ∈ w.full q, jnorm 20 w.a x ≤ l.B
  low_b : ∀ x ∈ w.full q, jnorm 20 w.b x ≤ l.B
  close : ∀ x ∈ w.full q, jnorm 1 (fun y => w.a y - (w.g y)⁻¹) x ≤ w.h ^ q.ρ
  bound : sob (w.full q) q.m w.u ≤ w.h ^ (-q.P)
  init : sob (w.initial q) q.m w.u ≤ w.h ^ (-q.P₀)

structure TypeCase (N : ℕ) : Prop where
  a : TypeOne (w.full q) (q.m-1) N w.h q.P w.a
  b : TypeOne (w.full q) (q.m-1) N w.h q.P w.b
  f : TypeOne (w.full q) (q.m-1) N w.h q.P w.f

structure RoughCase (N : ℕ) : Prop where
  a : sob (w.full q) (q.m-1) w.a ≤ w.h ^ (-q.P)
  b : sob (w.full q) (q.m-1) w.b ≤ w.h ^ (-q.P)
  u : sob (w.full q) (q.m-1) w.u ≤ w.h ^ N
  f : sob (w.full q) (q.m-1) w.f ≤ w.h ^ N

def Descends (n : ℕ) : Prop :=
  ∃ v : X → E, ContDiff ℝ ∞ v ∧
    (∀ k ≤ n, ∀ x, jnorm k v x ≤ w.h ^ (-q.P - 10 - (1+q.ε)*k)) ∧
    sob (w.target q) q.m (w.u - v) ≤ w.h ^ q.A

end Window

/-! ## Suppression -/

class Theory : Prop where
  suppression (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (l : Bounds) (hl : l.Good) :
    ∃ m₀ : ℕ, ∀ q : Params, q.Good l → m₀ ≤ q.m → ∀ n : ℕ,
    ∃ N : ℕ, ∃ δ > 0, ∀ w : Window E, w.h < δ → w.Good q l →
      (w.TypeCase q N → w.Descends q n) ∧
      (w.RoughCase q N → sob (w.target q) q.m w.u ≤ w.h ^ q.A)

export Theory (suppression)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High
