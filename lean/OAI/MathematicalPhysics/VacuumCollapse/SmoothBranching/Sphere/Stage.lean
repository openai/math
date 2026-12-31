module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Momentum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Spherical plumbing: the stage

SB Xb1–Xb2, V.C5.5. A `Stage` gives a realization of a pair of spherical
self-similar charts on the Cartesian cylinder, smoothly filled in towards
the positive-time end of the cylinder, with the true gas solution through
the neck. It serves as the setting for the (not necessarily spherical)
steering construction.

* The `shot` gives the underlying radial solutions in charts I,E before
  completion. Use `y` as radial coordinate in chart I, `x` in chart E;
  `x = Y - y`, both related throughout to the chamber radius `r` via the
  coordinate `height`. Chart I is used for `y < Y - h`, completed chart E
  for `x < Y - c`.
* `i,e,d` are portals realizing charts I,E in chamber variables. Time variables
  are `τ=s+lagI(y)`, `t=-s-lagE(x)` respectively (`s` denoting similarity time
  of the respective chart). The annular radial variable in chambers i,e is `r`;
  chamber d amounts to replacing `r` by the disk radius `diskSize r`.
  Chart and chamber are distinct: e.g. a chamber i point at large radius
  will use chart E, not I. Chamber time variables are temporal near the
  respective ends, with an overlap; they aren't assumed temporal throughout
  the chart.
* `I,E` (panels) realize the same charts in Cartesian variables, via portals.
  Cartesian time is temporal throughout the spacetime. The metric `g` is
  given in `Cyl.Fabric` format (packed symmetric tensor). The brightness
  root `root` uses the `Render.Gas` conventions with profile exponent 1.
* `Stage.Valid S n` specifies stage properties at an order `n≥3`;
  `Stage.SmoothAt n F p` regularity in a family (order `n` for `g,root`;
  `n+2` for radial data). `Stage.Show` sets up the family for the
  construction, with existence contract `Stages`.

This file also has some immediate API, e.g. arithmetic of the radial zones.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl
open Real (exp log)

/-- Disk radius as a function of annular radius. -/
def diskSize (r : ℝ) : ℝ := exp (-(100 * log (8*r))) * r

def annSize (r : ℝ) : ℝ := exp (-(100 * log (8*r)) / 99) * r

structure Stage where
  shot : Shot
  δ : ℝ
  ε : ℝ
  b : ℝ
  m : ℝ
  CI : ℝ
  CE : ℝ
  height : ℝ → ℝ
  radius : ℝ → ℝ
  lagI : ℝ → ℝ
  lagE : ℝ → ℝ
  qE : ℝ → ℝ
  RE : ℝ → ℝ
  g : Fabric
  root : V 4 → V 3 → ℝ

namespace Stage

variable (S : Stage)

abbrev c := S.shot.c
abbrev Y := S.shot.Y
abbrev h := S.shot.h
abbrev qI := S.shot.I.q
abbrev RI := S.shot.I.R

def mid : ℝ := (S.c + S.Y) / 2

def coef : ℝ := deriv (deriv S.qE) 0 / 2

def i : Portal := ⟨1,S.height,S.radius,S.lagI⟩

def e : Portal :=
  ⟨-1, fun r => S.Y - S.height r, fun x => S.radius (S.Y - x), S.lagE⟩

def d : Portal :=
  ⟨-1, fun r => S.e.height (annSize r), fun x => diskSize (S.e.radius x), S.lagE⟩

def I : Panel := S.i.panel.post ofI

def E : Panel := S.e.panel.post ofE

/-- Area radius squared in the physical metric of chart I. -/
def aI (t : ℝ × ℝ) : ℝ := (exp (-t.1) / S.RI t.2)^2

/-- Background factor in chart E (not including `frost`). -/
def aE (t : ℝ × ℝ) : ℝ := (exp (-t.1) / S.RE t.2)^2

/-- Factor in the normalized chamber metric. -/
def bI (y : ℝ) : ℝ := (exp (S.lagI y) / S.RI y)^2

def bE (x : ℝ) : ℝ := (exp (S.lagE x) / S.RE x)^2

/-- Chamber i to flat coordinates, used for `height < −6` through center. -/
def mink (u : V 4) : V 4 :=
  exp (-u 0) • tx (-1) ((- S.i.y u - 1)⁻¹ • dir (sp u))

/-- Value of the physical metric near the negative-time axis. -/
def axisI : Mat 4 4 := S.CI^2 • spaceBlock (-1) ((S.Y^2)⁻¹ • 1)

/-- Homogeneous physical brightness root. -/
abbrev B := Render.Gas.promote 1 S.root

def launch (x : V 3) : V 3 → ℝ := S.root (tx 0 x)

/-! ## Geometry and field properties -/

/-- Radial-coordinate properties and filler conditions. -/
structure Dry : Prop where
  double : S.shot.Double S.δ S.ε S.b S.m
  δ_pos : 0 < S.δ
  ε_range : S.ε ∈ Ioc 0 0.000001
  m_bound : |S.m| < 0.000001 * S.b ^ 2
  h_lt : S.h < 0.1 * S.b
  radius_pos : ∀ y, 0 < S.radius y
  height_radius : ∀ y, S.height (S.radius y) = y
  radius_height : ∀ {r}, 0 < r → S.radius (S.height r) = r
  height_mono : StrictMonoOn S.height (Ioi 0)
  height_core : ∀ {r}, r ∈ Ioc 0 0.04 → S.height r = -1 - S.Y / r
  height_mark : ∀ {r}, r ∈ Icc 0.08 0.103 → S.height r = S.c + (r - 0.1)
  height_mid : S.height 0.125 = S.mid
  height_neck : ∀ {r}, r ∈ Icc 0.145 0.211 →
    S.Y - S.height r = -35 * S.b * (r - 0.17)
  height_end : ∀ {r}, 0.22 ≤ r → S.Y - S.height r = -1 - 1 / diskSize r
  lag_match : ∀ {y}, S.c < y → y < S.Y - S.h →
    S.shot.w y + S.lagI y - S.lagE (S.Y - y) = 100 * log (8 * S.radius y)
  CI_pos : 0 < S.CI
  CE_pos : 0 < S.CE
  lagI_core : ∀ {y}, y ≤ -6 → exp (S.lagI y) * (1 + 1/y) = S.CI
  lagE_end : ∀ {x}, x ≤ -6 → exp (S.lagE x) * (1 + 1/x) = S.CE
  lagI_mark : ∀ {y}, -5 ≤ y → S.radius y ≤ 0.141 →
    S.lagI y = S.lagI S.c + 0.01 * (y - S.c)
  lagE_neck : ∀ {x}, -5 ≤ x → 0.111 ≤ S.e.radius x → S.lagE x = 0.01 * x
  lagI_deriv : ∀ {y}, S.radius y ≤ 0.141 →
    0 < deriv S.lagI y ∧ 0 < 1 + S.qI y * deriv S.lagI y
  lagE_deriv : ∀ {x}, 0.111 ≤ S.e.radius x →
    0 < deriv S.lagE x ∧ 0 < 1 + S.qE x * deriv S.lagE x
  qI_mark : ∀ {r}, r ∈ Icc 0.08 0.103 → -1 < S.qI (S.height r)
  RE_pos : ∀ {x}, x < S.Y - S.c → 0 < S.RE x
  RE_eq : ∀ {x}, -1.5*S.b < x → x < S.Y - S.c → S.RE x = S.shot.E.R x
  qE_eq : ∀ {x}, -1.5*S.b < x → x < S.Y - S.c → S.qE x = S.shot.E.q x
  RE_end : ∀ {x}, x ≤ -5 → S.RE x = -x
  qE_end : ∀ {x}, x ≤ -5 → S.qE x = -(x^2 + 2*x)/2
  qE_left : ∀ {x}, x < -3 → S.qE x < 0
  dqE_left : ∀ {x}, x ≤ -3 → 0 < deriv S.qE x
  qE_root : S.qE (-3) = 0
  dqE_root : deriv S.qE (-3) = 0.0001 * S.shot.κ
  qE_shoulder : ∀ {x}, -3 < x → x ≤ -0.1*S.b → 0 < S.qE x
  qE_pos_double : S.m = 0 → ∀ {x}, -3 < x → x < S.Y - S.c → x ≠ 0 → 0 < S.qE x

/-- Metric properties. -/
structure Scene : Prop where
  base : Base S.g
  g_zero : S.g 0 = 0
  css : ∀ {a : ℝ}, 0 < a → ∀ x, S.g (a • x) = S.g x
  spin : ∀ (g : SO) (x : V 4),
    pull (met S.g (SO.spin g *ᵥ x)) (SO.spin g) =
      (frost (SO.spin g *ᵥ x) / frost x) • met S.g x
  witness : ∀ {a : ℝ}, a < 1 → Render.Witness a S.g
  axisI_eq : ∀ {u}, rad (sp u) ≤ 0.04 → met S.g (ofI u) = S.axisI
  axisE_eq : ∀ τ, met S.g (ofD (tx τ 0)) = S.CE^2 • eta 4
  mink_eq : ∀ {u}, rad (sp u) < S.radius (-6) →
    gi S.g u = (S.CI * exp (u 0))^2 • pull (eta 4) (jacmat S.mink u)
  mink_cd : ∀ {u}, rad (sp u) < S.radius (-6) → ContDiffAt ℝ 3 S.mink u
  no_frost : ∀ {u}, rad (sp u) ≤ 0.3 → frost (ofI u) = 1
  viewI : ∀ {t : ℝ × ℝ}, t.2 < S.Y - S.h → ∀ g,
    View (met S.g (S.I.atFrame t g)) (S.I.frame t g) (S.qI t.2) (S.aI t) 1
  viewE : ∀ {t : ℝ × ℝ}, t.2 < S.Y - S.c → ∀ g,
    View (met S.g (S.E.atFrame t g)) (S.E.frame t g) (S.qE t.2)
      (S.aE t * frost (S.E.atFrame t g)) (-1)

/-- Gas and equation properties. -/
structure Music : Prop where
  root_profile : ∀ x, Render.Gas.Profile 1 (S.root x)
  root_nonneg : ∀ x p, 0 ≤ S.root x p
  root_zero : S.root 0 = 0
  root_css : ∀ {a : ℝ}, 0 < a → ∀ x, S.root (a • x) = S.root x
  root_spin : ∀ (g : SO) x p, S.root (SO.spin g *ᵥ x) (g.1 *ᵥ p) = S.root x p
  root_core : ∀ {u}, rad (sp u) ≤ S.radius (-4) → S.root (ofI u) = 0
  arcI : ∀ {t : ℝ × ℝ}, t.2 < S.Y - S.h → ∀ g,
    ArcRoot (S.I.frame t g) (S.qI t.2) 1 (S.B (S.I.atFrame t g))
      (fun z => exp (-t.1) * S.shot.I.f t.2 z)
  arcE : ∀ {t : ℝ × ℝ}, -1.5*S.b < t.2 → t.2 < S.Y - S.c → ∀ g,
    ArcRoot (S.E.frame t g) (S.qE t.2) (-1) (S.B (S.E.atFrame t g))
      (fun z => exp (-t.1) * S.shot.E.f t.2 z)
  transport : ∀ {x}, x ≠ 0 → lat x ≤ cut 0.211 → ∀ {p}, p ≠ 0 →
    Render.Gas.transport (met S.g) (S.root^2) x p = 0
  ricci : ∀ {x}, x ≠ 0 → lat x ≤ cut 0.211 →
    Coord.ricci (met S.g) x = Render.Gas.tensor (met S.g x) ((S.B x)^2)
  einstein : ∀ {x}, x ≠ 0 → lat x ≤ cut 0.211 →
    Coord.einstein (met S.g) x = Render.Gas.tensor (met S.g x) ((S.B x)^2)
  bright : ∀ {u}, rad (sp u) ∈ Icc 0.098 0.211 → Coord.ricci (met S.g) (ofI u) ≠ 0

/-! ## Regularity and full specification -/

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

structure SoftAt (k : ℕ) (F : D → Stage) (a : D) : Prop where
  high : Shot.High k (fun p => (F p).shot) a (-(2*(F a).b))
  b : ContDiffAt ℝ k (fun p => (F p).b) a
  CI : ContDiffAt ℝ k (fun p => (F p).CI) a
  CE : ContDiffAt ℝ k (fun p => (F p).CE) a
  height : ∀ {r}, 0 < r → ContDiffAt ℝ k (fun p => (F p.1).height p.2) (a,r)
  radius : ∀ y, ContDiffAt ℝ k (fun p => (F p.1).radius p.2) (a,y)
  lagI : ∀ {y}, y < (F a).Y - (F a).h →
    ContDiffAt ℝ k (fun p => (F p.1).lagI p.2) (a,y)
  lagE : ∀ {x}, x < (F a).Y - (F a).c →
    ContDiffAt ℝ k (fun p => (F p.1).lagE p.2) (a,x)
  qE : ∀ {x}, x < (F a).Y - (F a).c →
    ContDiffAt ℝ k (fun p => (F p.1).qE p.2) (a,x)
  RE : ∀ {x}, x < (F a).Y - (F a).c →
    ContDiffAt ℝ k (fun p => (F p.1).RE p.2) (a,x)

structure SmoothAt (n : ℕ) (F : D → Stage) (a : D) : Prop extends SoftAt (n+2) F a where
  g : ∀ {x}, x ≠ 0 → ContDiffAt ℝ n (fun p => (F p.1).g p.2) (a,x)
  root : ∀ {x}, x ≠ 0 → ∀ v, ContDiffAt ℝ n (fun p => (F p.1).root p.2.1 p.2.2) (a,x,v)

structure SetUp (n : ℕ) : Prop extends S.Dry where
  order : 3 ≤ n
  soft : SoftAt (n+2) (fun _ : ℝ => S) 0

/-- Stage valid at order `n`. -/
structure Valid (n : ℕ) : Prop extends S.SetUp n, S.Scene, S.Music where
  g_cd : ∀ {x}, x ≠ 0 → ContDiffAt ℝ n S.g x
  root_cd : ∀ {x}, x ≠ 0 → ∀ p, ContDiffAt ℝ n (Function.uncurry S.root) (x,p)

structure Show (δ ε : ℝ) (n : ℕ) where
  stage : ℝ → ℝ → Stage
  radius : ℝ → ℝ
  b : ℝ → ℝ
  radius_pos : ∀ p, 0 < radius p
  smooth_radius : ContDiff ℝ ∞ radius
  smooth_b : ContDiff ℝ ∞ b
  valid : ∀ p m, |m| < radius p → (stage p m).Valid n
  δ_eq : ∀ p m, (stage p m).δ = δ
  ε_eq : ∀ p m, (stage p m).ε = ε
  b_eq : ∀ p m, (stage p m).b = b p
  m_eq : ∀ p m, (stage p m).m = m
  smooth : ∀ p m, |m| < radius p → SmoothAt n (Function.uncurry stage) (p,m)
  sameI : ∀ p m, |m| < radius p → (stage p m).shot.SameI (stage p 0).shot
  access : ∀ p m, |m| < radius p → m < 0 → Shot.Accessible (n+2) (stage p m).shot
  tiny : ∀ a : ℝ, 0 < a → ∃ p ≥ 0, (stage p 0).shot.κ < a

end Stage

class Stages : Prop where
  exists_show : ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioc 0 0.000001, ∀ n : ℕ, 3 ≤ n →
    Nonempty (Stage.Show δ ε n)

namespace Stage

variable {S : Stage} {n : ℕ}

/-! ## Radial zones -/

section

variable (S)
theorem i_height : S.i.height = S.height := rfl
theorem i_radius : S.i.radius = S.radius := rfl
theorem i_lag : S.i.lag = S.lagI := rfl
theorem i_σ : S.i.σ = 1 := rfl
theorem e_height (r) : S.e.height r = S.Y - S.height r := rfl
theorem e_radius (x) : S.e.radius x = S.radius (S.Y - x) := rfl
theorem e_lag : S.e.lag = S.lagE := rfl
theorem e_σ : S.e.σ = -1 := rfl
theorem d_height (r) : S.d.height r = S.e.height (annSize r) := rfl
theorem d_radius (x) : S.d.radius x = diskSize (S.e.radius x) := rfl
theorem d_lag : S.d.lag = S.lagE := rfl
theorem d_σ : S.d.σ = -1 := rfl

end

namespace Dry
open scoped DecArith

variable (H : S.Dry)
include H

theorem b_pos : 0 < S.b := H.double.b_range.1

theorem b_lt : S.b < 1 := H.double.b_range.2

theorem h_nonneg : 0 ≤ S.h := H.double.h_range.1

private theorem ε_inv : 1000000 ≤ S.ε⁻¹ := by
  have he := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 0.000001) H.ε_range.1).mpr H.ε_range.2
  exact le_trans (by norm_num) he

theorem c_large : 1000000 < S.c := H.ε_inv.trans_lt H.double.c_large

theorem length_large : 1000000 < S.Y - S.c :=
  lt_trans (by rarith [H.ε_inv]) H.double.length_large

theorem c_pos : 0 < S.c := by rarith [H.c_large]

theorem Y_pos : 0 < S.Y := by rarith [H.c_large, H.length_large]

theorem mid_lo : S.c < S.mid := by rw [mid]; rarith [H.length_large]

theorem mid_hi : S.mid < S.Y - S.h := by rw [mid]; darith [H.length_large, H.h_lt, H.b_lt]

theorem qI_mid : 0 < S.qI S.mid := H.double.qI_pos _ H.mid_lo H.mid_hi

theorem sound_i : S.i.Sound :=
  ⟨one_mul _, H.radius_pos, H.height_radius, H.radius_height⟩

theorem sound_e : S.e.Sound where
  sign := by rw [e_σ]; norm_num
  pos _ := H.radius_pos _
  height_radius _ := by rw [e_height, e_radius, H.height_radius, sub_sub_cancel]
  radius_height hr := by rw [e_height, e_radius, sub_sub_cancel, H.radius_height hr]

theorem radius_mono : StrictMono S.radius := by
  intro a b hab
  rwa [← H.height_mono.lt_iff_lt (H.radius_pos _) (H.radius_pos _),
    H.height_radius, H.height_radius]

theorem radius_e_anti : StrictAnti S.e.radius :=
  fun _ _ h => H.radius_mono (sub_lt_sub_left h _)

variable {y x r : ℝ}

theorem radius_lt (hr : 0 < r) : S.radius y < r ↔ y < S.height r := by
  rw [← H.height_mono.lt_iff_lt (H.radius_pos _) hr, H.height_radius]

theorem lt_radius (hr : 0 < r) : r < S.radius y ↔ S.height r < y := by
  rw [← H.height_mono.lt_iff_lt hr (H.radius_pos _), H.height_radius]

theorem radius_le (hr : 0 < r) : S.radius y ≤ r ↔ y ≤ S.height r :=
  le_iff_le_iff_lt_iff_lt.mpr (H.lt_radius hr)

theorem le_radius (hr : 0 < r) : r ≤ S.radius y ↔ S.height r ≤ y :=
  le_iff_le_iff_lt_iff_lt.mpr (H.radius_lt hr)

theorem radius_e_lt (hr : 0 < r) : S.e.radius x < r ↔ S.e.height r < x := by
  rw [e_radius, H.radius_lt hr, e_height]
  exact sub_lt_comm

theorem lt_radius_e (hr : 0 < r) : r < S.e.radius x ↔ x < S.e.height r := by
  rw [e_radius, H.lt_radius hr, e_height]
  exact lt_sub_comm

theorem radius_e_le (hr : 0 < r) : S.e.radius x ≤ r ↔ S.e.height r ≤ x :=
  le_iff_le_iff_lt_iff_lt.mpr (H.lt_radius_e hr)

theorem le_radius_e (hr : 0 < r) : r ≤ S.e.radius x ↔ x ≤ S.e.height r :=
  le_iff_le_iff_lt_iff_lt.mpr (H.radius_e_lt hr)

theorem height_c : S.height 0.1 = S.c := by
  rw [H.height_mark (by constructor <;> norm_num), sub_self, add_zero]

theorem radius_c : S.radius S.c = 0.1 := by rw [← H.height_c, H.radius_height (by norm_num)]

theorem radius_mid : S.radius S.mid = 0.125 := by
  rw [← H.height_mid, H.radius_height (by norm_num)]

theorem height_Y : S.height 0.17 = S.Y := by
  have he := H.height_neck (r := 0.17) (by constructor <;> norm_num)
  rw [sub_self, mul_zero, sub_eq_zero] at he
  exact he.symm

theorem radius_Y : S.radius S.Y = 0.17 := by rw [← H.height_Y, H.radius_height (by norm_num)]

theorem height_zero : S.e.height 0.17 = 0 := by rw [e_height, H.height_Y, sub_self]

theorem radius_zero : S.e.radius 0 = 0.17 := by rw [e_radius, sub_zero, H.radius_Y]

theorem i_range (hy : y < S.Y - S.h) : S.radius y < 0.17 := by
  rw [← H.radius_Y, H.radius_mono.lt_iff_lt]
  exact hy.trans_le (sub_le_self _ H.h_nonneg)

theorem i_zone (hr : S.radius y ≤ 0.145) : y < S.Y - S.h := by
  rw [H.radius_le (by norm_num)] at hr
  have h := H.height_neck (r := 0.145) (by constructor <;> norm_num)
  darith [hr, h, H.h_lt, H.b_pos]

theorem e_zone : x < S.Y - S.c ↔ 0.1 < S.e.radius x := by
  rw [H.lt_radius_e (by norm_num), e_height, H.height_c]

theorem true_zone (hr : S.e.radius x ≤ 0.211) : -1.5*S.b < x := by
  rw [H.radius_e_le (by norm_num), e_height, H.height_neck (by constructor <;> norm_num)] at hr
  darith [hr,H.b_pos]

theorem true_range (hx : -1.5*S.b < x) : S.e.radius x < 0.22 := by
  rw [H.radius_e_lt (by norm_num), e_height, H.height_end (le_refl _)]
  -- Need diskSize 0.22 ≤ 0.22.
  have ha : 0 ≤ log (8*0.22) := Real.log_nonneg (by norm_num)
  have hb : diskSize 0.22 ≤ 0.22 := mul_le_of_le_one_left (by norm_num)
    (Real.exp_le_one_iff.mpr (by rarith [ha]))
  have hp : 0 < diskSize 0.22 := mul_pos (Real.exp_pos _) (by norm_num)
  have hl : 1 ≤ 1 / diskSize 0.22 := (le_div_iff₀ hp).mpr (by darith [hb])
  darith [hl, H.b_lt, hx]

theorem RI_pos (hy : y < S.Y - S.h) : 0 < S.RI y :=
  (H.double.frozenI _ hy).R_pos

theorem bI_pos (hy : y < S.Y - S.h) : 0 < S.bI y :=
  pow_pos (div_pos (Real.exp_pos _) (H.RI_pos hy)) _

theorem bE_pos (hx : x < S.Y - S.c) : 0 < S.bE x :=
  pow_pos (div_pos (Real.exp_pos _) (H.RE_pos hx)) _

theorem aI_pos {t : ℝ × ℝ} (hy : t.2 < S.Y - S.h) : 0 < S.aI t :=
  pow_pos (div_pos (Real.exp_pos _) (H.RI_pos hy)) _

theorem aE_pos {t : ℝ × ℝ} (hx : t.2 < S.Y - S.c) : 0 < S.aE t :=
  pow_pos (div_pos (Real.exp_pos _) (H.RE_pos hx)) _

theorem qI_pos (hr : 0.1 < S.radius y) (hy : y < S.Y - S.h) : 0 < S.qI y :=
  H.double.qI_pos _ (by rwa [H.lt_radius (by norm_num), H.height_c] at hr) hy

theorem qE_rear (hr : S.e.radius x ∈ Icc 0.182 0.211) : 0 < S.qE x := by
  have hl := H.true_zone hr.2
  have hu := (H.le_radius_e (by norm_num)).mp hr.1
  rw [e_height, H.height_neck (by constructor <;> norm_num)] at hu
  exact H.qE_shoulder (by darith [hl,H.b_lt]) (by darith [hu,H.b_pos])

theorem qE_near_zero : S.qE =ᶠ[𝓝 0] S.shot.E.q := by
  have hz : (0 : ℝ) ∈ Ioo (-1.5*S.b) (S.Y - S.c) :=
    ⟨by darith [H.b_pos], by rarith [H.length_large]⟩
  exact (eventually_mem_set.mpr <| isOpen_Ioo.mem_nhds hz).mono fun _ h => H.qE_eq h.1 h.2

theorem qE_zero : S.qE 0 = S.m := H.qE_near_zero.eq_of_nhds.trans H.double.value

theorem dqE_zero : deriv S.qE 0 = 0 := by
  have hf := H.double.frozenE 0 (by rarith [H.b_pos]) (by rarith [H.length_large])
  rw [H.qE_near_zero.deriv_eq, hf.dq.deriv, H.double.k_zero, neg_zero]

theorem coef_eq : S.coef = deriv (deriv S.shot.E.q) 0 / 2 := by
  rw [coef, H.qE_near_zero.deriv.deriv_eq]

theorem coef_range : S.coef ∈ Ioo 0.245 0.255 := by
  rw [H.coef_eq]
  have h := H.double.convex 0 (by rw [abs_zero]; rarith [H.b_pos])
  exact ⟨by darith [h.1], by darith [h.2]⟩

section overlap
variable (hl : S.c < y) (hu : y < S.Y - S.h)
include hl hu

theorem qE_match : S.qE (S.Y - y) = S.qI y := by
  rw [H.qE_eq (by darith [hu,H.h_nonneg,H.b_pos]) (by rarith [hl])]
  exact (H.double.matching _ hl hu).q

theorem RE_match : S.RE (S.Y - y) = exp (S.shot.w y) * S.RI y := by
  rw [H.RE_eq (by darith [hu,H.h_nonneg,H.b_pos]) (by rarith [hl])]
  exact (H.double.matching _ hl hu).R

theorem a_match (s : ℝ) : S.aE (s - S.shot.w y, S.Y - y) = S.aI (s,y) := by
  change (exp (-(s - S.shot.w y)) / S.RE (S.Y - y)) ^ 2 = _
  rw [H.RE_match hl hu, neg_sub, sub_eq_add_neg, Real.exp_add,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

end overlap

/-! Derivatives at marks -/

theorem height_near_mark (hr : r ∈ Ioo 0.08 0.103) :
    S.height =ᶠ[𝓝 r] fun r => S.c + (r - 0.1) :=
  (eventually_mem_set.mpr <| isOpen_Ioo.mem_nhds hr).mono fun _ h =>
    H.height_mark (Ioo_subset_Icc_self h)

theorem dheight_mark (hr : r ∈ Ioo 0.08 0.103) : deriv S.height r = 1 :=
  (((hasDerivAt_id' r).sub_const _).const_add _ |>.congr_of_eventuallyEq
    (H.height_near_mark hr)).deriv

theorem height_near_neck (hr : r ∈ Ioo 0.145 0.211) :
    S.e.height =ᶠ[𝓝 r] fun r => -35 * S.b * (r - 0.17) :=
  (eventually_mem_set.mpr <| isOpen_Ioo.mem_nhds hr).mono fun _ h =>
    H.height_neck (Ioo_subset_Icc_self h)

theorem dheight_neck (hr : r ∈ Ioo 0.145 0.211) : deriv S.e.height r = -35 * S.b := by
  exact ((((hasDerivAt_id' r).sub_const _).const_mul _).congr_of_eventuallyEq
    (H.height_near_neck hr)).deriv.trans (mul_one _)

theorem radius_mark (hz : |y| < 0.003) : S.radius (S.c + y) = 0.1 + y := by
  rw [abs_lt] at hz
  have hr : (0.1 + y) ∈ Icc 0.08 0.103 := ⟨by darith [hz],by darith [hz]⟩
  conv_rhs => rw [← H.radius_height (show 0 < 0.1 + y by darith [hr.1])]
  rw [H.height_mark hr, add_sub_cancel_left]

theorem radius_neck (hz : |x| < 0.8*S.b) :
    S.e.radius x = 0.17 - x / (35*S.b) := by
  rw [abs_lt] at hz
  have hp : 0 < 35*S.b := by rarith [H.b_pos]
  have hr : (0.17 - x / (35*S.b)) ∈ Icc 0.145 0.211 := by
    constructor
    · rw [le_sub_comm, div_le_iff₀ hp]
      darith [hz,H.b_pos]
    · rw [sub_le_comm, le_div_iff₀ hp]
      darith [hz,H.b_pos]
  conv_rhs => rw [← H.sound_e.radius_height
    (show 0 < 0.17 - x / (35*S.b) by darith [hr.1])]
  rw [e_height, H.height_neck hr, sub_sub_cancel_left, neg_mul, neg_mul_neg,
    mul_div_cancel₀ _ hp.ne']

theorem lagI_near (hz : |y| < 0.003) : S.lagI (S.c + y) = S.lagI S.c + 0.01*y := by
  have hr : S.radius (S.c + y) ≤ 0.141 := by rw [H.radius_mark hz]; darith [(abs_lt.mp hz).2]
  rw [H.lagI_mark (by darith [H.c_pos, (abs_lt.mp hz).1]) hr, add_sub_cancel_left]

theorem lagE_near (hz : |x| < 0.8*S.b) : S.lagE x = 0.01*x := by
  refine H.lagE_neck (by darith [H.b_lt, (abs_lt.mp hz).1]) ?_
  apply le_trans (by norm_num : (0.111:ℝ) ≤ 0.145)
  rw [H.le_radius_e (by norm_num), e_height, H.height_neck (by constructor <;> norm_num)]
  darith [H.b_pos, (abs_lt.mp hz).2]

theorem radius_near_c : S.radius =ᶠ[𝓝 S.c] fun y => 0.1 + (y - S.c) := by
  filter_upwards [Metric.ball_mem_nhds S.c (by norm_num : (0:ℝ) < 0.003)] with y hy
  rw [Metric.mem_ball,Real.dist_eq] at hy
  rw [← H.radius_mark hy, add_sub_cancel]

theorem lagI_near_c : S.lagI =ᶠ[𝓝 S.c] fun y => S.lagI S.c + 0.01*(y - S.c) := by
  filter_upwards [Metric.ball_mem_nhds S.c (by norm_num : (0:ℝ) < 0.003)] with y hy
  rw [Metric.mem_ball,Real.dist_eq] at hy
  rw [← H.lagI_near hy, add_sub_cancel]

private theorem small_neck : ∀ᶠ x in 𝓝 (0 : ℝ), |x| < 0.8*S.b :=
  continuousAt_id.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 0.8*S.b by
    rw [abs_zero]; darith [H.b_pos]))

theorem radius_near_zero : S.e.radius =ᶠ[𝓝 0] fun x => 0.17 - x / (35*S.b) :=
  H.small_neck.mono fun _ h => H.radius_neck h

theorem lagE_near_zero : S.lagE =ᶠ[𝓝 0] fun x => 0.01*x :=
  H.small_neck.mono fun _ h => H.lagE_near h

theorem dradius_c : deriv S.radius S.c = 1 :=
  ((((hasDerivAt_id' S.c).sub_const _).const_add _).congr_of_eventuallyEq H.radius_near_c).deriv

theorem dlagI_c : deriv S.lagI S.c = 0.01 :=
  (((((hasDerivAt_id' S.c).sub_const _).const_mul _).const_add _).congr_of_eventuallyEq
    H.lagI_near_c).deriv.trans (mul_one _)

theorem dradius_zero : deriv S.e.radius 0 = -(35*S.b)⁻¹ := by
  rw [← one_div]
  exact ((((hasDerivAt_id' (0:ℝ)).div_const _).const_sub _).congr_of_eventuallyEq
    H.radius_near_zero).deriv

theorem dlagE_zero : deriv S.lagE 0 = 0.01 :=
  (((hasDerivAt_id' (0:ℝ)).const_mul _).congr_of_eventuallyEq
    H.lagE_near_zero).deriv.trans (mul_one _)

theorem lagE_zero : S.lagE 0 = 0 := H.lagE_near_zero.eq_of_nhds.trans (mul_zero _)

end Dry

end Stage

/-! ## Family precomposition -/

section

variable {D D' U W : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {p : D' → D} {a : D'} {n : ℕ}

theorem cdFamily {k : ℕ∞ω} {f : D × U → W} {x : U}
    (hp : ContDiffAt ℝ k p a)
    (hf : ContDiffAt ℝ k f (p a,x)) :
    ContDiffAt ℝ k (fun z => f (p z.1, z.2)) (a,x) :=
  hf.comp (f := fun z => (p z.1,z.2)) (a,x)
    ((hp.comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd)

theorem Radial.RegularAt.precomp {F : D → Radial} {y}
    (h : RegularAt n F (p a) y)
    (hp : ContDiffAt ℝ n p a) :
    RegularAt n (F ∘ p) a y := by
  exact ⟨cdFamily hp h.q, cdFamily hp h.k, cdFamily hp h.R, cdFamily hp h.l,
    fun z => cdFamily hp (h.f z), fun i hi u => cdFamily hp (h.rad i hi u)⟩

theorem Shot.Marks.precomp {F : D → Shot}
    (h : Marks n F (p a))
    (hp : ContDiffAt ℝ n p a) :
    Marks n (F ∘ p) a where
  c := h.c.comp a hp
  Y := h.Y.comp a hp
  h := h.h.comp hp.continuousAt
  w y hl hu := cdFamily hp (h.w y hl hu)

theorem Shot.High.precomp {F : D → Shot} {lo}
    (h : High n F (p a) lo)
    (hp : ContDiffAt ℝ n p a) :
    High n (F ∘ p) a lo where
  toMarks := h.toMarks.precomp hp
  I y hy := (h.I y hy).precomp hp
  E x hl hu := (h.E x hl hu).precomp hp
  dlI := h.dlI
  dlE := h.dlE

theorem Stage.SoftAt.comp {F : D → Stage}
    (h : SoftAt n F (p a))
    (hp : ContDiffAt ℝ n p a) :
    SoftAt n (F ∘ p) a where
  high := h.high.precomp hp
  b := h.b.comp a hp
  CI := h.CI.comp a hp
  CE := h.CE.comp a hp
  height hr := cdFamily hp (h.height hr)
  radius y := cdFamily hp (h.radius y)
  lagI hy := cdFamily hp (h.lagI hy)
  lagE hx := cdFamily hp (h.lagE hx)
  qE hx := cdFamily hp (h.qE hx)
  RE hx := cdFamily hp (h.RE hx)

theorem Stage.SmoothAt.comp {F : D → Stage}
    (h : SmoothAt n F (p a))
    (hp : ContDiffAt ℝ (Nat.cast (n+2)) p a) :
    SmoothAt n (F ∘ p) a := by
  have hpn := hp.of_le (Nat.cast_le.mpr (Nat.le_add_right n 2))
  exact ⟨h.toSoftAt.comp hp, fun hx => cdFamily hpn (h.g hx),
    fun hx v => cdFamily hpn (h.root hx v)⟩

end

namespace Stage
variable {S : Stage} {n : ℕ}
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {F : D → Stage} {a : D}

namespace SoftAt

variable (H : SoftAt n F a)
include H

theorem freeze :
    SoftAt n (fun _ : ℝ => F a) 0 := H.comp (p := fun _ => a) contDiffAt_const

theorem c : ContDiffAt ℝ n (fun p => (F p).c) a := H.high.c

theorem Y : ContDiffAt ℝ n (fun p => (F p).Y) a := H.high.Y

theorem h : ContinuousAt (fun p => (F p).h) a := H.high.h

theorem mid : ContDiffAt ℝ n (fun p => (F p).mid) a := (H.c.add H.Y).div_const _

theorem qI {y} (hy : y < (F a).Y - (F a).h) :
    ContDiffAt ℝ n (fun p => (F p.1).qI p.2) (a,y) := (H.high.I y hy).q

theorem RI {y} (hy : y < (F a).Y - (F a).h) :
    ContDiffAt ℝ n (fun p => (F p.1).RI p.2) (a,y) := (H.high.I y hy).R

theorem κ (hd : (F a).Dry) : ContDiffAt ℝ n (fun p => (F p).shot.κ) a :=
  ((H.high.I _ hd.double.c_lt).k.comp a (contDiffAt_id.prodMk H.c)).neg

theorem radius_e (x) : ContDiffAt ℝ n (fun p => (F p.1).e.radius p.2) (a,x) :=
  (H.radius _).comp (a,x) (contDiffAt_fst.prodMk
    ((H.Y.comp (f := Prod.fst) _ contDiffAt_fst).sub contDiffAt_snd))

theorem height_e {r} (hr : 0 < r) :
    ContDiffAt ℝ n (fun p => (F p.1).e.height p.2) (a,r) :=
  (H.Y.comp (f := Prod.fst) (a,r) contDiffAt_fst :).sub (H.height hr)

variable (hd : (F a).Dry)
include hd

theorem aI {t : ℝ × ℝ} (hy : t.2 < (F a).Y - (F a).h) :
    ContDiffAt ℝ n (fun p => (F p.1).aI p.2) (a,t) :=
  (contDiffAt_snd.fst.neg.exp.div
    ((H.RI hy).comp (a,t) (contDiffAt_fst.prodMk contDiffAt_snd.snd) :)
    (hd.RI_pos hy).ne').pow _

theorem aE {t : ℝ × ℝ} (hx : t.2 < (F a).Y - (F a).c) :
    ContDiffAt ℝ n (fun p => (F p.1).aE p.2) (a,t) :=
  (contDiffAt_snd.fst.neg.exp.div
    ((H.RE hx).comp (a,t) (contDiffAt_fst.prodMk contDiffAt_snd.snd) :)
    (hd.RE_pos hx).ne').pow _

theorem bI {y} (hy : y < (F a).Y - (F a).h) :
    ContDiffAt ℝ n (fun p => (F p.1).bI p.2) (a,y) :=
  ((H.lagI hy).exp.div (H.RI hy) (hd.RI_pos hy).ne').pow _

theorem bE {x} (hx : x < (F a).Y - (F a).c) :
    ContDiffAt ℝ n (fun p => (F p.1).bE p.2) (a,x) :=
  ((H.lagE hx).exp.div (H.RE hx) (hd.RE_pos hx).ne').pow _

end SoftAt

theorem SmoothAt.freeze (H : SmoothAt n F a) :
    SmoothAt n (fun _ : ℝ => F a) 0 := H.comp (p := fun _ => a) contDiffAt_const

theorem SoftAt.coef (H : SoftAt (n+2) F a) (hd : (F a).Dry) :
    ContDiffAt ℝ n (fun p => (F p).coef) a := by
  have h₀ := H.qE (show 0 < (F a).Y - (F a).c by rarith [hd.length_large])
  have h₁ : ContDiffAt ℝ (n+1)
      (fun p => deriv (F p.1).qE p.2) (a,0) :=
    (ContDiffAt.fderiv (f := fun p => (F p.1).qE)
      (cdFamily (a := (a,(0:ℝ))) contDiffAt_fst h₀ :) (g := Prod.snd) contDiffAt_snd
      (by push_cast; exact le_rfl)).clm_apply contDiffAt_const
  exact ((ContDiffAt.fderiv (f := fun p => deriv (F p).qE)
    h₁ (g := fun _ => 0) contDiffAt_const le_rfl).clm_apply contDiffAt_const).div_const _

theorem SmoothAt.coef_smooth (H : SmoothAt n F a) (hd : (F a).Dry) :
    ContDiffAt ℝ n (fun p => (F p).coef) a :=
  H.toSoftAt.coef hd

theorem Valid.smooth (H : S.Valid n) : SmoothAt n (fun _ : ℝ => S) 0 where
  toSoftAt := H.soft
  g hx := (H.g_cd hx).comp (f := Prod.snd) _ contDiffAt_snd
  root {x} hx v := ((H.root_cd hx v).comp (f := Prod.snd) ((0:ℝ),x,v) contDiffAt_snd :)

theorem SoftAt.portal_i (H : SoftAt n F a)
    {t : ℝ × ℝ} (hy : t.2 < (F a).Y - (F a).h) (θ : V 3) :
    Panel.SmoothAt n (fun p => (F p).i.panel) a t θ :=
  Portal.smoothAt_panel (P := fun p => (F p).i) contDiffAt_const (H.lagI hy) (H.radius _)

theorem SoftAt.portal_e (H : SoftAt n F a)
    {t : ℝ × ℝ} (hx : t.2 < (F a).Y - (F a).c) (θ : V 3) :
    Panel.SmoothAt n (fun p => (F p).e.panel) a t θ :=
  Portal.smoothAt_panel (P := fun p => (F p).e) contDiffAt_const (H.lagE hx) (H.radius_e _)

theorem nat_le_top (m : ℕ) : (m:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

theorem SoftAt.panelI (H : SoftAt n F a)
    {t : ℝ × ℝ} (hy : t.2 < (F a).Y - (F a).h) (θ : V 3) :
    Panel.SmoothAt n (fun p => (F p).I) a t θ :=
  ((contDiff_ofI.of_le (nat_le_top n)).comp_contDiffAt _ (H.portal_i hy θ) :)

theorem SoftAt.panelE (H : SoftAt n F a)
    {t : ℝ × ℝ} (hx : t.2 < (F a).Y - (F a).c) (θ : V 3) :
    Panel.SmoothAt n (fun p => (F p).E) a t θ :=
  ((contDiff_ofE.of_le (nat_le_top n)).comp_contDiffAt _ (H.portal_e hx θ) :)

private theorem slice {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {x : U} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ k (fun p => f p.2) ((0:ℝ),x)) : ContDiffAt ℝ k f x :=
  hf.comp (f := fun p => (0,p)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem one_le (n : ℕ) : 1 ≤ ((n+2:ℕ):ℕ∞ω) := by exact_mod_cast (show 1 ≤ n+2 by omega)

namespace SetUp

variable (H : S.SetUp n)
include H

theorem high : Shot.High (n+2) (fun _ : ℝ => S.shot) 0 (-(2*S.b)) := H.soft.high

theorem good_i {y} (hy : y < S.Y - S.h) : S.i.GoodAt (n+2 : ℕ) y where
  toSound := H.sound_i
  lag := slice (H.soft.lagI hy)
  radius := slice (H.soft.radius _)
  height := slice (H.soft.height (H.radius_pos _))

theorem good_e {x} (hx : x < S.Y - S.c) : S.e.GoodAt (n+2 : ℕ) x where
  toSound := H.sound_e
  lag := slice (H.soft.lagE hx)
  radius := slice (H.soft.radius_e _)
  height := slice (H.soft.height_e (H.sound_e.pos _))

variable {t : ℝ × ℝ}

theorem regular_i (hy : t.2 < S.Y - S.h) (g : SO) :
    S.i.panel.RegularAt (n+2 : ℕ) t g :=
  (H.good_i hy).regular (one_le n) g

theorem regular_e (hx : t.2 < S.Y - S.c) (g : SO) :
    S.e.panel.RegularAt (n+2 : ℕ) t g :=
  (H.good_e hx).regular (one_le n) g

theorem regularI (hy : t.2 < S.Y - S.h) (g : SO) :
    S.I.RegularAt (n+2 : ℕ) t g :=
  (H.regular_i hy g).post (zero_lt_one.trans_le (one_le n)).ne'
    ((contDiff_ofI.of_le (nat_le_top _)).contDiffAt) (jac_place_det .i _)

theorem regularE (hx : t.2 < S.Y - S.c) (g : SO) :
    S.E.RegularAt (n+2 : ℕ) t g :=
  (H.regular_e hx g).post (zero_lt_one.trans_le (one_le n)).ne'
    ((contDiff_ofE.of_le (nat_le_top _)).contDiffAt) (jac_place_det .e _)

theorem height_cd {r} (hr : 0 < r) : ContDiffAt ℝ (n+2 : ℕ) S.height r :=
  slice (H.soft.height hr)

theorem radius_cd (y) : ContDiffAt ℝ (n+2 : ℕ) S.radius y := slice (H.soft.radius y)

theorem qI_cd {y} (hy : y < S.Y - S.h) : ContDiffAt ℝ (n+2 : ℕ) S.qI y :=
  slice (H.soft.qI hy)

theorem qE_cd {x} (hx : x < S.Y - S.c) : ContDiffAt ℝ (n+2 : ℕ) S.qE x :=
  slice (H.soft.qE hx)

theorem RI_cd {y} (hy : y < S.Y - S.h) : ContDiffAt ℝ (n+2 : ℕ) S.RI y :=
  slice (H.soft.RI hy)

theorem RE_cd {x} (hx : x < S.Y - S.c) : ContDiffAt ℝ (n+2 : ℕ) S.RE x :=
  slice (H.soft.RE hx)

theorem aI_cd (hy : t.2 < S.Y - S.h) : ContDiffAt ℝ (n+2 : ℕ) S.aI t :=
  slice (H.soft.aI H.toDry hy)

theorem aE_cd (hx : t.2 < S.Y - S.c) : ContDiffAt ℝ (n+2 : ℕ) S.aE t :=
  slice (H.soft.aE H.toDry hx)

theorem bI_cd {y} (hy : y < S.Y - S.h) : ContDiffAt ℝ (n+2 : ℕ) S.bI y :=
  slice (H.soft.bI H.toDry hy)

theorem bE_cd {x} (hx : x < S.Y - S.c) : ContDiffAt ℝ (n+2 : ℕ) S.bE x :=
  slice (H.soft.bE H.toDry hx)

end SetUp

namespace Show

variable {δ ε : ℝ} (W : Show δ ε n)

theorem allowed (p : ℝ) : |(0:ℝ)| < W.radius p := by simpa using W.radius_pos p

theorem valid_zero (p : ℝ) : (W.stage p 0).Valid n := W.valid p 0 (W.allowed p)

include W in
theorem order : 3 ≤ n := (W.valid_zero 0).order

theorem eventually_allowed {p m : ℝ} (h : |m| < W.radius p) :
    ∀ᶠ q in 𝓝 (p,m), |q.2| < W.radius q.1 :=
  (isOpen_lt continuous_snd.abs (W.smooth_radius.continuous.comp continuous_fst)).mem_nhds h

theorem smooth_zero (p : ℝ) : SmoothAt n (fun p => W.stage p 0) p :=
  (W.smooth p 0 (W.allowed p)).comp (p := fun p => (p,0)) (contDiffAt_id.prodMk contDiffAt_const)

theorem κ_cd : ContDiff ℝ (n+2 : ℕ) (fun p => (W.stage p 0).shot.κ) :=
  contDiff_iff_contDiffAt.mpr fun p => (W.smooth_zero p).κ (W.valid_zero p).toDry

theorem coef_cd : ContDiff ℝ n (fun p => (W.stage p 0).coef) :=
  contDiff_iff_contDiffAt.mpr fun p => (W.smooth_zero p).coef_smooth (W.valid_zero p).toDry

theorem κ_same {p m} (hm : |m| < W.radius p) :
    (W.stage p m).shot.κ = (W.stage p 0).shot.κ := by
  have hi := W.sameI p m hm
  rw [Shot.κ, hi.c, hi.k _ le_rfl, Shot.κ]

end Show

end Stage

/-! ## Launch labels -/

/-- Transverse energy branch. -/
def zPlus (q e : ℝ) : ℝ := e + √(e^2 + 2*q)

/-- Reduced brightness in panel coordinates, in the stationary case (CSS).
At `s=0`, angular momentum of unit length, angular direction given by frame vector 0. -/
def Panel.reduced (P : Panel) (q : ℝ → ℝ) (σ : ℝ) (U : V 4 → V 3 → ℝ)
    (y : ℝ) (g : SO) (z : ℝ) : ℝ :=
  z^4 * Render.Gas.phys U (P.atFrame (0,y) g)
    (momentum (P.frame (0,y) g) (q y) σ (ax z))

namespace Stage

variable (S : Stage)

abbrev reducedI := S.I.reduced S.qI 1
abbrev reducedE := S.E.reduced S.qE (-1)

def labX (s : ℝ) (g : SO) : V 4 := S.I.atFrame (s,S.mid) g

def labP (s : ℝ) (g : SO) (e : ℝ) : V 3 :=
  momentum (S.I.frame (s,S.mid) g) (S.qI S.mid) 1 (ax (zPlus (S.qI S.mid) e))

/-- Parametrize (spatial position, momentum direction) at launch,
excluding radial rays. Energy parameter is I (signed) energy. -/
def lab (s : ℝ) (g : SO) (e : ℝ) : V 3 × V 3 :=
  (sp (S.labX s g), dir (S.labP s g e))

def OnBand (band : Set ℝ) (x p : V 3) : Prop :=
  ∃ s g e, e ∈ band ∧ S.lab s g e = (x,dir p)

open Classical in
def labelExtend (f : ℝ → SO → ℝ → ℝ) (x p : V 3) : ℝ :=
  if h : ∃ z : ℝ × SO × ℝ, S.lab z.1 z.2.1 z.2.2 = (x,p) then
    f h.choose.1 h.choose.2.1 h.choose.2.2
  else 0

/-- Install a function of launch labels as a signed root on launch data
(extended by zero at radial directions). -/
def roll (f : ℝ → SO → ℝ → ℝ) (x p : V 3) : ℝ :=
  Render.Gas.chi (rad p) * S.labelExtend f x (dir p)

/-- Factor converting unit-momentum data at a label to I reduced brightness. -/
def labFactor (e : ℝ) : ℝ :=
  zPlus (S.qI S.mid) e ^ 4 /
    (rad (S.labX 0 1)^2 * rad (S.labP 0 1 e)^4)

theorem roll_profile (f : ℝ → SO → ℝ → ℝ) (x : V 3) :
    Render.Gas.Profile 1 (S.roll f x) := by
  unfold roll
  simpa only [pow_one] using (Render.Gas.Profile.mk (k := 1) (S.labelExtend f x))

end Stage

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
