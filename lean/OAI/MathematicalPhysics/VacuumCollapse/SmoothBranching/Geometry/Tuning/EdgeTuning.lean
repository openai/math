module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Swim

/-!
# Pin tuning and raw crossing API

E geometric part of Ac and Ae on the sphere construction. The w-direction
(allowing both signs) is used to monotonically detune near tangency through a
family of models on a neck; we build a continuous, precisely centered detuning
as part of a schedule which also handles the access paths from the anchor.
In this API `r` is the path parameter (not radius), `a` is the primary parameter.

Then a vacuum crossing results under weak tracking of slowly varying members
of this schedule: we transfer both the crossing and E geometry along the access path,
including the guide for the creased branch.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning

set_option autoImplicit false

open Set Filter Topology Ultra Bichar World
open scoped Matrix.Norms.Elementwise ContDiff

/-! ## Shared -/

def path : Set ℝ := Icc (-4) 1

/-- Unique stationary upper root at period log 2, strictly hyperbolic. -/
structure Upper (g : Met) (K : Set (V 3)) (e : Phase) : Prop where
  fixed : ∀ t, pRay g 0 e t = e
  up : Pin.Up g (Real.log 2) K e
  enclosed : Pin.Trapped g (interior K) e
  lt : mult g 0 e (Real.log 2) < 1
  side : Pin.HyperSide g (Real.log 2) e
  uniq : ∀ f : Phase, (∀ t, pRay g 0 f t = f) → Pin.Up g (Real.log 2) K f → f = e

/-- Conditions on a single member of a schedule of stationary metrics.
The crossover parameter is zero, starting point -4, guide handover at -3. -/
structure Course (creased : Bool) (J : ℕ) (K locus : Set (V 3)) (x : V 3) (r : ℝ)
    (g : Met) : Prop where
  strict : creased = false → r < 0 → StrictEdge g rim stop J
  vertical : creased = true → r ≤ -3 → Vertical g x
  upper : r ∈ Ico (-3) 0 → ∃ e, Upper g K e
  hand : creased = true → r = -3 → ∀ e, Upper g K e → ∃ P, Hand P g e.1 x
  center : r = 0 →
    EGood g (Real.log 2) rim stop creased J K locus ∧ ∃ e, Pin.Tangency g (Real.log 2) K e
  free : 0 < r → ¬ ∃ e, Pin.Trapped g K e

/-! ## Tuning stationary families -/

def box : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-0.8) 0.8

def zone (creased : Bool) (δ : ℝ) : Set (V 3) :=
  if creased then annulus else Neck.locus δ

structure Family (H δ : ℝ) (creased : Bool) (J : ℕ) (n : ℝ → Neck) : Prop where
  valid (c) : c ∈ Icc 0.2 0.3 → (n c).Tuned H δ creased J
  cd_c (c) : c ∈ Icc 0.2 0.3 → ContDiffAt ℝ ∞ (fun t => (n t).c) c
  cd_k (c θ) : c ∈ Icc 0.2 0.3 → rad θ = 1 →
    ContDiffAt ℝ ∞ (fun t => (n t.1).k t.2) (c, θ)
  cd_F (c θ) : c ∈ Icc 0.2 0.3 → rad θ = 1 →
    ContDiffAt ℝ ∞ (fun t => (n t.1).F t.2) (c, θ)
  cd_B (c θ) : c ∈ Icc 0.2 0.3 → rad θ = 1 →
    ContDiffAt ℝ ∞ (fun t => (n t.1).B t.2) (c, θ)

/-- Comparison in scaled shrinking time (not yet tilted). The metric
representative `h` may have an arbitrary positive conformal factor. -/
structure Compares (ε : ℝ) (J : ℕ) (n : Neck) (C : ℝ) (g h : ℝ × ℝ → Met) : Prop where
  steady (p) : p ∈ box → SteadyMetric (h p)
  clock (p) : p ∈ box → ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ shell 0.159 0.181,
    ∃ a : ℝ, 0 < a ∧ h p z = a • Clock.back (-1 / μ) 0 (g p) z
  cd (p z) : p ∈ box → z ∈ shell 0.159 0.181 →
    ContDiffAt ℝ (J + 5 : ℕ) (fun t => h (p.1, t.1) t.2) (p.2, z)
  error (p z) : p ∈ box → z ∈ shell 0.159 0.181 →
    ∀ i ≤ J + 5, ‖iteratedFDeriv ℝ i
      ((fun t => h (p.1, t.1) t.2) - fun t => n.metric C p.1 t.1 t.2) (p.2, z)‖ ≤ ε

def Fits (ε : ℝ) (J : ℕ) (n : Neck) (C : ℝ) (g : ℝ × ℝ → Met) : Prop :=
  ∃ h, Compares ε J n C g h

lemma Fits.mono {ε ε' : ℝ} {J : ℕ} {n : Neck} {C : ℝ} {g} (h : Fits ε J n C g)
    (le : ε ≤ ε') : Fits ε' J n C g := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, { h with error := fun p z hp hz i hi => (h.error p z hp hz i hi).trans le }⟩

lemma Fits.value {ε : ℝ} {J : ℕ} {n : Neck} {C : ℝ} {g} (h : Fits ε J n C g)
    {p} (hp : p ∈ box) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ shell 0.159 0.181, ∃ a : ℝ, 0 < a ∧
      dist (a • Clock.back (-1 / μ) 0 (g p) z) (n.metric C p.1 p.2 z) ≤ ε := by
  obtain ⟨m, h⟩ := h
  obtain ⟨μ, hμ, hc⟩ := h.clock p hp
  refine ⟨μ, hμ, ?_⟩
  intro z hz
  obtain ⟨a, ha, hm⟩ := hc z hz
  refine ⟨a, ha, ?_⟩
  rw [← hm, dist_eq_norm]
  have h0 := h.error p z hp hz 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h0
  exact h0

/-- Family of stationary metrics (in E chamber coordinates), indexed
by a primary parameter then `(s,w)`. At each primary value, after
scaling, this is modeled to accuracy `ε` on one member of the compact
family `n`. -/
structure Controls (ε : ℝ) (J : ℕ) (n : ℝ → Neck) (C : ℝ)
    (g : ℝ → ℝ × ℝ → Met) (U : Set (V 4)) : Prop where
  fits (a) : ∃ c ∈ Icc 0.2 0.3, Fits ε J (n c) C (g a)
  op : IsOpen U
  sub : shell rim stop ⊆ U
  steady (a p) : p ∈ box → SteadyMetric (g a p)
  setup (a p) : p ∈ box → Setup (g a p) rim stop
  shoulder (a p) : p ∈ box →
    ∀ ρ ∈ Icc rim 0.16 ∪ Icc 0.18 stop, Radial (g a p) ρ
  sliced (a p) : p ∈ box → ∀ z ∈ U, Sliced (g a p z)
  cont (a p) : p ∈ box →
    TendsCOn (J + 5 : ℕ) (𝓝[univ ×ˢ box] (a, p)) (Function.uncurry g) (g a p) U

structure Schedule (W δ : ℝ) (creased : Bool) (J : ℕ) (g : ℝ → ℝ × ℝ → Met)
    (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  cont : Continuous f
  mem (a r) : f (a, r) ∈ box
  small (a r) : |(f (a, r)).2| < W
  anchor (a) : f (a, -4) = (0, 0)
  late (a r) : -2 ≤ r → (f (a, r)).1 = 1
  course (a r) : r ∈ path →
    Course creased J (zone creased δ) (Neck.locus δ) ((0.17 : ℝ) • Neck.north) r (g a (f (a, r)))

class ScheduleAPI : Prop where
  tolerance {H δ C W : ℝ} {creased : Bool} {J : ℕ} {n : ℝ → Neck}
    (h : Family H δ creased J n) (hJ : 24 ≤ J) (hC : 10^4 * H ≤ C) (hW : 0 < W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g U, Controls ε J n C g U → ∃ f, Schedule W δ creased J g f

namespace Family
export ScheduleAPI (tolerance)
end Family

/-! ## Transfer through the scheduled cycle -/

/-- Stationary metrics indexed by path parameter and cycle phase, tracked
(in each window, at near-standard path parameter) in weak geometry.
Here `U` is an open comparison region containing the shell. -/
structure Dive (creased : Bool) (J : ℕ) (K locus : Set (V 3)) (x : V 3)
    (seed : ℝ → ℝ → Met)
    (P : Hy ℝ) (g : Hy (ℝ → Met)) (U : Set (V 4)) : Prop where
  large : 24 ≤ J
  cage : PinZone rim stop K
  sub : shell rim stop ⊆ U
  periodic (r) : r ∈ path → Function.Periodic (seed r) 1
  steady (r u) : r ∈ path → SteadyMetric (seed r u)
  seed_setup (r u) : r ∈ path → Setup (seed r u) rim stop
  seed_cont (r u) : r ∈ path →
    TendsCOn (J + 5 : ℕ) (𝓝[path ×ˢ univ] (r, u)) (Function.uncurry seed) (seed r u) U
  course (r u) : r ∈ path → Course creased J K locus x r (seed r u)
  periods : Ev (∃ n : ℕ, n * Real.log 2 = P)
  setup : Ev (∀ r ∈ path, Setup (g r) rim stop)
  cont : Ev (∀ r ∈ path, TendsCOn 2 (𝓝[path] r) g (g r) U)
  swim (r : Hy ℝ) (r₀ : ℝ) : Ev (r ∈ path) → r₀ ∈ path → Near (𝓝 r₀) r →
    ∃ c : Hy Corr, Sphere.Swim (J + 5) P (g r) c (seed r₀) U

/-- Passage from anchor to split (with access path), followed by
the crossing in the calibration regime. -/
structure Crosses (creased : Bool) (J : ℕ) (K locus : Set (V 3)) (x : V 3)
    (P : ℝ) (g : ℝ → Met) (δ : ℝ) : Prop where
  good (r) : r ∈ Icc (-δ) δ → EGood (g r) P rim stop creased J K locus
  clear : Pin.Clear (g δ) P K
  split : ∃ e, Pin.Split (g (-δ)) P K e
  strict : creased = false → ∀ r ∈ Icc (-4) (-δ), StrictEdge (g r) rim stop J
  pilot : creased = true → ∀ r ∈ Icc (-4) (-3), Pilot P (g r) x
  guide : creased = true → ∀ e, Pin.Split (g (-δ)) P K e →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → V 3,
      y (-δ) = buoy e ε ∧ ContinuousOn y (Icc (-3) (-δ)) ∧
      (∀ r ∈ Icc (-3) (-δ), Pilot P (g r) (y r)) ∧
      Hand P (g (-3)) (y (-3)) x

class DiveAPI : Prop where
  crosses {creased J K locus x seed} {P : Hy ℝ} {g : Hy (ℝ → Met)} {U}
    (h : Dive creased J K locus x seed P g U) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, Ev (Crosses creased J K locus x P g δ)

namespace Dive
export DiveAPI (crosses)
end Dive

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning
