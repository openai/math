module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# Transport engines for the adiabatic construction

Contracts separating the radial fixed point argument from the transport analysis.
See CLK S4–7.

* `FiniteAPI`: finite flights, in the first and third patches.
* `StripAPI`: potentially infinite flights, in each horizon strip.

Each engine is called with a **standard** width and an **infinitely slow**
parameter path. It gives a gas as a function of trial geometry. We use:

* exact properties: regularity, transport, anchor values, exactness on
  a wedge, early vacuum regions;
* limiting properties: support localization, convergence of moments;
* a quantitative **paired** estimate for contraction. The comparison is
  for radial primitives. This matters especially in the horizon strip,
  where one moment can be particularly large and sensitive to changes in
  the trial geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

open Ultra

/-! ## Patches -/

structure Box where
  left : ℝ → ℝ
  right : ℝ → ℝ
  a : ℝ → ℝ

namespace Box

variable (D : Box)

def seg (s : ℝ) : Set ℝ := Icc (D.left s) (D.right s)

def inside (s : ℝ) : Set ℝ := Ioo (D.left s) (D.right s)

def width (s : ℝ) : ℝ := D.right s - D.left s

def along (p : ℝ → ℝ) : Box where
  left s := D.left (p s)
  right s := D.right (p s)
  a s := D.a (p s)

def weight (L s y : ℝ) : ℝ := Real.exp (L * |y - D.a s|)

end Box

inductive Side where
| I
| E
deriving DecidableEq

inductive Region where
| core
| third
| strip (side : Side)
deriving DecidableEq

def Region.side : Region → Side
  | .core => .I
  | .third => .I
  | .strip c => c

def Region.IsStrip (r : Region) : Prop := ∃ c, r = .strip c

/-- Regions whose transmitted edge data will need a limited derivative. -/
def Region.Feeds (r : Region) : Prop := r = .core ∨ r = .strip .I

structure Route where
  n : ℕ
  m : ℕ
  final : Shot
  path : ℝ → Shot
  lo : ℝ
  two_le : 2 ≤ m
  order : m + 2 ≤ n
  roll : Shot.Rolling n final path lo

namespace Route

variable (R : Route)

def profile : Side → ℝ → Radial
  | .I, x => (R.path x).I
  | .E, x => (R.path x).E

def root : Side → ℝ → ℝ
  | .I, x => (R.path x).c
  | .E, _ => R.final.h

def top (x : ℝ) : ℝ := (R.path x).Y - R.final.h

end Route

structure Patch where
  route : Route
  region : Region
  ε : ℝ

namespace Patch

variable (P : Patch)

def model : ℝ → Radial := P.route.profile P.region.side

def center : ℝ → ℝ := P.route.root P.region.side

/-- Patch domains are closed; we solve with collars, but need the full
regularity only throughout the interior. The anchor `a` lies strictly inside. -/
def box : Box where
  left x := match P.region with
    | .core => -5
    | .third => P.center x + P.ε/2
    | .strip _ => P.center x - 2*P.ε
  right x := match P.region with
    | .core => P.center x - P.ε/2
    | .third => P.route.top x - P.ε/2
    | .strip _ => P.center x + 2*P.ε
  a x := match P.region with
    | .core => -4
    | .third => P.center x + P.ε
    | .strip .I => P.center x - P.ε
    | .strip .E => P.center x + P.ε

/-- Other edge, also interior. -/
def edge (x : ℝ) : ℝ :=
  match P.region with
  | .core => P.center x - P.ε
  | .third => P.route.top x - P.ε
  | .strip .I => P.center x + P.ε
  | .strip .E => P.center x - P.ε

end Patch

/-! ## Potential trials and gas -/

abbrev Gas := ((ℝ × ℝ) × ℝ) → ℝ

abbrev Data := ℝ × ℝ → ℝ

def traceGas (g : Gas) (b : ℝ → ℝ) : Data :=
  fun x => g ((x.1,b x.1),x.2)

def μ (g : Gas) (n : ℕ) (s y : ℝ) : ℝ :=
  Pulse.moment n (fun u => g ((s,y),u))

def LimitedDiff (d : Hy Data) : Prop :=
  ∀ s u : Hy ℝ, ‖fderiv ℝ d (s,u)‖ ≲ 1

/-- Trial potential. `ky` is the radial derivative of k. We use global trials,
to allow continuation past strip boundaries. -/
structure Pot where
  q : ℝ × ℝ → ℝ
  k : ℝ × ℝ → ℝ
  ky : ℝ × ℝ → ℝ

namespace Pot

variable (v : Pot)

structure Good (B : ℝ) : Prop where
  cont_q : Continuous v.q
  cont_k : Continuous v.k
  cont_ky : Continuous v.ky
  dq : ∀ s y, HasDerivAt (fun r => v.q (s,r)) (-v.k (s,y)) y
  dk : ∀ s y, HasDerivAt (fun r => v.k (s,r)) (v.ky (s,y)) y
  bound_k : ∀ t, |v.k t| ≤ B
  bound_ky : ∀ t, |v.ky t| ≤ B

structure Smooth (j : ℕ) (t : ℝ × ℝ) : Prop where
  cd_q : ContDiffAt ℝ j v.q t
  cd_k : ContDiffAt ℝ j v.k t
  cd_ky : ContDiffAt ℝ j v.ky t

def Transport (g : Gas) (t : ℝ × ℝ) : Prop :=
  ∀ u, fderiv ℝ g (t,u) ((1, v.q t + u/2), -2 * v.k t * u) =
    (1 + 2 * v.k t) * g (t,u)

end Pot

structure Slow (m : ℕ) (p : Hy (ℝ → ℝ)) : Prop where
  cd : Ev (ContDiff ℝ m p)
  range : Ev (∀ s, p s ∈ Icc 0 1)
  start : Ev (∀ᶠ s in atBot, p s = 0)
  stop : Ev (∀ᶠ s in atTop, p s = 1)
  deriv_near : ∀ s : Hy ℝ, Near (𝓝 0) (deriv p s)

/-- Broad energy window, expressed through z=0; in particular there
is no z=0 point off the horizon. -/
def Band (q z : ℝ) : Prop :=
  |z^2 / 2 - q| ∈ Icc z (3000*z)

/-- Gas behavior on a fiber in the frozen limit. The population condition
includes a limitedness assertion for populated z. -/
structure Tracks (r : Radial) (y : ℝ) (g : Hy (ℝ → ℝ)) : Prop where
  nonneg : Ev (∀ u, 0 ≤ g u)
  vacuum : Ev (∀ u, u ≤ 0 → g u = 0)
  band : ∀ z : Hy ℝ, Ev (0 < z) → Ev (g (z^2) ≠ 0) →
    ∃ z₀, Near (𝓝 z₀) z ∧ Band (r.q y) z₀
  amplitude : ∀ {z₀ : ℝ}, 0 < z₀ → ∀ {z : Hy ℝ}, Near (𝓝 z₀) z →
    Near (𝓝 (r.f y z₀)) (z^2 * g (z^2))
  decay : ∀ {z : Hy ℝ}, Ev (0 < z) → Near (𝓝 0) z →
    Near (𝓝 0) ((z^2 * g (z^2))^2 / z)

/-! ## Pair test -/

structure Test (f : ℝ → ℝ) : Prop where
  small : ∀ x, |f x| ≤ 1
  lip : ∀ x y, |f x - f y| ≤ |x - y|

/-- If the trial k difference has weighted sup norm at most δ,
and q at the anchor is fixed. Global bound accommodates the cost
of extension. -/
structure Paired (D : Box) (L δ : ℝ) (v w : Pot) : Prop where
  nonneg : 0 ≤ δ
  anchor : ∀ s, v.q (s,D.a s) = w.q (s,D.a s)
  weighted : ∀ s, ∀ y ∈ D.seg s, |v.k (s,y) - w.k (s,y)| ≤ δ * D.weight L s y
  outside : ∀ s y, |v.k (s,y) - w.k (s,y)| ≤ 3 * δ * Real.exp (L * D.width s)

/-- Weak comparison at the level of the radial integrals.
The y−r factor is important at n=0. -/
def Comparison (D : Box) (L η δ : ℝ) (g h : Gas) : Prop :=
  ∀ s, ∀ y ∈ D.seg s, ∀ f, Test f → ∀ n : ℕ, n ≤ 1 →
    |∫ r in D.a s..y, f r * (y-r) ^ (1-n) * (μ g n s r - μ h n s r)| ≤
      η * δ * D.weight L s y

/-! ## Transport engine specification -/

/-- Wedge for exact late agreement. -/
structure IsWedge (D : Box) (H : ℝ) (W : Set (ℝ × ℝ)) : Prop where
  subset : ∀ s y, (s,y) ∈ W → H ≤ s ∧ y ∈ D.seg s
  radial : ∀ s y, (s,y) ∈ W → ∀ r ∈ uIcc (D.a s) y, (s,r) ∈ W
  late : ∀ᶠ s in atTop, ∀ y ∈ D.seg s, (s,y) ∈ W

namespace Patch

variable (P : Patch)

/-- Admissible input: parameter, gas data on anchor, threshold time. -/
structure Input (p : Hy (ℝ → ℝ)) (d : Hy Data) (H : Hy ℝ) : Prop where
  slow : Slow P.route.m p
  cd : Ev (ContDiff ℝ P.route.m d)
  tracks : ∀ {s : Hy ℝ} {x}, Near (𝓝 x) (p s) →
    Tracks (P.model x) (P.box.a x) (fun u => d (s,u))
  core : P.region = .core → Ev (∀ t, d t = 0)
  start : Ev (∀ᶠ s in atBot, ∀ u, d (s,u) = 0)
  late : Ev (∀ s, H ≤ s → p s = 1 ∧ ∀ u,
    d (s,u) = (P.model 1).pulse.gas ((s,P.box.a 1),u))
  limited : P.region.side = .I → LimitedDiff d

/-- Frozen point tested at a section. -/
structure Frame (p : Hy (ℝ → ℝ)) (s y : Hy ℝ) (x y₀ : ℝ) : Prop where
  mem : Ev (y ∈ P.box.seg (p s))
  near_p : Near (𝓝 x) (p s)
  near_y : Near (𝓝 y₀) y

/-- Trials close to frozen, exact on the wedge. -/
structure Trial (p : Hy (ℝ → ℝ)) (W : Hy (Set (ℝ × ℝ))) (B : ℝ)
    (v : Hy Pot) : Prop where
  good : Ev (v.Good B)
  exact_wedge : Ev (∀ s y, (s,y) ∈ W →
    v.q (s,y) = (P.model 1).q y ∧ v.k (s,y) = (P.model 1).k y)
  near_q : ∀ {s y : Hy ℝ} {x y₀}, P.Frame p s y x y₀ →
    Near (𝓝 ((P.model x).q y₀)) (v.q (s,y))
  near_k : ∀ {s y : Hy ℝ} {x y₀}, P.Frame p s y x y₀ →
    Near (𝓝 ((P.model x).k y₀)) (v.k (s,y))

/-- Single-run conclusions. -/
structure Emission (p : Hy (ℝ → ℝ)) (W : Hy (Set (ℝ × ℝ))) (d : Hy Data)
    (v : Hy Pot) (g : Hy Gas) : Prop where
  cd : Ev (∀ s, ∀ y ∈ P.box.seg (p s), ∀ u, ContDiffAt ℝ 1 g ((s,y),u))
  gain : Ev (∀ j : ℕ, j < P.route.m →
    (∀ s, ∀ y ∈ P.box.inside (p s), v.Smooth j (s,y)) →
    ∀ s, ∀ y ∈ P.box.inside (p s), ∀ u, ContDiffAt ℝ (j+1 : ℕ) g ((s,y),u))
  transport : Ev (∀ s, ∀ y ∈ P.box.inside (p s), v.Transport g (s,y))
  anchor : Ev (∀ s u, g ((s,P.box.a (p s)),u) = d (s,u))
  exact_wedge : Ev (∀ s y, (s,y) ∈ W → ∀ u,
    g ((s,y),u) = (P.model 1).pulse.gas ((s,y),u))
  core : P.region = .core →
    Ev (∀ s, ∀ᶠ t in 𝓝 (s,-4), ∀ u, g (t,u) = 0)
  early : Ev (∀ᶠ s in atBot, ∀ y ∈ P.box.seg (p s), ∀ u, g ((s,y),u) ≠ 0 →
    P.region.IsStrip ∧ |y - P.center (p s)| < P.ε/2)
  tracks : ∀ {s y : Hy ℝ} {x y₀}, P.Frame p s y x y₀ →
    Tracks (P.model x) y₀ (fun u => g ((s,y),u))
  -- No concentration of even the lowest moment in the radial integral
  thin : P.region.IsStrip → ∀ s a b : Hy ℝ,
    Ev (a ∈ P.box.seg (p s)) → Ev (b ∈ P.box.seg (p s)) →
    Near (𝓝 0) (a - b) → Near (𝓝 0) (∫ y in a..b, μ g 0 s y)
  limited : P.region.Feeds → LimitedDiff (traceGas g (fun s => P.edge (p s)))

/-- Wedge and transport engine. The local bound (not necessarily standard)
is uniform across trials on compact time intervals; we use it for closure
in a contraction argument with trials in a once-differentiable class. -/
structure Engine (p : Hy (ℝ → ℝ)) (d : Hy Data) (H : Hy ℝ) (B L η : ℝ)
    (W : Hy (Set (ℝ × ℝ))) (run : Hy (Pot → Gas)) : Prop where
  wedge : Ev (IsWedge (P.box.along p) H W)
  emission : ∀ {v : Hy Pot}, P.Trial p W B v → P.Emission p W d v (run v)
  bound : ∀ S : Hy ℝ, ∃ M : Hy ℝ, ∀ v : Hy Pot, P.Trial p W B v →
    Ev (∀ s, |s| ≤ S → ∀ y ∈ P.box.seg (p s), ∀ u,
      |run v ((s,y),u)| ≤ M ∧ ‖fderiv ℝ (run v) ((s,y),u)‖ ≤ M)
  compare : ∀ {v w : Hy Pot}, P.Trial p W B v → P.Trial p W B w →
    ∀ δ : Hy ℝ, Ev (Paired (P.box.along p) L δ v w) →
    Ev (Comparison (P.box.along p) L η δ (run v) (run w))

end Patch

/-! ## Contracts

We prescribe a bound B on k and its radial derivative, a small comparison
tolerance η, and an exponential weight rate L or a lower bound on L.
On the strip we use uniform geometry and can fix B, η, L independently
of width. For the finite-flight engine we need the contract only at a
fixed width, but it must work there even for very large B or very small η;
the choice of L in this case is allowed to depend on the anchor data. -/

class StripAPI : Prop where
  strip (R : Route) (c : Side) (B η L : ℝ) : 0 < B → 0 < η → 0 < L →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let P : Patch := ⟨R, .strip c, ε⟩
      ∀ (p : Hy (ℝ → ℝ)) (d : Hy Data) (H : Hy ℝ), P.Input p d H →
        ∃ (W : Hy (Set (ℝ × ℝ))) (run : Hy (Pot → Gas)),
          P.Engine p d H B L η W run

class FiniteAPI : Prop where
  shortFlight (R : Route) (r : Region) : (r = .core ∨ r = .third) →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let P : Patch := ⟨R, r, ε⟩
      ∀ (p : Hy (ℝ → ℝ)) (d : Hy Data) (H : Hy ℝ), P.Input p d H →
        ∀ B η L₀ : ℝ, 0 < B → 0 < η → 0 < L₀ →
          ∃ L ≥ L₀, ∃ (W : Hy (Set (ℝ × ℝ))) (run : Hy (Pot → Gas)),
            P.Engine p d H B L η W run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia
