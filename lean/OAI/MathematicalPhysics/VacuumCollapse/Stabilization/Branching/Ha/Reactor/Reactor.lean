module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor

/-!
# Correcting a wave residual

A shared piece of the chamber arguments (Ha4, laser and splice).
Invert the exact change in the reduced residual, on a neighborhood of a
fixed periodic, linearly stable background. Optionally with support property
given by an inner subchamber, itself allowed to vary a little. All estimates
here use absolute NSA, i.e., no long-scale laser uniformity. No vacuum
or even exact solutions required of the background fields.

These are bi-infinite problems; we don't even need periodicity of the
perturbed data. We work on the spatial torus with the `clip` system; it
is up to applications to ensure agreement with actual geometry in
a region and at sensors.

* `Hub`: fixed periodic background and equipment.
* `Working`: hub with high-regularity linear stability, including a
  dynamical condition for high frequencies, in a range of orders.
* `Calm`: high closeness; inner chamber sticks around at period seams.
  Sufficient for upper estimates even if perturbed geometry isn't
  compatible with solving.
* `Lit`: also equipped with correct inner geometry and support.
* Main conclusions: solve, linear inverse, estimates with loss in
  regularity, periodicity, retardation and decay.
* Also a regularity theorem for an already constructed periodic solution
  on which we can verify high-frequency dynamical conditions.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-! ## Background -/

@[ext]
structure Cell where
  shop : Shop
  scene : Scene
  u : U

def machine (γ : ℕ) (x : Cell) := x.scene.realMach γ 0 0 x.u

def optic (γ : ℕ) (u : U) (z : V 4) : Mat 4 4 :=
  (Reduced.psym (clipValue γ (u.uncurry z)))⁻¹

/-- Linear stability condition for homogeneous past solutions. -/
def Stable (γ : ℕ) (x : Cell) (j : ℕ) : Prop :=
  ∀ w, (Wave j (Iic 0)).mem w → w.Class 2 (Iic 0) → x.shop.FitsOn (Iic 0) w →
    (∀ t ≤ 0, ∀ y ∈ x.shop.out, (clip γ).deval x.scene x.u w t y = 0) →
    ∀ t ≤ 0, w t = 0

/-- High-frequency stability condition. -/
def Cold (γ : ℕ) (P : ℝ) (x : Cell) (j : ℕ) : Prop :=
  He.Cold P (machine γ x).w j (He.inflate (closure x.shop.out \ x.shop.inner 0)) 0

/-- Actuators stay out of inner chamber (supports in central cube). -/
def Quiet (c : Shop) (s : Scene) : Prop :=
  ∀ z ∈ s.setup.senders ∪ footprint s.paint.send, sp z ∉ c.inner (z 0)

/-- Robust geometry at the outer boundary. -/
def Robust (γ : ℕ) (c : Shop) (u : U) : Prop :=
  ∃ ε > 0, ∀ v : U, v.Per univ → (∀ t x, ‖v t x - u t x‖ < ε) →
    Shop.Past (optic γ v) univ (fun _ => c.out)

/-- Inner compatibility. -/
structure Equipped (γ : ℕ) (x : Cell) : Prop where
  good : x.shop.Good
  inner : Shop.Past (optic γ x.u) univ x.shop.inner
  quiet : Quiet x.shop x.scene

structure Period (P : ℝ) (x : Cell) : Prop where
  shop : x.shop.Periodic P
  scene : x.scene.Periodic P
  u : Function.Periodic x.u P

structure Hub (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) : Prop where
  one : 1 ≤ P
  period : Period P h
  shape : Shape k h.scene
  iso : (Iso k univ).mem h.u
  per : h.u.Per univ
  equipped : Equipped γ h
  robust : Robust γ h.shop h.u

structure Working (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) : Prop where
  level : 600000 ≤ k
  hub : Hub γ P h k
  cold : ∀ j ∈ Icc (k-100000) k, Cold γ P h j
  stable : Stable γ h (k-100000)

/-! ## Perturbed data -/

structure Bend (P : ℝ) (c : Shop) (c' : Hy Shop) : Prop where
  erase : Ev (c'.erase = c.erase)
  inside : ∀ x ∈ c.inner 0, ∀ y : Hy (V 3), Near (𝓝 x) y →
    ∀ n : Hy ℤ, Ev (y ∈ c'.inner (n * P))

-- Sheet of all profiles: large product.

set_option synthInstance.maxSize 512 in
structure Calm (P : ℝ) (h : Cell) (k : ℕ) (x : Hy Cell) : Prop where
  bend : Bend P h.shop x.shop
  shape : Ev (Shape k x.scene)
  keys : Ev (h.scene.setup.Keys x.scene.setup)
  per : Ev (x.u.Per univ)
  sheet : x.scene.sheet - h.scene.sheet ≺₀g[Score k] 1
  u : x.u - h.u ≺₀g[Iso k univ] 1

structure Lit (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) (x : Hy Cell) : Prop where
  calm : Calm P h k x
  equipped : Ev (Equipped γ x)

/-! ## Problems and solution operators -/

structure Force (x : Cell) (f : U) : Prop where
  per : f.Per univ
  safe : ∀ t, x.shop.Safe t (f t)

structure Corr (γ : ℕ) (x : Cell) (f w : U) : Prop where
  fits : x.shop.FitsOn univ w
  per : w.Per univ
  solves : ∀ t, EqOn
    (((clip γ).eval x.scene (x.u + w) - (clip γ).eval x.scene x.u) t)
    (f t) x.shop.out

structure Lin (γ : ℕ) (x : Cell) (f w : U) : Prop where
  fits : x.shop.FitsOn univ w
  per : w.Per univ
  solves : ∀ t, EqOn ((clip γ).deval x.scene x.u w t) (f t) x.shop.out

/-- Nonlinear solve. Where used there's a locally unique small solution,
so we can even ask for one of minimum norm. -/
def solve (γ k : ℕ) (x : Cell) (f : U) : U :=
  Classical.epsilon fun w => Corr γ x f w ∧
    ∀ w' r, Corr γ x f w' → Iso (k-500) univ w' r → Iso (k-500) univ w r

def inverse (γ k : ℕ) (x : Cell) : U →ₗ[ℝ] U :=
  chooseLin fun f w => Lin γ x f w ∧ (Iso (k-500) univ).mem w

/-! ## Conclusions -/

structure SmallForce (k : ℕ) (x : Hy Cell) (f : Hy U) : Prop where
  force : Ev (Force x f)
  tiny : f ≺₀g[Iso k univ] 1

def Retarded (P : ℝ) (f w : U) :=
  ∀ n : ℤ, (∀ t ≤ n * P, f t = 0) → ∀ t ≤ n * P, w t = 0

structure SolvesWell (γ : ℕ) (P : ℝ) (k : ℕ) (x : Hy Cell) (f w : Hy U) : Prop where
  corr : Ev (Corr γ x f w)
  tiny : w ≺₀g[Iso (k-100) univ] 1
  bound (δ : Hy ℝ) : f ≲g[Iso k univ] δ → w ≲g[Iso (k-100) univ] δ
  period : Ev (Period P x → Function.Periodic f P → Function.Periodic w P)
  unique (v : Hy U) : Ev (Corr γ x f v) →
    v ≺₀g[Iso (k-500) univ] 1 → Ev (w = v)
  retarded : Ev (Retarded P f w)
  decays (δ a b : Hy ℝ) : f ≲g[Iso k univ] δ → Ev (∀ t ≥ a, f t = 0) →
    Near Filter.atTop (b - a) → w ≺₀g[Iso (k-100) (Ici b)] δ
  decay (δ : Hy ℝ) : f ≲g[Iso k univ] δ →
    ∃ c > (0 : ℝ), ∀ a b : Hy ℝ, Ev (∀ t ≥ a, f t = 0) →
      w ≲g[Iso (k-100) (Ici b)] (δ * Real.exp (c * (a-b)))

class API : Prop where
  solves {γ k : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell} {f : Hy U} :
    Working γ P h k → Lit γ P h k x → SmallForce k x f →
    SolvesWell γ P k x f (solve γ k x f)

  inverts {γ k : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell} {f : Hy U} {δ : Hy ℝ} :
    Working γ P h k → Lit γ P h k x →
    Ev (Force x f) → f ≲g[Iso k univ] δ →
    Ev (Lin γ x f (inverse γ k x f)) ∧ inverse γ k x f ≲g[Iso (k-100) univ] δ

  inverse_unique {γ k : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell} {f w : Hy U} :
    Working γ P h k → Lit γ P h k x →
    Ev (Lin γ x f w) → Ev ((Iso (k-500) univ).mem w) →
    Ev (inverse γ k x f = w)

  control {γ k : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell} {f w : Hy U} {δ : Hy ℝ} :
    Working γ P h k → Calm P h k x →
    Ev (Corr γ x f w) → w ≺₀g[Iso k univ] 1 →
    Ev (f.Per univ) → f ≲g[Iso k univ] δ →
    w ≲g[Iso (k-100) univ] δ

  linear {γ k : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell} {f w : Hy U} {δ : Hy ℝ} :
    Working γ P h k → Calm P h k x →
    Ev (Lin γ x f w) → Ev ((Iso k univ).mem w) →
    Ev (f.Per univ) → f ≲g[Iso k univ] δ →
    w ≲g[Iso (k-100) univ] δ

  persist {γ j k : ℕ} {P : ℝ} {x : Cell} {f v : U} :
    600000 ≤ j → j ≤ k →
    Hub γ P x j → Shape k x.scene →
    (∃ st, x.shop.Accepts st) →
    (∀ n ∈ Icc (j-1000) k, Cold γ P x n) →
    (∀ t, x.shop.Canon (x.u t)) →
    x.shop.FitsOn univ (x.u - v) →
    v.Per univ → (Iso k univ).mem v →
    f.Per univ → (Iso k univ).mem f →
    (∀ t, EqOn ((clip γ).eval x.scene x.u t) (f t) x.shop.out) →
    (Iso (k-50) univ).mem x.u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor
