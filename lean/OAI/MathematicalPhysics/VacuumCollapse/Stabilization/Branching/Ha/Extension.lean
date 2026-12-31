module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Canon
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Extension

/-!
# Extension from I to E

Analytic conclusions of the expansion stability mechanism of Ha4.
* Background `Base`: a periodic reference in canonical representation
  (canonical on the expanding side), already coupled. No shrinking-side
  equations required; the coupling can thus be by residual trail.
* `extend` gives the unique nearby extension.
* `tangent` is linear, solves the linearized equations at base, including
  bounded, possibly nonperiodic variations.
* Estimates with derivative loss, using NSA (ordinary absolute constants
  at fixed base); cubes; secant identification; and high-order persistence.
* When the shrinking residual vanishes, the extension is exact, and similarly
  for variations.

See also: `Pairing`, `Transfer`, `Tangent`, `Variation`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "Xi" => Slots ℝ

/-! ## Data -/

def Range (θ : Turf) (k : ℕ) := 1000000 ≤ k ∧ 200 * k ≤ 199 * θ.S

def Canon (r : ℝ) (v : U) := ∀ t, canonE r (v t) = v t

/-- Valid background on just E (representative needn't be canonical). -/
structure Safe (θ : Turf) (r P : ℝ) (k : ℕ) (east : Setup) (ξ : Xi)
    (v : U) : Prop where
  studio : StudioE east ξ r v k P
  guard : Guard θ east ξ r v P
  iso : (Iso k univ).mem v
  per : v.Per univ
  periodic : Function.Periodic v P

@[ext]
structure Input where
  east : Setup
  ξ : Xi
  u : U
deriving Inhabited

@[ext]
structure Pair extends Input where
  v : U
deriving Inhabited

structure Base (θ : Turf) (r P : ℝ) (k : ℕ) (b : Pair) : Prop where
  safe : Safe θ r P k b.east b.ξ b.v
  transfer : Transfer b.east b.ξ r b.u b.v
  canon : Canon r b.v
  iso : (Iso k univ).mem b.u
  periodic : Function.Periodic b.u P

/-- Proximity of input data. -/
structure Close (P : ℝ) (k : ℕ) (a : Input) (z : Hy Input) : Prop where
  keys : Ev (a.east.Keys z.east)
  right : Ev (z.east.RightE k P)
  valid : Ev (z.east.Valid P z.ξ)
  periodic : Ev (Function.Periodic z.u P)
  wires : z.east.wires - a.east.wires ≺₀g[Setup.iso k] 1
  xi : z.ξ - a.ξ ≺₀g[slotsGauge] 1
  u : z.u - a.u ≺₀g[Iso k univ] 1

structure Match (r : ℝ) (b : Pair) : Prop where
  transfer : Transfer b.east b.ξ r b.u b.v
  per : b.v.Per univ
  canon : Canon r b.v

structure ClosePair (r P : ℝ) (k : ℕ) (b : Pair) (z : Hy Pair) : Prop where
  input : Close P k b.toInput z.toInput
  matchEv : Ev (Match r z)
  v : z.v - b.v ≺₀g[Iso k univ] 1

/-- Variation data (`du`, `dξ`). -/
abbrev Dir := U × Xi

def Input.point (a : Input) : Dir := (a.u, a.ξ)

def gauge (k : ℕ) : Gauge Dir := .prod (Iso k univ) slotsGauge

def shift (P : ℝ) (east : Setup) (d : Dir) : Dir :=
  (fun t => d.1 (t + P), fun n => d.2 (n - (east.reps P : ℤ)))

structure Response (r : ℝ) (b : Pair) (d : Dir) (w : U) : Prop where
  solves : Tangent b.east b.ξ r b.u b.v d.1 w d.2
  canon : Canon r w
  per : w.Per univ
  iso : (Iso 100 univ).mem w

def ZeroRim (w : U) := ∀ t x, rad x ∈ Icc 0.123 0.133 → w t x = 0
def ZeroRimE (w : U) := ∀ t x, radF x ∈ Icc 0.123 0.133 → w t x = 0

/-! ## Selectors -/

/-- The extension. Independent of level, period and even background data
other than `v₀`. Chosen as a nearest match at a low level; only used for
nearby data where this exists. -/
def extend (r : ℝ) (v₀ : U) (a : Input) : U :=
  Classical.epsilon fun v =>
    Match r ⟨a, v⟩ ∧ ∀ w c, Match r ⟨a, w⟩ →
      Iso 700000 univ (w - v₀) c →
      Iso 700000 univ (v - v₀) c

/-- Linear solution operator. Arbitrarily extended to all directions. -/
def tangent (r : ℝ) (b : Pair) : Dir →ₗ[ℝ] U :=
  Classical.epsilon fun L : Dir →ₗ[ℝ] U =>
    ∀ d, (gauge 1000000).mem d → Response r b d (L d)

/-! ## Main conclusions -/

class API : Prop where
  /-- Persistence, even with no nearness. -/
  high {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} :
    Range θ k → Base θ r P 1000000 b → b.east.RightE k P →
    (Iso k univ).mem b.u → (Iso (k-100) univ).mem b.v

  extend_eq {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} :
    Range θ k → Base θ r P k b → extend r b.v b.toInput = b.v

  extend_close {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {z : Hy Input} :
    Range θ k → Base θ r P k b → Close P k b.toInput z →
    Ev (Base θ r P (k-1000) ⟨z, extend r b.v z⟩) ∧
    extend r b.v z - b.v ≺₀g[Iso (k-1000) univ] 1

  extend_unique {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {z : Hy Pair} :
    Range θ k → Base θ r P k b → ClosePair r P k b z →
    Ev (extend r b.v z.toInput = z.v)

  extend_box {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair}
      {z : Hy (Cu Input)} {B : Hy Box} :
    Range θ k → Base θ r P k b →
    (∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) → Close P k b.toInput (vertex i z)) →
    Ev (B.dim ≤ 30) →
    z.east.wires ≲g[(Setup.iso k).box B] 1 →
    z.u ≲g[(Iso k univ).box B] 1 →
    z.ξ ≲g[slotsGauge.box B] 1 →
    extend r b.v z ≲g[(Iso (k-100000) univ).box B] 1

  extend_lip {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {x y : Hy Input} {δ : Hy ℝ} :
    Range θ k → Base θ r P k b →
    Close P k b.toInput x → Close P k b.toInput y →
    x.east.wires - y.east.wires ≲g[Setup.iso k] δ →
    x.u - y.u ≲g[Iso k univ] δ →
    x.ξ - y.ξ ≲g[slotsGauge] δ →
    extend r b.v x - extend r b.v y ≲g[Iso (k-10000) univ] δ

  secant {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {x y : Hy Input} {δ : Hy ℝ} {d : Dir} :
    Range θ k → Base θ r P k b →
    Close P k b.toInput x → Close P k b.toInput y → Ev (x.east = y.east) →
    (δ⁻¹ • (x.point - y.point)) ≲g[gauge k] 1 →
    Near (𝓝 d) (δ⁻¹ • (x.point - y.point)) →
    Near (𝓝 (tangent r b d)) (δ⁻¹ • (extend r b.v x - extend r b.v y))

  response {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {d : Dir} :
    Range θ k → Base θ r P k b → (gauge k).mem d →
    Response r b d (tangent r b d) ∧ (Iso (k-1000) univ).mem (tangent r b d)

  tangent_unique {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {d : Dir} {w : U} :
    Range θ k → Base θ r P k b → (gauge k).mem d →
    Response r b d w → tangent r b d = w

  tangent_bound {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {z : Hy Pair} {x : Hy Dir} :
    Range θ k → Base θ r P k b → ClosePair r P k b z →
    x ≲g[gauge k] 1 →
    tangent r z x ≲g[Iso (k-1000) univ] 1

  tangent_near {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {z : Hy Pair} {x : Hy Dir} {d : Dir} :
    Range θ k → Base θ r P k b → ClosePair r P k b z →
    x ≲g[gauge k] 1 → Near (𝓝 d) x → Near (𝓝 (tangent r b d)) (tangent r z x)

  tangent_shift {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {d : Dir} :
    Range θ k → Base θ r P k b → (gauge k).mem d →
    tangent r b (shift P b.east d) = fun t => tangent r b d (t - P)

/-! ## Stability and the linear E problem alone -/

class Stability : Prop where
  near_aux {θ : Turf} {r P : ℝ} {k : ℕ}
      {e : Setup} {ξ : Xi} {v : U} {e' : Hy Setup} {ξ' : Hy Xi} {v' : Hy U} :
    (600000 ≤ k ∧ 200 * k ≤ 199 * θ.S) → Safe θ r P k e ξ v →
    Ev (e.Keys e') → Ev (e'.RightE k P) → Ev (e'.Valid P ξ') →
    Ev (v'.Per univ) → Ev (Function.Periodic v' P) →
    e'.wires - e.wires ≺₀g[Setup.iso k] 1 →
    ξ' - ξ ≺₀g[slotsGauge] 1 →
    v' - v ≺₀g[Iso k univ] 1 →
    Ev (Safe θ r P k e' ξ' v')

  congr {θ : Turf} {r P : ℝ} {k : ℕ} {e : Setup} {ξ : Xi} {v v' : U} :
    100 ≤ k → Safe θ r P k e ξ v →
    (Iso k univ).mem v' → v'.Per univ → Function.Periodic v' P →
    (∀ t, EqOn (v t) (v' t) (ke r)) →
    Safe θ r P k e ξ v'

  guard_multiple {θ : Turf} {r P : ℝ} {e : Setup} {ξ : Xi} {v : U} {n : ℕ} :
    Guard θ e ξ r v P → 0 < n → Guard θ e ξ r v (n * P)

  force {θ : Turf} {r P : ℝ} {k : ℕ} {e : Setup} {ξ : Xi} {v f : U} :
    Range θ k → Safe θ r P k e ξ v →
    (Iso k univ).mem f → ZeroRimE f →
    ∃ w : U, Canon r w ∧ w.Per univ ∧ (Iso (k-1000) univ).mem w ∧ ZeroRimE w ∧
      ∀ t, EqOn ((e.expand ξ).dF v w t) (f t) (ke r)

  zero {θ : Turf} {r P : ℝ} {k : ℕ} {e : Setup} {ξ : Xi} {v w : U} :
    Range θ k → Safe θ r P k e ξ v →
    Canon r w → w.Per univ → (Iso 100 univ).mem w →
    (∀ t x, radF x ∈ Icc 0.123 0.130 → w t x = 0) →
    (∀ t x, x ∈ ke r → (e.expand ξ).dF v w t x = 0) → w = 0

  zeroOn {θ : Turf} {r P : ℝ} {k : ℕ} {e : Setup} {ξ : Xi} {v w : U} :
    Range θ k → Safe θ r P k e ξ v →
    w.Per univ → (Iso 100 univ).mem w →
    (∀ t x, radF x ∈ Icc 0.123 0.130 → w t x = 0) →
    (∀ t x, x ∈ ke r → (e.expand ξ).dF v w t x = 0) →
    ∀ t x, x ∈ ke r → w t x = 0

theorem Stability.near [Stability] {θ : Turf} {r P : ℝ} {k : ℕ}
      {e : Setup} {ξ : Xi} {v : U} {e' : Hy Setup} {ξ' : Hy Xi} {v' : Hy U} :
    Range θ k → Safe θ r P k e ξ v →
    Ev (e.Keys e') → Ev (e'.RightE k P) → Ev (e'.Valid P ξ') →
    Ev (v'.Per univ) → Ev (Function.Periodic v' P) →
    e'.wires - e.wires ≺₀g[Setup.iso k] 1 →
    ξ' - ξ ≺₀g[slotsGauge] 1 →
    v' - v ≺₀g[Iso k univ] 1 →
    Ev (Safe θ r P k e' ξ' v') := fun h =>
  Stability.near_aux ⟨le_trans (by decide) h.1,h.2⟩

/-! ## Application to coupled equations -/

class Coupling : Prop where
  transfer {r P : ℝ} {e : Setup} {ξ : Xi} {u v : U} :
    StudioE e ξ r v 100 P →
    (Iso 100 univ).mem u → (Iso 100 univ).mem v →
    Pairing e ξ r u v → Transfer e ξ r u v

  tangent {r P : ℝ} {e : Setup} {ξ : Xi} {u v du dv : U} {dξ : Xi} :
    StudioE e ξ r v 100 P →
    (Iso 100 univ).mem u → (Iso 100 univ).mem v →
    (Iso 100 univ).mem du → (Iso 100 univ).mem dv →
    Pairing e ξ r u v →
    Variation e ξ r u v du dv dξ → Tangent e ξ r u v du dv dξ

  pairing {r P : ℝ} {i e : Setup} {ξ : Xi} {u v : U} :
    Cipher i e 100 P → StudioE e ξ r v 100 P →
    (Iso 100 univ).mem u → (Iso 100 univ).mem v →
    Function.Periodic u P → Function.Periodic v P →
    (∀ t x, x ∈ ki → Reduced.Good (u t x)) →
    Transfer e ξ r u v → ZeroRim (i.shrink.F u) →
    Pairing e ξ r u v

  variation {r P : ℝ} {i e : Setup} {ξ : Xi} {u v du dv : U} {dξ : Xi} :
    Cipher i e 100 P → StudioE e ξ r v 100 P →
    (Iso 100 univ).mem u → (Iso 100 univ).mem v →
    Function.Periodic u P → Function.Periodic v P →
    (∀ t x, x ∈ ki → Reduced.Good (u t x)) →
    (Iso 100 univ).mem du → (Iso 100 univ).mem dv →
    Pairing e ξ r u v → ZeroRim (i.shrink.F u) →
    Tangent e ξ r u v du dv dξ → ZeroRim (i.shrink.dF u du) →
    Variation e ξ r u v du dv dξ

/-! ## Accuracy from residual tests -/

structure Errors (r : ℝ) (x : Pair) (ε : ℝ) : Prop where
  rim : ∀ t y, radF y ∈ Icc 0.123 0.133 → ‖x.v t y - across x.u t y‖ ≤ ε
  equation : ∀ t y, y ∈ ke r → ‖(x.east.expand x.ξ).F x.v t y‖ ≤ ε

structure Test (r P : ℝ) (k : ℕ) (b : Pair) (x : Hy Pair) (ε : Hy ℝ) : Prop where
  input : Close P k b.toInput x.toInput
  per : Ev (x.v.Per univ)
  canon : Ev (Canon r x.v)
  v : x.v - b.v ≺₀g[Iso k univ] 1
  errors : Ev (Errors r x ε)

class Accuracy : Prop where
  approx {θ : Turf} {r P : ℝ} {k : ℕ} {b : Pair} {x y : Hy Pair} {δ : Hy ℝ} :
    10000000 ≤ k → Range θ k → Base θ r P k b → δ ≺₀ 1 →
    Test r P k b x (δ^200) → Test r P k b y (δ^200) →
    x.east.wires - y.east.wires ≲g[Setup.iso k] δ →
    x.u - y.u ≲g[Iso k univ] δ →
    x.ξ - y.ξ ≲g[slotsGauge] δ →
    x.v - y.v ≲g[Iso (k/4) univ] δ

  across_lip {P : ℝ} {u : U} :
    0 < P → Tunnel u → Continuous u.uncurry → Function.Periodic u P →
    ∃ C ε : ℝ, 0 < ε ∧ ∀ z : V 4, radF (sp z) ∈ Icc 0.123 0.133 →
      ∀ q q' : G, ‖q - u.uncurry (World.switchF z)‖ < ε →
        ‖q' - u.uncurry (World.switchF z)‖ < ε →
        ‖pass z q - pass z q'‖ ≤ C * ‖q - q'‖

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Extension
