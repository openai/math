module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.NewsGYMDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Radiation data and constraints in the Cartan system

Local formulas for the incoming realization of §“Cauchy data and incoming radiation”
and CLK §N. This file states the interface.

As in CLK §NP, radiation data fix and can be used to assign the full boundary curvature,
satisfying the tangential constraints. We do this directly with the Cartan connection
in an intrinsic round frame, seeking neither a special coordinate extension of
the shear nor an all-orders formal metric solution. (The wave jets for the reduced
system will be treated separately.)

See `RowsAt` for the connection table and `goalLV`, `goalVA` for the
transverse curvature assignment. They give a wholly intrinsic, explicit prescription
involving only transports and angular differentiation.

All local results use smooth functions defined through the point in question.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter News Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Sphere coefficients -/

/-- Angular divergence of TF tensor. The raw ambient formula suffices precisely
because there is no trace part. Also used for a skew tensor. -/
def divT (σ : News) (p : V 4) : V 3 :=
  fun i => ∑ j, da j σ p j i

def screenP (σ : News) (p : V 4) : Mat 3 3 :=
  Matrix.of fun i j => q p i j / 2 - pd 0 σ p i j

def radA (σ : News) : News := pd 0 (pd 0 σ)

def radB (σ : News) (p : V 4) : V 3 := -divT (pd 0 σ) p

/-- Magnetic scalar aspect, without choosing orientation. -/
def mag (σ : News) (p : V 4) : Mat 3 3 :=
  let f (i j : Fin 3) :=
    -(da i (divT σ) p j + sp p j * divT σ p i) +
      ∑ k, σ p j k * pd 0 σ p i k
  Matrix.of fun i j => f i j - f j i

def cDot (σ : News) (p : V 4) : ℝ :=
  -(∑ i, da i (radB σ) p i) + ∑ i, ∑ j, radA σ p i j * σ p i j

def bDot (σ : News) (c : V 4 → ℝ) (p : V 4) : V 3 :=
  fun i => (-da i c p - divT (mag σ) p i + 4 * ∑ j, σ p i j * radB σ p j) / 2

/-- Transported scalar and vector aspects. The pure radiation coefficients
and magnetic aspect do not need any integration. -/
structure AspectsAt (σ : News) (c : V 4 → ℝ) (b : V 4 → V 3) (p : V 4) : Prop where
  cdC : ContDiffAt ℝ ∞ c p
  cdB : ContDiffAt ℝ ∞ b p
  tangent : sp p ⬝ᵥ b p = 0
  c_eq : pd 0 c p = cDot σ p
  b_eq : pd 0 b p = bDot σ c p

/-! ## Round frames -/

structure SkyFrame where
  ξ : V 4 → V 6
  L : V 4 → V 6
  E : Fin 3 → V 4 → V 6
  Y : V 4 → V 6
  N : V 4 → V 6

/-- A normalized (possibly overcomplete) frame of tractors.
`ξ` is round position, `L` generator (scale tractor),
`N` transverse, `E` angular, `Y` null dual to round position. -/
structure BasisAt (T : SkyFrame) (p : V 4) : Prop where
  mem : p ∈ cyl
  ξξ : pair (T.ξ p) (T.ξ p) = 0
  ξY : pair (T.ξ p) (T.Y p) = 1
  ξL : pair (T.ξ p) (T.L p) = 0
  ξN : pair (T.ξ p) (T.N p) = 0
  ξE : ∀ j, pair (T.ξ p) (T.E j p) = 0
  YY : pair (T.Y p) (T.Y p) = 0
  YL : pair (T.Y p) (T.L p) = 0
  YN : pair (T.Y p) (T.N p) = 0
  YE : ∀ j, pair (T.Y p) (T.E j p) = 0
  LL : pair (T.L p) (T.L p) = 0
  LN : pair (T.L p) (T.N p) = 1
  LE : ∀ j, pair (T.L p) (T.E j p) = 0
  NN : pair (T.N p) (T.N p) = 0
  NE : ∀ j, pair (T.N p) (T.E j p) = 0
  EE : ∀ i j, pair (T.E i p) (T.E j p) = q p i j
  tangent : ∑ i, sp p i • T.E i p = 0

structure SmoothAt (T : SkyFrame) (p : V 4) : Prop where
  cdξ : ContDiffAt ℝ ∞ T.ξ p
  cdL : ContDiffAt ℝ ∞ T.L p
  cdE : ∀ i, ContDiffAt ℝ ∞ (T.E i) p
  cdY : ContDiffAt ℝ ∞ T.Y p
  cdN : ContDiffAt ℝ ∞ T.N p

def SkyFrame.map (T U : SkyFrame) (p : V 4) : Mat 6 6 :=
  dyad (U.ξ p) (T.Y p) + dyad (U.Y p) (T.ξ p) +
  dyad (U.L p) (T.N p) + dyad (U.N p) (T.L p) +
  ∑ i, dyad (U.E i p) (T.E i p)

structure AdaptedAt (T : SkyFrame) (f : Frame) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (p : V 4) : Prop where
  positive : 0 < w p
  ξ : T.ξ p = w p • X
  L : T.L p = w p • evalOne f (pd 0 z p) + pd 0 w p • X
  E : ∀ i, T.E i p = w p • evalOne f (da i z p) + da i w p • X
  N : ∃ r : ℝ, T.N p = w p • evalOne f (v p) + r • X

def alongL (A : Conn) (z : V 4 → V 4) (p : V 4) : Mat 6 6 :=
  evalOne (A (z p)) (pd 0 z p)

def alongE (A : Conn) (z : V 4 → V 4) (p : V 4) (i : Fin 3) : Mat 6 6 :=
  evalOne (A (z p)) (da i z p)

/-- Tangential connection table determined by the shear.
`a`, `d` are the potentials on cylinder slots. -/
structure RowsAt (T : SkyFrame) (a : Mat 6 6) (d : Fin 3 → Mat 6 6)
    (σ : News) (p : V 4) : Prop where
  lξ : pd 0 T.ξ p + a *ᵥ T.ξ p = T.L p
  lL : pd 0 T.L p + a *ᵥ T.L p = 0
  lE : ∀ i, pd 0 (T.E i) p + a *ᵥ T.E i p = 0
  lY : pd 0 T.Y p + a *ᵥ T.Y p = -((2⁻¹ : ℝ) • T.L p)
  lN : pd 0 T.N p + a *ᵥ T.N p = -(T.Y p) + (2⁻¹ : ℝ) • T.ξ p
  eξ : ∀ i, da i T.ξ p + d i *ᵥ T.ξ p = T.E i p
  eL : ∀ i, da i T.L p + d i *ᵥ T.L p = 0
  eE : ∀ i j, da i (T.E j) p + d i *ᵥ T.E j p =
    -(sp p j • T.E i p) - σ p i j • T.L p - q p i j • T.Y p -
    screenP σ p i j • T.ξ p
  eY : ∀ i, da i T.Y p + d i *ᵥ T.Y p =
    (∑ j, screenP σ p i j • T.E j p) + divT σ p i • T.L p
  eN : ∀ i, da i T.N p + d i *ᵥ T.N p =
    (∑ j, σ p i j • T.E j p) - divT σ p i • T.ξ p

/-- All frame data and the table, but no transverse derivatives prescribed. -/
structure ConfigAt (T : SkyFrame) (A : Conn) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (σ : News) (p : V 4) : Prop where
  basis : BasisAt T p
  adapted : AdaptedAt T (e (A (z p))) z w v p
  smooth : SmoothAt T p
  regular : Regular A ∞ (z p)
  cdZ : ContDiffAt ℝ ∞ z p
  cdW : ContDiffAt ℝ ∞ w p
  cdV : ContDiffAt ℝ ∞ v p
  angular : AngularAt σ p
  rows : RowsAt T (alongL A z p) (alongE A z p) σ p

/-! ## Markings and canonical frame construction -/

/-- Only `N` needs a scalar adjustment (to get exact trace zero).
`Y` is dual by elementary null algebra. -/
def canonical (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ) (v : V 4 → V 4) :
    SkyFrame :=
  let f := fun p => e (A (z p))
  let ξ := fun p => w p • X
  let l := fun p => w p • evalOne (f p) (pd 0 z p) + pd 0 w p • X
  let E := fun i p => w p • evalOne (f p) (da i z p) + da i w p • X
  let N := fun p =>
    let n := w p • evalOne (f p) (v p)
    let s := ∑ i, pair n (da i (E i) p + alongE A z p i *ᵥ E i p)
    n + (s / 2) • ξ p
  let y := fun p =>
    let t := (w p)⁻¹ • Y₀
    let u := t - pair t (N p) • l p - pair t (l p) • N p -
      ∑ i, pair t (E i p) • E i p
    u - (pair u u / 2) • ξ p
  ⟨ξ, l, E, y, N⟩

def frameShear (T : SkyFrame) (A : Conn) (z : V 4 → V 4) : News :=
  fun p => Matrix.of fun i j =>
    -pair (T.N p) (da i (T.E j) p + alongE A z p i *ᵥ T.E j p)

/-- Matching a spacetime representative at one point. -/
structure Matches (A : Conn) (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ)
    (x : V 4) (i : V 6) : Prop where
  metric_eq : g x = metric (A x)
  christ_eq : Coord.christ g x = Gamma A x
  scale_deriv : ∀ u, fderiv ℝ Ω x u = pair i (evalOne (e (A x)) u)

/-- Inputs for canonical frames on actual marked solutions. -/
structure MarkAt (A : Conn) (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (I : V 4 → V 6)
    (z : V 4 → V 4) (w : V 4 → ℝ) (v : V 4 → V 4) (p : V 4) : Prop where
  round : RoundAt g Ω z w v p
  regular : Regular A ∞ (z p)
  cdZ : ContDiffAt ℝ ∞ z p
  cdI : ContDiffAt ℝ ∞ I (z p)
  diffΩ : DifferentiableAt ℝ Ω (z p)
  representative : Matches A g Ω (z p) (I (z p))
  zero : Ω (z p) = 0
  orth : pair (I (z p)) X = 0
  parallel : D A I (z p) = 0
  k : K A (z p) = 0
  simple : ∀ i j, ∃ u, pair X u = 0 ∧ F A (z p) i j = wedge X u

/-! ## Spacetime slots -/

/-- A null frame except for its last null slot. `g` here can be
`w ^ 2 • g_compact`. -/
structure Screen (p : V 4) (g : Mat 4 4) (l : V 4) (e : Fin 3 → V 4) : Prop where
  mem : p ∈ cyl
  symm : g.IsSymm
  ll : bil g l l = 0
  le : ∀ i, bil g l (e i) = 0
  ee : ∀ i j, bil g (e i) (e j) = q p i j
  tangent : ∑ i, sp p i • e i = 0

structure LastSlot (g : Mat 4 4) (l : V 4) (e : Fin 3 → V 4) (v : V 4) : Prop where
  vl : bil g v l = 1
  ve : ∀ i, bil g v (e i) = 0
  vv : bil g v v = 0

/-- Construct the last slot from any transverse seed. -/
def lastSlot (g : Mat 4 4) (l : V 4) (e : Fin 3 → V 4) (seed : V 4) : V 4 :=
  let t := (bil g seed l)⁻¹ • seed
  let u := t - ∑ i, bil g t (e i) • e i
  u - (bil g u u / 2) • l

/-! ## Connection and curvature prescription -/

def shift (T : SkyFrame) (σ : News) (p : V 4) (i : Fin 3) : Mat 6 6 :=
  (∑ j, pd 0 σ p i j • wedge (T.ξ p) (T.E j p)) -
  (∑ j, σ p i j • wedge (T.L p) (T.E j p)) -
  divT σ p i • wedge (T.ξ p) (T.L p)

def goalLV (T : SkyFrame) (σ : News) (c : V 4 → ℝ) (p : V 4) : Mat 6 6 :=
  wedge (T.ξ p) ((∑ j, radB σ p j • T.E j p) + c p • T.L p)

def goalVA (T : SkyFrame) (σ : News) (c : V 4 → ℝ) (b : V 4 → V 3)
    (p : V 4) (i : Fin 3) : Mat 6 6 :=
  wedge (T.ξ p)
    ((∑ j, ((c p * q p i j - mag σ p i j) / 2) • T.E j p) + b p i • T.L p)

def evalTwo (f : Fin 4 → Fin 4 → Mat 6 6) (u v : V 4) : Mat 6 6 :=
  ∑ i, ∑ j, (u i * v j) • f i j

def actualLV (A : Conn) (z v : V 4 → V 4) (p : V 4) : Mat 6 6 :=
  evalTwo (F A (z p)) (pd 0 z p) (v p)

def actualVA (A : Conn) (z v : V 4 → V 4) (p : V 4) (i : Fin 3) : Mat 6 6 :=
  evalTwo (F A (z p)) (v p) (da i z p)

/-- Matching the assigned curvature on mixed slots.
There will be no need to explicitly prescribe tangent slots. -/
structure MixedAt (T : SkyFrame) (A : Conn) (z v : V 4 → V 4)
    (σ : News) (c : V 4 → ℝ) (b : V 4 → V 3) (p : V 4) : Prop where
  lv : actualLV A z v p = goalLV T σ c p
  va : actualVA A z v p = goalVA T σ c b p

/-! ## Half cylinder and early limits -/

def EarlyZero {F : Type*} [TopologicalSpace F] [Zero F] (f : V 4 → F) : Prop :=
  ∀ n ∈ sky, Tendsto (fun u => f (tx u n)) atTop (𝓝 0)

def EarlyLimit {F : Type*} [TopologicalSpace F] (f : V 4 → F) : Prop :=
  ∀ n ∈ sky, ∃ a, Tendsto (fun u => f (tx u n)) atTop (𝓝 a)

structure CoeffDecay (σ : News) (c : V 4 → ℝ) (b : V 4 → V 3) : Prop where
  radB : EarlyZero (fun p => p 0 • radB σ p)
  earlyC : EarlyZero (fun p => p 0 * c p)
  mag : EarlyZero (fun p => p 0 • mag σ p)
  earlyB : EarlyZero (fun p => p 0 • b p)

/-- Parallel transport back toward the vertex along each generator.
`P` need not transport angularly. -/
structure EarlyTransport (A : Conn) (z : V 4 → V 4) (s : Set ℝ)
    (P : V 4 → Mat 6 6) : Prop where
  limit : EarlyLimit P
  good : ∀ p ∈ cyl, p 0 ∈ s →
    (P p)ᵀ * tau * P p = tau ∧
    DifferentiableAt ℝ P p ∧ pd 0 P p = P p * alongL A z p

/-- The setup for transport on a genuine solution. -/
structure SolutionTrace (T : SkyFrame) (A : Conn) (z : V 4 → V 4)
    (w : V 4 → ℝ) (v : V 4 → V 4) (σ : News) (s : Set ℝ) : Prop where
  earlyLV : EarlyZero (actualLV A z v)
  earlyVA : EarlyZero (actualVA A z v)
  good : ∀ p ∈ cyl, p 0 ∈ s →
    ConfigAt T A z w v σ p ∧ K A (z p) = 0 ∧ ym A (z p) = 0

/-! ## Comparing two traces -/

structure FrameMapAt (T U : SkyFrame) (h : Mat 6 6) (p : V 4) : Prop where
  ξ : h *ᵥ T.ξ p = U.ξ p
  L : h *ᵥ T.L p = U.L p
  E : ∀ i, h *ᵥ T.E i p = U.E i p
  Y : h *ᵥ T.Y p = U.Y p
  N : h *ᵥ T.N p = U.N p

structure IntertwinesAt (A : Conn) (z : V 4 → V 4) (B : Conn) (z' : V 4 → V 4)
    (H : V 4 → Mat 6 6) (p : V 4) : Prop where
  l : pd 0 H p + alongL B z' p * H p = H p * alongL A z p
  angular : ∀ i, da i H p + alongE B z' p i * H p = H p * alongE A z p i

/-- The radiative tangent curvature is zero. In an adapted frame with generator
tractor `i`, this means `F(ℓ, ∙)` vanishes on all tangent vectors.
Independent of the marking. -/
def Silent (A : Conn) (x : V 4) (i : V 6) : Prop :=
  ∀ (u v : V 4) (r : ℝ), evalOne (e (A x)) u = i + r • X →
    pair i (evalOne (e (A x)) v) = 0 → evalTwo (F A x) u v = 0

/-! ## Theorems -/

class GAPI : Prop where
  lastSlot_valid {p : V 4} {G : Mat 4 4} {l : V 4} {e : Fin 3 → V 4}
      (hs : Screen p G l e) (seed : V 4) (hy : bil G seed l ≠ 0) :
    LastSlot G l e (lastSlot G l e seed)

  lastSlot_unique {p : V 4} {G : Mat 4 4} {l n n' : V 4} {e : Fin 3 → V 4}
      (hs : Screen p G l e) (h : LastSlot G l e n) (h' : LastSlot G l e n') :
    n = n'

  spacetime_expand {p : V 4} {G : Mat 4 4} {l n : V 4} {e : Fin 3 → V 4}
      (hs : Screen p G l e) (h : LastSlot G l e n) (u : V 4) :
    bil G n u • l + bil G l u • n + ∑ i, bil G (e i) u • e i = u

  adapted_screen {T : SkyFrame} {z v : V 4 → V 4} {w : V 4 → ℝ} {f : Frame} {p : V 4}
      (ht : BasisAt T p) (ha : AdaptedAt T f z w v p)
      (hf : ∀ i, pair X (f i) = 0) :
    Screen p (w p ^ 2 • gram f) (pd 0 z p) (fun i => da i z p) ∧
    LastSlot (w p ^ 2 • gram f) (pd 0 z p) (fun i => da i z p) (v p)

  basis_expand {T : SkyFrame} {p : V 4}
      (ht : BasisAt T p) (x : V 6) :
    pair (T.Y p) x • T.ξ p + pair (T.ξ p) x • T.Y p +
    pair (T.N p) x • T.L p + pair (T.L p) x • T.N p +
    ∑ i, pair (T.E i p) x • T.E i p = x

  cd_map {T U : SkyFrame} {p : V 4}
      (ht : SmoothAt T p) (hu : SmoothAt U p) :
    ContDiffAt ℝ ∞ (T.map U) p

  frame_map {T U : SkyFrame} {p : V 4}
      (ht : BasisAt T p) (hu : BasisAt U p) :
    (T.map U p)ᵀ * tau * T.map U p = tau ∧
    FrameMapAt T U (T.map U p) p

  eq_frame_map {T U : SkyFrame} {p : V 4}
      (ht : BasisAt T p) {h : Mat 6 6} (hh : FrameMapAt T U h p) :
    h = T.map U p

  map_intertwines {T U : SkyFrame} {A B : Conn} {z z' v v' : V 4 → V 4} {w w' : V 4 → ℝ}
      {σ : News} {p : V 4}
      (hp : p ∈ cyl)
      (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y)
      (hu : ∀ᶠ y in 𝓝[cyl] p, ConfigAt U B z' w' v' σ y) :
    IntertwinesAt A z B z' (T.map U) p

  map_unique {T U : SkyFrame} {A B : Conn} {z z' v v' : V 4 → V 4} {w w' : V 4 → ℝ} {σ : News}
      {p : V 4} {H : V 4 → Mat 6 6}
      (hp : p ∈ cyl)
      (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y)
      (hu : ∀ᶠ y in 𝓝[cyl] p, ConfigAt U B z' w' v' σ y)
      (hh : ∀ᶠ y in 𝓝[cyl] p, IsGauge (H y) ∧ 0 < factor (H y) ∧
        DifferentiableAt ℝ H y ∧ IntertwinesAt A z B z' H y) :
    H p = T.map U p

  /-- A genuine marked solution determines a canonical shear and frame. -/
  canonical_config {A : Conn} {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {I : V 4 → V 6}
      {z v : V 4 → V 4} {w : V 4 → ℝ} {p : V 4}
      (hp : p ∈ cyl)
      (hm : ∀ᶠ y in 𝓝[cyl] p, MarkAt A g Ω I z w v y) :
    let T := canonical A z w v
    let σ := frameShear T A z
    ConfigAt T A z w v σ p ∧ T.L p = I (z p)

  /-- The frame table also certifies the geometric marking. -/
  mark_of_config {T : SkyFrame} {A : Conn} {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z v : V 4 → V 4}
      {w : V 4 → ℝ} {σ : News} {p : V 4}
      (hp : p ∈ cyl)
      (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y)
      (hk : K A (z p) = 0)
      (hm : Matches A g Ω (z p) (T.L p)) :
    RoundAt g Ω z w v p ∧ ShearAt g z w v σ p

  shear_unique {g : V 4 → Mat 4 4} {z v : V 4 → V 4} {w : V 4 → ℝ} {σ τ : News} {p : V 4}
      (hp : p ∈ cyl)
      (hs : ShearAt g z w v σ p)
      (ht : ShearAt g z w v τ p) :
    σ p = τ p

  config_congr {T : SkyFrame} {A : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ} {σ τ : News} {p : V 4}
      (ht : ConfigAt T A z w v σ p)
      (ha : AngularAt τ p)
      (he : σ =ᶠ[𝓝[cyl] p] τ) :
    ConfigAt T A z w v τ p

  angular_pd0 {σ : News} {p : V 4}
      (hp : p ∈ cyl)
      (hs : ∀ᶠ y in 𝓝[cyl] p, AngularAt σ y) :
    AngularAt (pd 0 σ) p

  bDot_tangent {σ : News} {p : V 4}
      (hp : p ∈ cyl)
      (hs : ∀ᶠ y in 𝓝[cyl] p, AngularAt σ y)
      (c : V 4 → ℝ) :
    sp p ⬝ᵥ bDot σ c p = 0

  /-- Changing the shear changes the tangential potential by an explicit shift. -/
  rows_iff {T : SkyFrame} {σ τ : News} {p : V 4}
      {a : Mat 6 6} {d : Fin 3 → Mat 6 6}
      (ht : BasisAt T p) (hr : RowsAt T a d σ p)
      (hs : ∀ᶠ y in 𝓝[cyl] p, AngularAt σ y)
      (ht' : ∀ᶠ y in 𝓝[cyl] p, AngularAt τ y)
      (a' : Mat 6 6) (d' : Fin 3 → Mat 6 6) :
    RowsAt T a' d' τ p ↔
      a' = a ∧ ∀ i, d' i = d i + shift T τ p i - shift T σ p i

  shift_skew (T : SkyFrame) (σ : News) (p : V 4) (i : Fin 3) :
    skew (shift T σ p i)

  shift_ann {T : SkyFrame} {p : V 4}
      (ht : BasisAt T p) (σ : News) (i : Fin 3) :
    shift T σ p i *ᵥ T.ξ p = 0

  shift_tangent {σ : News} {p : V 4}
      (T : SkyFrame)
      (hp : p ∈ cyl)
      (hs : ∀ᶠ y in 𝓝[cyl] p, AngularAt σ y) :
    ∑ i, sp p i • shift T σ p i = 0

  goal_skew (T : SkyFrame) (σ : News) (c : V 4 → ℝ) (b : V 4 → V 3) (p : V 4) :
    skew (goalLV T σ c p) ∧ ∀ i, skew (goalVA T σ c b p i)

  goal_tangent {σ : News} {b : V 4 → V 3} {p : V 4}
      (T : SkyFrame) (c : V 4 → ℝ)
      (hp : p ∈ cyl)
      (hs : ∀ᶠ y in 𝓝[cyl] p, AngularAt σ y)
      (hb : sp p ⬝ᵥ b p = 0) :
    ∑ i, sp p i • goalVA T σ c b p i = 0

  /-- Matching the target mixed slots fixes all curvature,
  giving the normality and scale curvature constraints. -/
  mixed_normal {T : SkyFrame} {A : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ} {σ : News}
      {c : V 4 → ℝ} {b : V 4 → V 3} {p : V 4}
      (hp : p ∈ cyl)
      (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y)
      (ha : AspectsAt σ c b p)
      (hm : MixedAt T A z v σ c b p) :
    Normal A (z p) ∧ dK A (z p) = 0 ∧ ∀ i j, F A (z p) i j *ᵥ T.L p = 0

  /-- Tangential constraints for characteristic preparation. -/
  mixed_reduced {T : SkyFrame} {A : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ} {σ : News}
      {c : V 4 → ℝ} {b : V 4 → V 3} {p : V 4} {H : V 4 → Mat 6 6}
      (hp : p ∈ cyl)
      (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y ∧
        AspectsAt σ c b y ∧ MixedAt T A z v σ c b y)
      (hd : DifferentiableAt ℝ H (z p))
      (hz : ∀ᶠ y in 𝓝[cyl] p, H (z y) = 0) :
    evalOne (reduced A H (z p)) (pd 0 z p) = 0 ∧
    ∀ i, evalOne (reduced A H (z p)) (da i z p) = 0

  silent_of_zero {T : SkyFrame} {A : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ} {p : V 4}
      (hp : p ∈ cyl)
      (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v 0 y) :
    Silent A (z p) (T.L p)

  /-- Use at the late end to transfer nonradiation between markings.
  This uses the vanishing of transverse traceless tensors on the round sphere. -/
  pd_zero_of_silent {T : SkyFrame} {A : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ} {σ : News}
      {s : Set ℝ}
      (hs : IsOpen s)
      (ht : ∀ p ∈ cyl, p 0 ∈ s →
        ConfigAt T A z w v σ p ∧ Silent A (z p) (T.L p)) :
    ∀ p ∈ cyl, p 0 ∈ s → pd 0 σ p = 0

  early_goal {T : SkyFrame} {σ : News} {c : V 4 → ℝ} {b : V 4 → V 3}
      (hd : CoeffDecay σ c b)
      (hξ : EarlyLimit (fun p => (p 0)⁻¹ • T.ξ p))
      (hl : EarlyLimit T.L)
      (he : ∀ i, EarlyLimit (T.E i)) :
    EarlyZero (goalLV T σ c) ∧ EarlyZero (goalVA T σ c b)

  /-- The target agrees with the actual curvature in the reference.
  Both satisfy the tangential transport equations with zero early limit. -/
  mixed_reference {T : SkyFrame} {A : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ} {σ : News}
      {c : V 4 → ℝ} {b : V 4 → V 3} {s : Set ℝ} {P : V 4 → Mat 6 6}
      (hs : IsOpen s) (hu : IsUpperSet s)
      (ht : SolutionTrace T A z w v σ s)
      (hp : EarlyTransport A z s P)
      (ha : ∀ p ∈ cyl, p 0 ∈ s → AspectsAt σ c b p)
      (he : EarlyZero (goalLV T σ c) ∧ EarlyZero (goalVA T σ c b)) :
    ∀ p ∈ cyl, p 0 ∈ s → MixedAt T A z v σ c b p

  /-- Curvature uniqueness on the cone. Use after gauge synchronization. -/
  trace_curvature {T : SkyFrame} {A B : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ} {σ : News}
      {s : Set ℝ} {P : V 4 → Mat 6 6}
      (hs : IsOpen s) (hu : IsUpperSet s)
      (ha : SolutionTrace T A z w v σ s)
      (hb : SolutionTrace T B z w v σ s)
      (hp : EarlyTransport A z s P) :
    ∀ p ∈ cyl, p 0 ∈ s → F A (z p) = F B (z p)

/-- Propagation of constraints for the reduced Yang–Mills system.
Here the chamber can be as short as desired, and we assume appropriate
barriers (as in the energy API). -/
class SubsidiaryAPI : Prop where
  propagate {A : Conn} {H : V 4 → Mat 6 6} {I : V 4 → V 6}
      {S : Set (V 4)}
      (base : EnergyBase S (fun x => metric (A x)))
      (cuts : S ⊆ closure {x ∈ interior S |
        ∃ c, Cut S (fun y => metric (A y)) c ∧ 0 < c x})
      (ha : ∀ x ∈ S, Regular A ∞ x)
      (hh : ∀ x ∈ S, ContDiffAt ℝ ∞ H x)
      (hi : ∀ x ∈ S, ContDiffAt ℝ ∞ I x)
      (red : ∀ x ∈ S, reduced A H x = 0)
      (radial : ∀ x ∈ S, evalOne (D A I x) x = 0)
      (boundary : ∀ x ∈ S, rad (sp x) = x 0 →
        H x = 0 ∧ Normal A x ∧ dK A x = 0 ∧ ∀ i j, F A x i j *ᵥ I x = 0) :
    ∀ x ∈ S, H x = 0 ∧ ym A x = 0 ∧ Normal A x ∧ D A I x = 0

/-! ## Integration along generators -/

lemma eq_limit_atTop {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : F} (hl : Tendsto f atTop (𝓝 x)) {a : ℝ}
    (h : ∀ t, a ≤ t → HasDerivAt f 0 t) :
    f a = x := by
  have he : ∀ᶠ b in atTop, f b = f a := by
    filter_upwards [eventually_ge_atTop a] with b hb
    exact constant_of_has_deriv_right_zero
      (fun t ht => (h t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (h t ht.1).hasDerivWithinAt) b (right_mem_Icc.mpr hb)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm he)) hl

lemma primitive_unique {σ τ f : News} (hs : Angular σ) (ht : Angular τ)
    (hσ : Primitive σ f) (hτ : Primitive τ f) :
    EqOn σ τ cyl := by
  intro p hp
  have hn : sp p ∈ sky := hp
  rw [← tx_sp p, ← sub_eq_zero]
  have hl := (hσ.1 _ hn).sub (hτ.1 _ hn)
  rw [sub_zero] at hl
  refine eq_limit_atTop hl (fun t _ => ?_)
  have hmem : tx t (sp p) ∈ cyl := tx_mem_cyl.mpr hn
  have he := (smul_right_injective _ (by norm_num : (-2 : ℝ) ≠ 0))
    ((hσ.2 _ hmem).symm.trans (hτ.2 _ hmem))
  have hds := hasDerivAt_tx_left ((hs _ hmem).cd.differentiableAt (by simp))
  have hdt := hasDerivAt_tx_left ((ht _ hmem).cd.differentiableAt (by simp))
  simpa only [he, sub_self] using hds.fun_sub hdt

lemma primitive_zero_early {σ f : News} (hs : Angular σ)
    (hσ : Primitive σ f) (hf : CompactTime f) :
    ∃ R : ℝ, ∀ p ∈ cyl, R ≤ p 0 → σ p = 0 := by
  obtain ⟨R, hR⟩ := hf
  refine ⟨R, fun p hp h => ?_⟩
  rw [← tx_sp p]
  refine eq_limit_atTop (hσ.1 _ hp) (fun t ht => ?_)
  have hmem : tx t (sp p) ∈ cyl := tx_mem_cyl.mpr hp
  have hz := hR (tx t (sp p)) ((h.trans ht).trans (le_abs_self t))
  rw [hσ.2 _ hmem] at hz
  rw [← (smul_eq_zero.mp hz).resolve_left (by norm_num)]
  exact hasDerivAt_tx_left ((hs _ hmem).cd.differentiableAt (by simp))

/-! ## Basic helper lemmas -/

variable {T : SkyFrame} {A B : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ}
variable {σ : News} {c : V 4 → ℝ} {b : V 4 → V 3} {p : V 4}

lemma ConfigAt.copy (ht : ConfigAt T A z w v σ p)
    (hb : Regular B ∞ (z p)) (he : e (B (z p)) = e (A (z p)))
    (hl : alongL B z p = alongL A z p)
    (ha : alongE B z p = alongE A z p) :
    ConfigAt T B z w v σ p where
  basis := ht.basis
  adapted := he.symm ▸ ht.adapted
  smooth := ht.smooth
  regular := hb
  cdZ := ht.cdZ
  cdW := ht.cdW
  cdV := ht.cdV
  angular := ht.angular
  rows := by rw [hl, ha]; exact ht.rows

lemma ConfigAt.copy_eq (ht : ConfigAt T A z w v σ p)
    (hb : Regular B ∞ (z p)) (he : B (z p) = A (z p)) :
    ConfigAt T B z w v σ p := by
  refine ht.copy hb (congrArg e he) ?_ ?_
  · unfold alongL
    rw [he]
  · funext i
    unfold alongE
    rw [he]

lemma MixedAt.copy (hm : MixedAt T A z v σ c b p)
    (he : F B (z p) = F A (z p)) :
    MixedAt T B z v σ c b p where
  lv := by rw [← hm.lv]; unfold actualLV; rw [he]
  va := by
    rw [← hm.va]
    funext i
    unfold actualVA
    rw [he]

lemma angularAt_zero (p : V 4) : AngularAt 0 p where
  cd := contDiffAt_const
  symm := rfl
  tangent := Matrix.zero_mulVec _
  trace := Matrix.trace_zero _ _

variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {I : V 4 → V 6}

lemma canonical_shear [GAPI] (hp : p ∈ cyl)
    (hm : ∀ᶠ y in 𝓝[cyl] p, MarkAt A g Ω I z w v y) :
    ShearAt g z w v (frameShear (canonical A z w v) A z) p := by
  have he := (GAPI.canonical_config hp hm).2
  have h := hm.self_of_nhdsWithin hp
  refine (GAPI.mark_of_config (T := canonical A z w v) (Ω := Ω) hp ?_ h.k ?_).2
  · filter_upwards [eventually_eventually_nhdsWithin.mpr hm, self_mem_nhdsWithin] with _ hm' hy
    exact (GAPI.canonical_config hy hm').1
  · rw [he]
    exact h.representative

lemma config_of_shear [GAPI] (hp : p ∈ cyl)
    (hm : ∀ᶠ y in 𝓝[cyl] p, MarkAt A g Ω I z w v y)
    (hs : ∀ᶠ y in 𝓝[cyl] p, ShearAt g z w v σ y) :
    ConfigAt (canonical A z w v) A z w v σ p ∧ (canonical A z w v).L p = I (z p) := by
  obtain ⟨ht, he⟩ := GAPI.canonical_config hp hm
  refine ⟨GAPI.config_congr ht (hs.self_of_nhdsWithin hp).1 ?_, he⟩
  filter_upwards [eventually_eventually_nhdsWithin.mpr hm, hs, self_mem_nhdsWithin] with _ hm' hs' hy
  exact GAPI.shear_unique hy (canonical_shear hy hm') hs'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G
