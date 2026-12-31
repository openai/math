module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs

/-!
# Compact cores: the reference geometry

This file specifies reference models, scri sleeves, and the basic
compact clock of the exit construction (ADd and also ADS, exit).
These definitions are entirely ordinary-real.

The reference core is a compact temporal region from a bent bottom
through scri, including either

* a vertex in the conformal completion (quiet case), or
* a final-cut boundary (finite window). In particular the latter
  may approach a Fold case.

No `∂t` timelike condition on the chart.

The calibration is via curves on a **compact parameter** `s`:
going away from the bottom, retarded time increases like `1/s` and
`s` decreases from 1. We give an equivalent construction of the Bondi
normalization by ODE on lifted null vectors in tractor space. The
compact curve extends *through* a vertex in the quiet case.

For both quiet and finite models we require a common *sleeve*:
the core chart next to its outer bottom rim starts with a Bondi-adapted
plot on the early cuts. This indicates how to match into the exterior.

`Coast` is the basic calibration geometry. The core theory will also
be used under perturbations, with very different bounds on the
derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Set Filter Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ### Fields

Two tractor connections are used. `A` for the full unsplit equations
on `raw`; `B` for the most sensitive flow. This distinction allows
cases where the lower fields of a split problem are under good control,
but derivatives or higher slots are not. One can just take `B=A` for
the standard unsplit case.
-/

structure Rig where
  raw : V 4 → CEFE.Raw
  B : Cartan.Conn

namespace Rig
variable (f : Rig)

def I (p : V 4) : V 6 := (f.raw p).I.vec
def A (p : V 4) : Fiber := (f.raw p).conn
def cap : Cap := CEFE.cap f.raw
def g : V 4 → Mat 4 4 := f.cap.g
def Ω : V 4 → ℝ := f.cap.Ω
def grad : V 4 → V 4 := Coord.gradUp f.g f.Ω
def phys : V 4 → Mat 4 4 := f.cap.physical

structure Regular (k : ℕ∞ω) (p : V 4) : Prop where
  cd_raw : ContDiffAt ℝ k f.raw p
  cd_B : ContDiffAt ℝ k f.B p
  sliced : Sliced (f.g p)
  skew (i : Fin 4) : Cartan.skew (f.B p i)
  same_e (i : Fin 4) : f.B p i *ᵥ X = f.A p i *ᵥ X
  same_I (i : Fin 4) : f.B p i *ᵥ f.I p = f.A p i *ᵥ f.I p

structure Exact (k : ℕ∞ω) (p : V 4) : Prop extends f.Regular k p where
  exact_ : CEFE.Exact f.raw 0 p 0

def unsplit (u : V 4 → CEFE.Raw) : Rig := ⟨u, fun p => (u p).conn⟩

end Rig

/-! ### Sleeve

Plot coordinates are (retarded time, (1+z)θ) where `z`=`zed` tends
to 0 at scri. In `plot`, as elsewhere, allow non-unit angular input
(nonzero). Early rim cut at `early`. In `Gauge`, the compact Bondi
gauge is specified only up to the order needed. For starting a core,
a derivative condition `Still` gives also vanishing shear.
-/

def zed (q : V 4) : ℝ := rad (sp q) - 1

def plot (u z : ℝ) (x : V 3) : V 4 := tx u ((1 + z) • dir x)

structure Sleeve where
  early : ℝ
  map : V 4 → V 4
  factor : V 4 → ℝ

namespace Sleeve
variable (l : Sleeve) (f : Rig)

def tick (u : ℝ) := (u - l.early + 1)⁻¹
def ret (s : ℝ) := l.early - 1 + s⁻¹
def rim (x : V 3) := plot l.early 0 x

def scale (q : V 4) := l.factor q * f.Ω (l.map q)
def metric (q : V 4) : Mat 4 4 := l.factor q ^ 2 • Coord.pullback l.map f.g q

structure Regular (k : ℕ∞ω) (q : V 4) : Prop where
  cd_map : ContDiffAt ℝ k l.map q
  cd_factor : ContDiffAt ℝ k l.factor q
  pos : 0 < l.factor q

/-- The value prescribed at scri. -/
def form (q a b : V 4) : ℝ :=
  a 0 * (sp q ⬝ᵥ sp b) + b 0 * (sp q ⬝ᵥ sp a) +
    ((sp a ⬝ᵥ sp b) - (sp q ⬝ᵥ sp a) * (sp q ⬝ᵥ sp b))

def radial (q : V 4) (x y : V 3) : ℝ :=
  bil (fderiv ℝ (l.metric f) q (tx 0 (sp q))) (tx 0 x) (tx 0 y)

structure Gauge (k : ℕ∞ω) (q : V 4) : Prop extends l.Regular k q where
  scale : l.scale f q = zed q
  value (h : zed q = 0) (a b : V 4) : bil (l.metric f q) a b = form q a b

def Still (q : V 4) : Prop :=
  zed q = 0 → ∀ x y, sp q ⬝ᵥ x = 0 → sp q ⬝ᵥ y = 0 → l.radial f q x y = -2 * (x ⬝ᵥ y)

end Sleeve

/-! ### Calibration ODE

Compact lace coordinates are (s, x), with x for angles and s
decreasing from 1. `ξ` projects to the distinguished ray, `vel`
is to be its tractor derivative.

With `ξ` a nonzero multiple of X these data have natural evolution:
`Dξ/ds = vel`, `D vel/ds = 0` with D for the connection `B`. For the
definition of the flow, the first equation is imposed only in slots
1–5. Slot 0 follows in correct null configurations.
-/

structure Lace where
  pos : V 4 → V 4
  lam : V 4 → ℝ
  vel : V 4 → V 6

def Lace.ξ (a : Lace) (c : V 4) : V 6 := a.lam c • X

abbrev State := V 4 × ℝ × V 6

def Lace.state (a : Lace) (c : V 4) : State := (a.pos c, a.lam c, a.vel c)

/-- Contraction of tractor connection. -/
def along (b : Fiber) (v : V 4) : Mat 6 6 := ∑ i, v i • b i

def velocity (b : Fiber) (r : ℝ) (w : V 6) : State :=
  let v := r⁻¹ • ((coframe b)⁻¹ *ᵥ middle w)
  let a := along b v
  (v, w 1 - r * (a *ᵥ X) 1, -(a *ᵥ w))

namespace Rig
variable (f : Rig)

def rhs (z : State) := velocity (f.B z.1) z.2.1 z.2.2

def evo : Evolution State := odeC fun z => f.rhs z.2

variable (l : Sleeve)

def start (x : V 3) : State :=
  let p := l.map (l.rim x)
  let r := l.factor (l.rim x)
  (p, r, r • X - f.I p)

def Lives (c : V 4) : Prop := f.evo.Lives 1 (f.start l (sp c)) (c 0)

def curve (c : V 4) : State := f.evo.flow 1 (f.start l (sp c)) (c 0)

def cal : Lace where
  pos c := (f.curve l c).1
  lam c := (f.curve l c).2.1
  vel c := (f.curve l c).2.2

lemma cal_state (c : V 4) : (f.cal l).state c = f.curve l c := rfl

end Rig

/-! ### The model

Use `quiet = true` for vertex geometry. In that case `w` is just 1;
otherwise, the top boundary is described as `w = 0`. No regularity
of `w` is required far from this boundary. We don't in general prescribe
a shape of K on the bottom, other than the rim behavior.
-/

structure Model where
  f : Rig
  sl : Sleeve
  quiet : Bool
  K : Set (V 4)
  v : V 4
  R : ℝ
  w : V 4 → ℝ

namespace Model
variable (m : Model)

def Tip (p : V 4) : Prop := m.quiet = true ∧ p = m.v

def topGrad : V 4 → V 4 := Coord.gradUp m.f.g m.w

structure Cone : Prop where
  vertex : m.v ∈ m.K
  time_pos : 0 < m.v 0
  Ω_zero : m.f.Ω m.v = 0
  crit : fderiv ℝ m.f.Ω m.v = 0
  hess : ∃ b : ℝ, b < 0 ∧ Coord.hessian m.f.g m.f.Ω m.v = b • m.f.g m.v
  cone_iff : ∀ᶠ q in 𝓝 m.v, q ∈ m.K ↔ 0 ≤ m.f.Ω q ∧ 0 ≤ m.f.grad q 0

structure Valid (k : ℕ∞ω) : Prop where
  low : 8 ≤ k
  high : k ≤ ∞
  compact : IsCompact m.K
  exact_ {p} : p ∈ m.K → ∀ᶠ q in 𝓝 p, m.f.Exact k q
  local_iff {p} : p ∈ m.K → ¬m.Tip p →
    ∀ᶠ q in 𝓝 p, q ∈ m.K ↔ 0 ≤ q 0 ∧ 0 ≤ m.f.Ω q ∧ 0 ≤ m.w q
  scri {p} : p ∈ m.K → ¬m.Tip p → m.f.Ω p = 0 →
    0 < m.f.grad p 0 ∧ bil (m.f.g p) (m.f.grad p) (m.f.grad p) = 0
  gap {p} : p ∈ m.K → 0 < m.w p → ∃ d > 0, ∀ᶠ q in 𝓝 p, d < m.w q
  cd_w {p} : p ∈ m.K → m.w p = 0 → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k m.w q
  top {p} : p ∈ m.K → m.w p = 0 →
    0 < m.topGrad p 0 ∧ bil (m.f.g p) (m.topGrad p) (m.topGrad p) ≤ 0
  transverse {p} : p ∈ m.K → m.w p = 0 → m.f.Ω p = 0 →
    0 < p 0 ∧ bil (m.f.g p) (m.f.grad p) (m.topGrad p) < 0
  cone : m.quiet = true → m.Cone
  no_top : m.quiet = true → ∀ p, m.w p = 1
  radius : 0 < m.R
  bottom {x} : tx 0 x ∈ m.K → rad x ≤ m.R
  rim (x : V 3) : tx 0 x ∈ m.K ∧ m.f.Ω (tx 0 x) = 0 ↔ rad x = m.R
  plot_rim {x} : x ≠ 0 → m.sl.map (m.sl.rim x) = tx 0 (m.R • dir x)
  sleeve {x} : x ≠ 0 →
    ∀ᶠ q in 𝓝 (m.sl.rim x), m.sl.Gauge m.f k q ∧ m.sl.Still m.f q

def Strict : Prop :=
  ∀ ⦃p⦄, p ∈ m.K → m.w p = 0 → bil (m.f.g p) (m.topGrad p) (m.topGrad p) < 0

/-! #### Canonical calibration -/

def line : Lace := m.f.cal m.sl

/-- Good tick times through `c`. -/
def Runs (c : V 4) : Prop :=
  c 0 ∈ Icc 0 1 ∧
    ∀ t ∈ Icc (c 0) 1,
      m.f.Lives m.sl (tx t (sp c)) ∧ 0 < m.line.lam (tx t (sp c)) ∧
        m.line.pos (tx t (sp c)) ∈ m.K

/-- End of calibration, tick of final cut on this generator; 0 if quiet. -/
def edge (x : V 3) : ℝ := sInf {s : ℝ | m.Runs (tx s x)}

def Face : Set (V 4) := {c | sp c ≠ 0 ∧ c 0 ∈ Icc (m.edge (sp c)) 1}

def Rim : Set (V 4) := {p | p 0 = 0 ∧ rad (sp p) = m.R}

/-- Open-margin conclusions along the calibration curve. -/
structure Margin (k : ℕ∞ω) (c : V 4) : Prop where
  lives : m.f.Lives m.sl c
  lam : 0 < m.line.lam c
  cd : ContDiffAt ℝ k m.line.state c
  field : m.f.Exact k (m.line.pos c)
  ξ : m.line.ξ c = m.f.I (m.line.pos c) + (c 0) • m.line.vel c
  scri : m.f.Ω (m.line.pos c) = 0
  past : pd 0 m.line.pos c 0 < 0
  null : bil (m.f.g (m.line.pos c)) (pd 0 m.line.pos c) (pd 0 m.line.pos c) = 0
  grad : m.f.grad (m.line.pos c) = (-(c 0) * m.line.lam c) • pd 0 m.line.pos c

structure Coast (k : ℕ∞ω) : Prop where
  edge_nonneg {x} : x ≠ 0 → 0 ≤ m.edge x
  edge_lt {x} : x ≠ 0 → m.edge x < 1
  edge_zero {x} : x ≠ 0 → (m.edge x = 0 ↔ m.quiet = true)
  edge_cd {x} : x ≠ 0 → ContDiffAt ℝ k m.edge x
  runs {c} : sp c ≠ 0 → (m.Runs c ↔ c ∈ m.Face)
  margin {c} : c ∈ m.Face → ∀ᶠ c' in 𝓝 c, m.Margin k c'
  mem {c} : c ∈ m.Face → m.line.pos c ∈ m.K
  tip {c} : c ∈ m.Face → (m.Tip (m.line.pos c) ↔ c 0 = 0)
  top {c} : c ∈ m.Face →
    (m.w (m.line.pos c) = 0 ↔ m.quiet = false ∧ c 0 = m.edge (sp c))
  bottom {c} : c ∈ m.Face → (m.line.pos c 0 = 0 ↔ c 0 = 1)
  cover {p} : p ∈ m.K → m.f.Ω p = 0 → ∃ c ∈ m.Face, m.line.pos c = p
  unique {c d} : c ∈ m.Face → d ∈ m.Face → 0 < c 0 →
    m.line.pos c = m.line.pos d → c 0 = d 0 ∧ dir (sp c) = dir (sp d)

end Model

class CoastAPI : Prop where
  coast {m : Model} {k} : m.Valid k → m.Coast k

/-! ### Frame algebra

Use three extrinsic angular slots. Unit-direction data are read by taking
the angular input unit; `screen` is the matrix q of orthogonal projection
off the angular direction.

The compact frame consists of

* I from the field;
* V, the lace velocity `vel`;
* Eᵢ, its angular derivatives (angular homogeneity −1);
* N from a traced angular Hessian;
* L, a null vector pairing to 1 with I and orthogonal to V,N,E.

Derivatives are by the unsplit connection `A`. The point of this frame
is a direct algebraic news read-off (2P below), regular even at the tip.
-/

def screen (x : V 3) : Mat 3 3 := 1 - Matrix.vecMulVec (dir x) (dir x)

/-- Test-vector error. Useful in the frame algebra, to state both exact
identities (error zero) and their robustness up to very small errors. -/
def Match {G : Type*} [SeminormedAddCommGroup G] (ε : ℝ) (u v : G) : Prop := ‖u - v‖ ≤ ε

lemma match_zero {G : Type*} [NormedAddCommGroup G] (u v : G) : Match 0 u v ↔ u = v := by
  simp [Match, sub_eq_zero]

namespace Lace
variable (a : Lace) (f : Rig)

def A : Conn := pullback f.A a.pos
def I (c : V 4) := f.I (a.pos c)
def E (c : V 4) (i : Fin 3) := D (a.A f) a.vel c i.succ

/-- r² times angular Hessian in spatial variables with domain connection
corrected to give the angular Hessian on the unit sphere. -/
def J (c : V 4) (i j : Fin 3) : V 6 :=
  rad (sp c) ^ 2 • D (a.A f) (fun d => a.E f d j) c i.succ +
    sp c i • a.E f c j + sp c j • a.E f c i

def N (c : V 4) := (- (1 / 2 : ℝ)) • (∑ i, a.J f c i i)

def L (c : V 4) : V 6 :=
  let y := a.I f c
  let n := a.N f c
  let v := a.vel c
  let w := (y ⬝ᵥ y)⁻¹ • (tau *ᵥ y)
  let z := w - pair w v • (n - v) - pair w n • v -
    rad (sp c) ^ 2 • (∑ i, pair w (a.E f c i) • a.E f c i)
  z - (pair z z / 2) • y

def TF (c : V 4) (i j : Fin 3) := a.J f c i j + screen (sp c) i j • a.N f c

def P (c : V 4) : Mat 3 3 := Matrix.of fun i j => pair (a.N f c) (a.TF f c i j)
def Q (c : V 4) : Mat 3 3 := Matrix.of fun i j => pair (a.L f c) (a.TF f c i j)

/-- Half shear. Use only at nonzero tick. -/
def sigma (c : V 4) := (c 0)⁻¹ • a.P f c - a.Q f c

/-- Canonical transverse tractor at nonzero tick, cut trace normalization. -/
def T (c : V 4) := a.L f c + (c 0)⁻¹ • (a.vel c - a.N f c) + (2 * (c 0) ^ 2)⁻¹ • a.I f c

/-- Pulled curvature, tick-angular slots. -/
def field (c : V 4) (i : Fin 3) : Mat 6 6 :=
  ∑ j, ∑ l, (pd 0 a.pos c j * pd i.succ a.pos c l) • Cartan.F f.A (a.pos c) j l

structure Gram (c : V 4) (ε : ℝ) : Prop where
  radial : Match ε (∑ i, sp c i • a.E f c i) 0
  ee (i j : Fin 3) : Match ε (pair (a.E f c i) (a.E f c j))
    (screen (sp c) i j / rad (sp c) ^ 2)
  ei (i : Fin 3) : Match ε (pair (a.E f c i) (a.I f c)) 0
  ev (i : Fin 3) : Match ε (pair (a.E f c i) (a.vel c)) 0
  en (i : Fin 3) : Match ε (pair (a.E f c i) (a.N f c)) 0
  el (i : Fin 3) : Match ε (pair (a.E f c i) (a.L f c)) 0
  ii : Match ε (pair (a.I f c) (a.I f c)) 0
  iv : Match ε (pair (a.I f c) (a.vel c)) 0
  iN : Match ε (pair (a.I f c) (a.N f c)) 0
  il : Match ε (pair (a.I f c) (a.L f c)) 1
  vv : Match ε (pair (a.vel c) (a.vel c)) 0
  vn : Match ε (pair (a.vel c) (a.N f c)) 1
  vl : Match ε (pair (a.vel c) (a.L f c)) 0
  nn : Match ε (pair (a.N f c) (a.N f c)) 1
  nl : Match ε (pair (a.N f c) (a.L f c)) 0
  ll : Match ε (pair (a.L f c) (a.L f c)) 0

structure STF (x : V 3) (M : Mat 3 3) (ε : ℝ) : Prop where
  symm : Match ε Mᵀ M
  trace : Match ε M.trace 0
  radial : Match ε (M *ᵥ x) 0

structure Laws (c : V 4) (ε : ℝ) : Prop where
  gram : a.Gram f c ε
  ξ : Match ε (a.ξ c) (a.I f c + (c 0) • a.vel c)
  dξ : Match ε (D (a.A f) a.ξ c 0) (a.vel c)
  dξ_ang (i : Fin 3) : Match ε (D (a.A f) a.ξ c i.succ) ((c 0) • a.E f c i)
  dI (i : Fin 4) : Match ε (D (a.A f) (a.I f) c i) 0
  dV : Match ε (D (a.A f) a.vel c 0) 0
  dE (i : Fin 3) : Match ε (D (a.A f) (fun z => a.E f z i) c 0) 0
  dN : Match ε (D (a.A f) (a.N f) c 0) 0
  dL : Match ε (D (a.A f) (a.L f) c 0) 0
  tf (i j : Fin 3) :
    Match ε (a.TF f c i j) (a.P f c i j • a.vel c + a.Q f c i j • a.I f c)
  stfP : STF (sp c) (a.P f c) ε
  stfQ : STF (sp c) (a.Q f c) ε
  angular (i : Fin 3) :
    let d := D (a.A f) (a.L f) c i.succ
    Match ε d (pair d (a.N f c) • a.vel c - ∑ j, a.Q f c i j • a.E f c j)
  news : Match ε (pd 0 (a.P f) c) ((c 0) • pd 0 (a.Q f) c)
  curvature (i j : Fin 3) :
    Match ε (rad (sp c) ^ 2 • (a.field f c i *ᵥ a.E f c j))
      (pd 0 (a.Q f) c i j • a.ξ c)

/-- Pole input at the tip. -/
def pole : V 4 := tx 0 (Pi.single 0 1)

/-- Fixed angle frame from the tip. Read off from the velocity,
taking the time column of the Lorentz matrix to correspond to
velocity data via the *negative* time direction. -/
def alignment : Mat 4 4 :=
  let v (x) := middle (a.vel (tx 0 x))
  let e (i : Fin 3) : V 3 := Pi.single i 1
  let t := (-(1 / 2 : ℝ)) • (v (e 0) + v (-(e 0)))
  let r (i) := (1 / 2 : ℝ) • (v (e i) - v (-(e i)))
  Matrix.of fun j => tx (t j) (fun i => r i j)

structure AtTip (x : V 3) (ε : ℝ) : Prop where
  pos : Match ε (a.pos (tx 0 x)) (a.pos pole)
  lam : Match ε (a.lam (tx 0 x)) (a.lam pole)
  P : Match ε (a.P f (tx 0 x)) 0
  lor : Match ε (pull (eta 4) a.alignment) (eta 4)
  vel : Match ε (middle (a.vel (tx 0 x))) (a.alignment *ᵥ tx (-1) (dir x))
  N : Match ε (middle (a.N f (tx 0 x))) (a.alignment *ᵥ tx 0 (dir x))
  E (i : Fin 3) : Match ε (rad x • middle (a.E f (tx 0 x) i))
    (a.alignment *ᵥ tx 0 (screen x i))

end Lace

/-- Continued Bondi coordinates of the sleeve along a generator from the
early rim to this tick. Includes *field* regularity along this part of
the sleeve. -/
def Sleeve.Active (l : Sleeve) (f : Rig) (k : ℕ∞ω) (c : V 4) : Prop :=
  sp c ≠ 0 ∧ 0 < c 0 ∧
  ∀ t ∈ uIcc (c 0) 1,
    ∀ᶠ q in 𝓝 (plot (l.ret t) 0 (sp c)), l.Gauge f k q ∧ f.Exact k (l.map q)

class FrameAPI : Prop where
  /-- The frame laws hold *through* scri tips and ends in lace coordinates. -/
  frame {m : Model} {k} : m.Valid k → 32 ≤ k →
    ∀ c ∈ m.Face, ∀ᶠ c' in 𝓝 c, m.line.Laws m.f c' 0
  tip {m : Model} {k} : m.Valid k → 32 ≤ k → m.quiet = true →
    ∀ x, x ≠ 0 → m.line.AtTip m.f x 0
  /-- On a still part of a continued sleeve, shear and news vanish
  (the rest of the sleeve needn't be still). -/
  still {m : Model} {k} : m.Valid k → 32 ≤ k →
    ∀ c ∈ m.Face, m.sl.Active m.f k c →
      (∀ᶠ q in 𝓝 (plot (m.sl.ret (c 0)) 0 (sp c)), m.sl.Still m.f q) →
      ∀ᶠ c' in 𝓝 c, m.line.sigma m.f c' = 0 ∧ m.line.P m.f c' = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
