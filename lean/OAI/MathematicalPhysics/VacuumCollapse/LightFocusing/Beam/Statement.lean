module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CartanTetrad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Paper III, principal result A: focusing by vacuum waves

* We obtain exact vacuum solutions on the *same* slab; in particular
  staying on a foliated (spacelike-sliced) branch.
* `core`: closed time interval × the closed 1/4 disk in
  spatial coordinates, for testing convergence; slice-wise interiors
  suffice to cover the manifold.
* First derivatives: weak Lᵖ for every 1 ≤ p < ∞, stated via dual pairings
  (q varies in (1,∞], including ∞ to test weak L¹).
* To specify the sense of wavelength we include scale estimates for the
  oscillations, up to second derivatives.
* Optical conclusions: see `Optic.Agrees`. Eventual passage
  of every accuracy test (including shrinking-interval shear comparisons
  for δ in compact subintervals of (0,1/8]).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

/-! ## The slab

Represent the metric in pointwise-preferred components on the
product spacetime. Test it in finitely many product charts (panels),
using spacetime coordinates. Time slab [0,1]. -/

abbrev Stage (Y : Mfd 3) : Mfd 4 := line ×ᵐ Y
abbrev MetricField (Y : Mfd 3) := (ℝ × Y) → Mat 4 4

def plank (U : Set (V 3)) : Set (V 4) := {z | z 0 ∈ Icc 0 1 ∧ sp z ∈ U}

variable {Y : Mfd 3}

section
open Pack
variable [Pack Y]

def panel (i : Disk Y) : OpenPartialHomeomorph (ℝ × Y) (V 4) :=
  prodChart line Y (line.chart 0) (patch i)

def box (i : Disk Y) : Set (V 4) := plank (patch i).target

def core (i : Disk Y) : Set (V 4) := plank (closedDisk i (1 / 4))

def formula (g : MetricField Y) (i : Disk Y) : V 4 → Mat 4 4 :=
  (Stage Y).inChart g (panel i)

/-- Smooth symmetric two-tensor; on-slab, Lorentzian metric with
spacelike level slices. -/
structure OnStage (g : MetricField Y) : Prop where
  cd {i z} : sp z ∈ (patch i).target → ContDiffAt ℝ ∞ (formula g i) z
  symm {i z} : sp z ∈ (patch i).target → (formula g i z).IsSymm
  sliced {i z} : z ∈ box i → Sliced (formula g i z)

structure Vacuum (g : MetricField Y) : Prop extends OnStage g where
  zero {i z} : z ∈ box i → Coord.ricci (formula g i) z = 0

/-- Initial data unchanged off D. -/
def SameOutside (D : Set Y) (g g' : MetricField Y) : Prop :=
  ∀ (i : Disk Y), ∀ x ∈ (patch i).target, (patch i).symm x ∉ D →
    Coord.sliceData (formula g' i) 0 x = Coord.sliceData (formula g i) 0 x

end

/-!
## Einstein–Vlasov slab input

* Product coordinates.
* Following `Bichar`, a particle is labelled by the spatial part p
  of a **past**-raising null covector `wav G p`. (Negate the physical
  particle momentum.) This is a convenient sign for phase transport.
* `stress` integrates its tensor square using the mass-shell measure
  in these spatial covector coordinates; units so Einstein tensor equals
  stress tensor.
* The fields are extended smoothly off the slab for convenience. **No**
  extension as solutions, nor nonnegativity of the density there, required.
-/

section
open Pack SmoothBranching.Bichar

abbrev Density (Y : Mfd 3) := (ℝ × Y) → V 3 → ℝ

def stress (G : Mat 4 4) (f : V 3 → ℝ) : Mat 4 4 :=
  ∫ p, (f p / (√(-G.det) * (-aff G p))) • Matrix.vecMulVec (wav G p) (wav G p)

/-- Transport equation in coordinates with slice time as parameter.
Six-dimensional characteristics have velocity `(vel, force)`. -/
def Carries (g : Met) (f : V 4 → V 3 → ℝ) (z : V 4) : Prop :=
  ∀ p : V 3, p ≠ 0 →
    fderiv ℝ (Function.uncurry f) (z, p) (tang (g z) p, force g z p) = 0

/-- Spatial support (closed) at t=0. -/
def fuel (f : Density Y) : Set Y := closure {x : Y | ∃ p, f (0, x) p ≠ 0}

variable [Pack Y]

/-- Density seen in panel coordinates (so input p is also
in panel coordinates). -/
def distribution (f : Density Y) (i : Disk Y) (z : V 4) (p : V 3) : ℝ :=
  let y := (panel i).symm z
  f y ((jac Y (flat 3) (patch i) y.2)ᵀ *ᵥ p)

structure Gas (g : MetricField Y) (f : Density Y) : Prop where
  cd {i z} : sp z ∈ (patch i).target → ContDiffAt ℝ ∞ (formula g i) z
  sliced {i z} : sp z ∈ (patch i).target → Sliced (formula g i z)
  cd_f {i z} : sp z ∈ (patch i).target → ∀ p,
    ContDiffAt ℝ ∞ (Function.uncurry (distribution f i)) (z, p)
  band : ∃ b B : ℝ, 0 < b ∧ ∀ (i z p), sp z ∈ (patch i).target →
    distribution f i z p ≠ 0 → ‖p‖ ∈ Icc b B
  nonneg {i z} : z ∈ box i → ∀ p, 0 ≤ distribution f i z p
  carries {i z} : z ∈ box i → Carries (formula g i) (distribution f i) z
  einstein {i z} : z ∈ box i →
    Coord.einstein (formula g i) z = stress (formula g i z) (distribution f i z)

end

/-!
## Optical comparison

We test *vertex-to-screen* Jacobi maps in parallel null frames.
The independent variable is slice time. The dependent variables
include a signed affine parameter, with value zero at launch.
This allows clean statements through both temporal faces, for
either time orientation and for comparisons both at common levels
and at common affine parameters.

`Agrees g a h k` tests at finite accuracy `tol k`. Our conclusion:
for every k the test eventually passes simultaneously for all
launches as specified there.
-/

namespace Optic

abbrev band : Set ℝ := Icc 0 1

/-- Our differential equations can hold on closed intervals. -/
def Rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) (f v : ℝ → E) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt f (v t) s t

/-! ### Parallel null frames in coordinates -/

/-- Local spacetime coordinates (time first). -/
abbrev X := V 4

/-- Coordinate metric coefficients. -/
abbrev G := X → Mat 4 4

/-- Endomorphisms of the two-dimensional screen in a given frame. -/
abbrev Screen := Mat 2 2

/-- Position and frame (vectors as columns). -/
abbrev State := X × Mat 4 4

/-- Velocity (affine tangent to the ray). -/
def tangent (z : State) : X := z.2.col 0

/-- Screen vectors in columns 2,3; column 1 is a null partner. -/
def axis (F : Mat 4 4) (i : Fin 2) : X := F.col (i.succ.succ)

/-- Gram matrix of a normalized frame. -/
def gram : Mat 4 4 := Matrix.of fun i j =>
  if i = 0 then (if j = 1 then 1 else 0)
  else if i = 1 then (if j = 0 then 1 else 0)
  else if i = j then 1 else 0

def IsFrame (g F : Mat 4 4) : Prop :=
  pull g F = gram

/-- Parallel frame ODE (derivative per affine parameter). -/
def spray (g : G) (z : State) : State :=
  (tangent z, Matrix.of fun i j => -Coord.christApply g z.1 (tangent z) (z.2.col j) i)

/-- Affine length per unit slice time. Signed. -/
def lapse (F : Mat 4 4) : ℝ := (F 0 0)⁻¹

/-- Parallel frame ODE parametrized by slice time. -/
def field (g : G) (z : State) : State :=
  lapse z.2 • spray g z

/-- Curvature matrix from an all-down curvature tensor. -/
def tidalOf (R : T4 4) (F : Mat 4 4) : Screen :=
  Matrix.of fun i j => eval4 R (axis F i) (F.col 0) (axis F j) (F.col 0)

/-! ### Null rays on the slab -/

/-- Event and frame; as in `MetricField`, the frame components use
the preferred chart *at each point*. -/
structure StateOn (Y : Mfd 3) where
  event : ℝ × Y
  F : Mat 4 4

/-- Slice time. -/
abbrev level (x : StateOn Y) : ℝ := x.event.1

/-- Affine length per unit change in slice time. -/
def tick (x : StateOn Y) : ℝ := lapse x.F

/-- Screen curvature in the given frame. -/
def tide (g : MetricField Y) (x : StateOn Y) : Screen :=
  tidalOf ((Stage Y).riemann g x.event) x.F

/-- Ricci tensor evaluated on the affine tangent. -/
def focusing (g : MetricField Y) (x : StateOn Y) : ℝ :=
  bil ((Stage Y).ricci g x.event) (x.F.col 0) (x.F.col 0)

variable [Pack Y]

def Inside (i : Disk Y) (x : StateOn Y) : Prop := x.event ∈ (panel i).source

/-- Event and frame in panel coordinates. Used inside the panel. -/
def see (i : Disk Y) (x : StateOn Y) : State :=
  (panel i x.event, jac (Stage Y) (flat 4) (panel i) x.event * x.F)

/-- Inverse of `see`, inside. -/
def here (i : Disk Y) (z : State) : StateOn Y :=
  ⟨(panel i).symm z.1, jac (flat 4) (Stage Y) (panel i).symm z.1 * z.2⟩

/-- A null geodesic with parallel frame, parametrized by slice time
(column 0 is the tangent per unit affine parameter). -/
structure Ray (g : MetricField Y) (s : Set ℝ) (r : ℝ → StateOn Y) : Prop where
  level_eq : ∀ t ∈ s, level (r t) = t
  valid : ∀ t ∈ s, IsFrame (g (r t).event) (r t).F
  cont : ContinuousOn (fun t => (r t).event) s
  ode (i : Disk Y) : ∀ t ∈ s, Inside i (r t) →
    HasDerivWithinAt (see i ∘ r) (field (formula g i) (see i (r t))) s t

/-! ### Jacobi equation -/

/-- Screen Jacobi system on an interval, with signed reparametrization
rate `l` and tidal matrix `T`. -/
structure Jacobi (s : Set ℝ) (l : ℝ → ℝ) (T D P : ℝ → Screen) : Prop where
  dx : Rate s D (fun t => l t • P t)
  dp : Rate s P (fun t => l t • (-(T t * D t)))

/-- Beam traces: parallel frame, affine parameter,
vertex-to-screen displacement map, and its affine derivative. -/
structure Pencil (Y : Mfd 3) where
  r : ℝ → StateOn Y
  affine : ℝ → ℝ
  D : ℝ → Screen
  P : ℝ → Screen

/-- The beam equations on the full closed band. Only values on
the band matter. -/
structure Shoots (g : MetricField Y) (x : StateOn Y) (u : Pencil Y) : Prop where
  level_mem : level x ∈ band
  start : u.r (level x) = x
  affine_zero : u.affine (level x) = 0
  D_zero : u.D (level x) = 0
  P_one : u.P (level x) = 1
  ray : Ray g band u.r
  clock : Rate band u.affine (tick ∘ u.r)
  jacobi : Jacobi band (tick ∘ u.r) (tide g ∘ u.r) u.D u.P

/-! ### Observables -/

def tf (b : Screen) : Screen := b - (b.trace / 2) • (1 : Screen)

def shearNormSq (b : Screen) : ℝ := ((tf b)ᵀ * tf b).trace

def zeros (D : ℝ → Screen) (s : Set ℝ) : Set ℝ := {t ∈ s | (D t).det = 0}

/-- Count singularities of the Jacobi displacement matrix,
with multiplicity dim ker (so 2 when the whole matrix is zero).
We count even the vertex (when in the interval).
Finiteness also part of the theorem. -/
def count (D : ℝ → Screen) (s : Set ℝ) : ℕ :=
  (zeros D s).ncard + {t ∈ s | D t = 0}.ncard

namespace Pencil
variable (u : Pencil Y)

def det (t : ℝ) : ℝ := (u.D t).det

/-- Deformation in screen components, away from singularities. -/
def deform (t : ℝ) : Screen := u.P t * (u.D t)⁻¹

def expansion (t : ℝ) : ℝ := (u.deform t).trace

def shearSq (t : ℝ) : ℝ := shearNormSq (u.deform t)

/-- Mean squared shear over the corresponding affine interval. -/
def shearAvg (s t : ℝ) : ℝ :=
  (∫ v in s..t, tick (u.r v) * u.shearSq v) / (u.affine t - u.affine s)

end Pencil

/-! ### Launch and comparison conventions -/

/-- Internal (Minkowski) to coordinate frame components using
the slice coframe of a metric matrix. -/
def mounted (g F : Mat 4 4) : Mat 4 4 :=
  (sliceCoframe g)⁻¹ * F

/-- Match launches in a panel by using the same event and same
internal null frame. -/
def launch (g : MetricField Y) (i : Disk Y) (x : X) (F : Mat 4 4) : StateOn Y :=
  here i (x, mounted (formula g i x) F)

/-- Modes of comparison: by slice time (including both ends),
or by common affine parameter on the shared interval. -/
structure Paired (u v : Pencil Y) (s t : ℝ) : Prop where
  left : s ∈ band
  right : t ∈ band
  sync : s = t ∨ u.affine s = v.affine t

/-- Tolerance and determinant threshold in the k-th test. -/
def tol (k : ℕ) : ℝ := (k + 1 : ℝ)⁻¹

/-- The finite-accuracy tests for a matched pair of beams. -/
structure Comparison (g : MetricField Y) (u v : Pencil Y) (h : ℝ) (k : ℕ) : Prop where
  clock {s t} : Paired u v s t → |v.affine t - u.affine s| ≤ tol k
  track {s t} : Paired u v s t → ∀ i : Disk Y, Inside i (u.r s) →
    (see i (u.r s)).1 ∈ core i →
    Inside i (v.r t) ∧ ‖see i (v.r t) - see i (u.r s)‖ ≤ tol k
  displacement {s t} : Paired u v s t → ‖v.D t - u.D s‖ ≤ tol k
  expansion {s t} : Paired u v s t → tol k ≤ |u.det s| →
    v.det t ≠ 0 ∧ |v.expansion t - u.expansion s| ≤ tol k
  shear {s t} : Paired u v s t → tol k ≤ |u.det s| →
    ∀ t' ∈ band, ∀ δ ∈ Icc (tol k) (1 / 8),
      v.affine t' - v.affine t = h ^ (1 - δ) →
      (∀ l ∈ uIcc t t', v.det l ≠ 0) ∧
        |v.shearAvg t t' - (u.shearSq s + focusing g (u.r s))| ≤ tol k
  conjugacy {s₀ s₁ t₀ t₁} :
    Paired u v s₀ t₀ → Paired u v s₁ t₁ → tol k ≤ |u.det s₀| → tol k ≤ |u.det s₁| →
    count v.D (uIcc t₀ t₁) = count u.D (uIcc s₀ s₁)

/-- Beams from every event with arbitrary normalized frame.
Well-definedness for the tests. -/
structure Sweeps (g : MetricField Y) : Prop where
  ray (x : StateOn Y) : level x ∈ band → IsFrame (g x.event) x.F → ∃ u, Shoots g x u
  launchable {i : Disk Y} {x F} : x ∈ core i → IsFrame (eta 4) F →
    ∃ u, Shoots g (launch g i x F) u
  affine {x u} : Shoots g x u → StrictMonoOn u.affine band ∨ StrictAntiOn u.affine band
  finite {x u} : Shoots g x u → (zeros u.D band).Finite

/-- Optical agreement test: simultaneously on a bounded launch
family (in panel coordinates and slice coframes). -/
structure Agrees (g a : MetricField Y) (h : ℝ) (k : ℕ) : Prop where
  background : Sweeps g
  actual : Sweeps a
  compare (i : Disk Y) (x : X) (F : Mat 4 4) :
    x ∈ core i → IsFrame (eta 4) F → ‖F‖ ≤ k →
    ∀ u v, Shoots g (launch g i x F) u → Shoots a (launch a i x F) v →
      Comparison g u v h k

end Optic

/-! ## Conclusion -/

open Filter Optic
open scoped ENNReal

/-- Pairing test for weak vanishing in every finite Lᵖ (of scalar quantities
on a compact coordinate rectangle). -/
def WeakZero (K : Set (V 4)) (v : ℕ → V 4 → ℝ) : Prop :=
  ∀ q : ℝ≥0∞, 1 < q → ∀ φ : V 4 → ℝ, MemLp φ q (volume.restrict K) →
    (∀ n, IntegrableOn (fun z => φ z * v n z) K) ∧
    Tendsto (fun n => ∫ z in K, φ z * v n z) atTop (𝓝 0)

/-- Control of a metric increment `u` at wavelength `h`. -/
structure Envelope (K : Set (V 4)) (h : ℝ) (u : V 4 → Mat 4 4) (w : V 4 → ℝ) : Prop where
  cont : ContinuousOn w K
  first (i a b : Fin 4) : ∀ x ∈ K, |pd i u x a b| ≤ w x
  second (i j a b : Fin 4) : ∀ x ∈ K, h * |pd i (pd j u) x a b| ≤ w x
  variation (a b : Fin 4) :
    ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ Real.sqrt h → |u x a b - u y a b| ≤ h * (w x + w y)

/-- Scale control with envelopes bounded in every finite Lᵖ (on compact K). -/
def AtWavelength (K : Set (V 4)) (h : ℕ → ℝ) (u : ℕ → V 4 → Mat 4 4) : Prop :=
  ∃ w : ℕ → V 4 → ℝ,
    (∀ n, Envelope K (h n) (u n) (w n)) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, (∫ x in K, |w n x| ^ (2 * k)) ≤ C

/-- Joint vacuum-wave realization: metric convergence, initial-data
localization and all optical conclusions. -/
structure Realization [Pack Y] (g : MetricField Y) (D : Set Y)
    (h : ℕ → ℝ) (g' : ℕ → MetricField Y) : Prop where
  pos (n) : 0 < h n
  to_zero : Tendsto h atTop (𝓝 0)
  vacuum (n) : Vacuum (g' n)
  initial (n) : SameOutside D g (g' n)
  uniform (i : Disk Y) :
    TendstoUniformlyOn (fun n => formula (g' n) i) (formula g i) atTop (core i)
  weak (i : Disk Y) (a b c : Fin 4) :
    WeakZero (core i) fun n z => pd a (formula (g' n) i - formula g i) z b c
  wavelength (i : Disk Y) :
    AtWavelength (core i) h (fun n => formula (g' n) i - formula g i)
  optics (k : ℕ) : ∀ᶠ n in atTop, Agrees g (g' n) (h n) k

/-- Focusing by vacuum waves on a given spatial manifold in packed coordinates. -/
def FocusingOn (Y : Mfd 3) [Pack Y] : Prop :=
  ∀ {g : MetricField Y} {f : Density Y},
    Gas g f → ∀ {D : Set Y}, IsOpen D → fuel f ⊆ D →
    ∃ h g', Realization g D h g'

/-- Focusing by vacuum waves. For any closed oriented smooth three-manifold:
we can change atlas and have a `Pack` and the realization theorem in this
presentation (so, encode gas solutions in this presentation). -/
def Focusing : Prop :=
  ∀ (M : Mfd 3) [CompactSpace M], Reg M ∞ → Atlas.Oriented M →
    ∃ c : Atlas.Change M, c.SameStructure ∧ ∃ _ : Pack c.on, FocusingOn c.on

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
