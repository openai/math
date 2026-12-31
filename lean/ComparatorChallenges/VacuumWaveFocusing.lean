module

public import Mathlib

/-!
# Focusing of light by vacuum gravitational waves
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

-- Match the geometric instances from the individual source modules.
attribute [-instance] LocallyConvexSpace.toPolynormableSpace CompleteLattice.toCompletePartialOrder

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

section

open Set TopologicalSpace
open scoped ContDiff

attribute [-instance] PolynormableSpace.continuousSMul Matrix.finiteDimensional

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

structure Mfd (n : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [second : SecondCountableTopology carrier]
  chart : carrier → OpenPartialHomeomorph carrier (V n)
  mem (p : carrier) : p ∈ (chart p).source
  compat (p q : carrier) :
    ContDiffOn ℝ 1 (chart q ∘ (chart p).symm) ((chart p).target ∩ (chart p).symm ⁻¹' (chart q).source)

instance {n} : CoeSort (Mfd n) Type := ⟨Mfd.carrier⟩

attribute [instance] Mfd.top Mfd.t2 Mfd.second

variable {m n : ℕ} (M : Mfd m) (N : Mfd n)

def inCharts (f : M → N) (p : M) (q : N) := N.chart q ∘ f ∘ (M.chart p).symm

def CdWithinAt (k : ℕ∞ω) (f : M → N) (s : Set M) (x : M) : Prop :=
  ContinuousWithinAt f s x ∧
  ∀ (p : M) (q : N), x ∈ (M.chart p).source → f x ∈ (N.chart q).source →
    ContDiffWithinAt ℝ k (inCharts M N f p q) ((M.chart p).symm ⁻¹' s) (M.chart p x)

def CdAt (k : ℕ∞ω) (f : M → N) (x : M) : Prop :=
  CdWithinAt M N k f univ x

def Cd (k : ℕ∞ω) (f : M → N) : Prop :=
  ∀ x, CdAt M N k f x

def Reg (k : ℕ∞ω) : Prop :=
  Cd M M k id

attribute [local instance high] Module.Free.self in
def matCL (m n : ℕ) : Mat m n ≃L[ℝ] (V n →L[ℝ] V m) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

def jac (f : M → N) (x : M) : Mat n m :=
  (matCL n m).symm (fderiv ℝ (inCharts M N f x (f x)) (M.chart x x))

abbrev flat (n : ℕ) : Mfd n where
  carrier := V n
  chart _ := OpenPartialHomeomorph.refl _
  mem _ := trivial
  compat _ _ := contDiffOn_id

abbrev line : Mfd 1 where
  carrier := ℝ
  chart _ := (Homeomorph.piUnique (fun _ : Fin 1 => ℝ)).symm.toOpenPartialHomeomorph
  mem _ := trivial
  compat p q := by
    refine contDiffOn_id.congr ?_
    intro v _
    funext i
    change v default = v i
    rw [Subsingleton.elim (default : Fin 1) i]

def vprod (m n : ℕ) : (V m × V n) ≃L[ℝ] V (m + n) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) finSumFinEquiv)

def prodChart (e : OpenPartialHomeomorph M (V m)) (f : OpenPartialHomeomorph N (V n)) :=
  (e.prod f).trans (vprod m n).toHomeomorph.toOpenPartialHomeomorph

abbrev Mfd.prod : Mfd (m + n) where
  carrier := M × N
  chart p := prodChart M N (M.chart p.1) (N.chart p.2)
  mem p := ⟨⟨M.mem _, N.mem _⟩, trivial⟩
  compat p q := by
    have h : ContDiff ℝ 1 ⇑(vprod m n).symm := (vprod m n).symm.contDiff
    refine (vprod m n).contDiff.comp_contDiffOn <| ContDiffOn.prodMk
        ((M.compat p.1 q.1).comp h.fst.contDiffOn ?_)
        ((N.compat p.2 q.2).comp h.snd.contDiffOn ?_)
    · intro x hx
      exact ⟨hx.1.2.1, hx.2.1.1⟩
    · intro x hx
      exact ⟨hx.1.2.2, hx.2.1.2⟩

end

section

-- Keep κ here so F has the same universe parameter as in ManCoords.pd.
variable {ι κ F : Type*} [DecidableEq ι]
variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

def pd (i : ι) (f : (ι → ℝ) → F) (x : ι → ℝ) : F :=
  fderiv ℝ f x (Pi.single i 1)

variable {n : ℕ}

def tx (t : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons t x

def sp (z : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => z i.succ

end

section

open scoped Matrix
variable {m n : ℕ}

def bil (g : Mat n n) (v w : V n) : ℝ := v ⬝ᵥ g *ᵥ w

def pull (g : Mat n n) (A : Mat n m) : Mat m m := Aᵀ * g * A

structure Lorentz (g : Mat n n) : Prop where
  isSymm : g.IsSymm
  exists_neg : ∃ v, bil g v v < 0
  perp_pos : ∀ {v w}, bil g v v < 0 → bil g v w = 0 → w ≠ 0 → 0 < bil g w w

def minSpeed (g : Mat n n) (t p : V n) : ℝ :=
  (bil g⁻¹ p t + Real.sqrt ((bil g⁻¹ p t)^2 - bil g⁻¹ t t * bil g⁻¹ p p)) / bil g⁻¹ t t

def minVel (g : Mat n n) (t p : V n) : V n :=
  let N := g⁻¹ *ᵥ (p - minSpeed g t p • t)
  (t ⬝ᵥ N)⁻¹ • N

def eta (n : ℕ) : Mat n n :=
  Matrix.diagonal fun i => if i.val = 0 then -1 else 1

structure Sliced [NeZero n] (g : Mat n n) : Prop extends Lorentz g where
  inv_neg : g⁻¹ 0 0 < 0

def sliceMetric (g : Mat (m+1) (m+1)) : Mat m m :=
  g.submatrix Fin.succ Fin.succ

def sliceNormal [NeZero n] (g : Mat n n) : V n :=
  -(√(-g⁻¹ 0 0))⁻¹ • g⁻¹.col 0

end

section

open _root_.Filter Set _root_.Matrix
variable {m n : ℕ} [NeZero n]

section Lapse

def sliceLapse (g : Mat n n) : ℝ := (√(-g⁻¹ 0 0))⁻¹

def sliceFlow (g : Mat n n) : V n := (g⁻¹ 0 0)⁻¹ • g⁻¹.col 0

end Lapse

section Spatial

def sliceShift (g : Mat (m+1) (m+1)) : V m := -sp (sliceFlow g)

end Spatial

end

section

section

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}

abbrev T3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ

abbrev T4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def eval4 (r : T4 n) (a b c d : V n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, r i j k l * a i * b j * c k * d l

namespace Coord

def christ (g : V n → Mat n n) (x : V n) : T3 n :=
  fun i j k => 2⁻¹ * ∑ l, (g x)⁻¹ i l * (pd j g x k l + pd k g x j l - pd l g x j k)

def christApply (g : V n → Mat n n) (x v w : V n) : V n :=
  fun i => ∑ j, ∑ k, christ g x i j k * v j * w k

def riemannUp (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => pd k (christ g) x i l j - pd l (christ g) x i k j +
    ∑ a, (christ g x i k a * christ g x a l j - christ g x i l a * christ g x a k j)

def riemann (g : V n → Mat n n) (x : V n) : T4 n :=
  fun i j k l => ∑ a, g x i a * riemannUp g x a j k l

def ricci (g : V n → Mat n n) (x : V n) : Mat n n :=
  Matrix.of fun j l => ∑ i, riemannUp g x i j i l

def scalar (g : V n → Mat n n) (x : V n) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * ricci g x i j

def einstein (g : V n → Mat n n) (x : V n) : Mat n n :=
  ricci g x - (2⁻¹ * scalar g x) • g x

end Coord

namespace Mfd

def pullback (M : Mfd m) (N : Mfd n) (f : M → N) (g : N → Mat n n) (x : M) : Mat m m :=
  pull (g (f x)) (jac M N f x)

variable (M : Mfd n)

def inChart (g : M → Mat n n) (φ : OpenPartialHomeomorph M (V n)) : V n → Mat n n :=
  (flat n).pullback M φ.symm g

def riemann (g : M → Mat n n) (x : M) : T4 n :=
  Coord.riemann (M.inChart g (M.chart x)) (M.chart x x)

def ricci (g : M → Mat n n) (x : M) : Mat n n :=
  Coord.ricci (M.inChart g (M.chart x)) (M.chart x x)

end Mfd

end

open Coord
open scoped Matrix Matrix.Norms.Elementwise

end

abbrev Data := V 3 → Mat 3 3 × Mat 3 3

section

open scoped Matrix Matrix.Norms.Elementwise
variable {m n : ℕ}

namespace Coord

variable (g : V n → Mat n n) (f : V m → V n)

def along (v : V m → V n) (x : V m) (i : Fin m) : V n :=
  pd i v x + christApply g (f x) (pd i f x) (v x)

def acc (x : V m) (i j : Fin m) : V n :=
  along g f (pd j f) x i

def second (x : V m) (ν : V n) : Mat m m :=
  Matrix.of fun i j => -bil (g (f x)) ν (acc g f x i j)

end Coord

end

namespace Coord

def sliceData (g : V 4 → Mat 4 4) (t : ℝ) : Data := fun x =>
  (sliceMetric (g (tx t x)), second g (tx t) x (sliceNormal (g (tx t x))))

end Coord

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def grad (u : V n → E) (x : V n) (i : Fin n) : E :=
  pd i u x

end

-- Keep generated proofs local to the source module whose definitions follow.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace Bichar

open scoped Matrix Matrix.Norms.Elementwise Topology

def ham (G : Mat 4 4) (p : V 3) : ℝ :=
  minSpeed G (Pi.single 0 1) (tx 0 p)

def wav (G : Mat 4 4) (p : V 3) : V 4 :=
  tx (-ham G p) p

def vel (G : Mat 4 4) (p : V 3) : V 3 :=
  sp (minVel G (Pi.single 0 1) (tx 0 p))

variable (g : V 4 → Mat 4 4)

def force (z : V 4) (p : V 3) : V 3 :=
  -sp (grad (fun y => ham (g y) p) z)

end Bichar

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace Bichar

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

abbrev Met := V 4 → Mat 4 4

def tang (G : Mat 4 4) (p : V 3) : V 4 := tx 1 (vel G p)

def aff (G : Mat 4 4) (p : V 3) : ℝ := (G⁻¹ *ᵥ wav G p) 0

end Bichar

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

open SmoothBranching Set Filter MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise ENNReal

namespace Atlas

/-- All preferred charts give the same orientation (positive determinant
for the coordinate differential from preferred basis at x to chart). -/
def Oriented (M : Mfd 3) : Prop :=
  ∀ p x, x ∈ (M.chart p).source → 0 < (jac M (flat 3) (M.chart p) x).det

/-- All preferred charts use volume coordinates for the same volume form. -/
def Volume (M : Mfd 3) : Prop :=
  ∀ p x, x ∈ (M.chart p).source → (jac M (flat 3) (M.chart p) x).det = 1

/-- Replace the atlas (same underlying topological space). -/
structure Change (M : Mfd 3) where
  chart : M → OpenPartialHomeomorph M (V 3)
  mem : ∀ p, p ∈ (chart p).source
  compat : ∀ p q,
    ContDiffOn ℝ 1 (chart q ∘ (chart p).symm)
      ((chart p).target ∩ (chart p).symm ⁻¹' (chart q).source)

def Change.on {M : Mfd 3} (c : Change M) : Mfd 3 :=
  { M with chart := c.chart, mem := c.mem, compat := c.compat }

/-- Same oriented smooth structure: the identity is a positive diffeomorphism. -/
def Change.SameStructure {M : Mfd 3} (c : Change M) : Prop :=
  Cd M c.on ∞ id ∧ Cd c.on M ∞ id ∧ ∀ p, 0 < (jac M c.on id p).det

end Atlas

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

abbrev Stage (Y : Mfd 3) : Mfd 4 := Mfd.prod line Y
abbrev MetricField (Y : Mfd 3) := (ℝ × Y) → Mat 4 4

def plank (U : Set (V 3)) : Set (V 4) := {z | z 0 ∈ Icc 0 1 ∧ sp z ∈ U}

variable {Y : Mfd 3}

open SmoothBranching.Bichar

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

def tf (b : Screen) : Screen := b - (b.trace / 2) • (1 : Screen)

def shearNormSq (b : Screen) : ℝ := ((tf b)ᵀ * tf b).trace

def zeros (D : ℝ → Screen) (s : Set ℝ) : Set ℝ := {t ∈ s | (D t).det = 0}

/-- Count singularities of the Jacobi displacement matrix,
with multiplicity dim ker (so 2 when the whole matrix is zero).
We count even the vertex (when in the interval).
Finiteness is required in Sweeps. -/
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
/-- Modes of comparison: by slice time (including both ends),
or by common affine parameter on the shared interval. -/
structure Paired (u v : Pencil Y) (s t : ℝ) : Prop where
  left : s ∈ band
  right : t ∈ band
  sync : s = t ∨ u.affine s = v.affine t

/-- Tolerance and determinant threshold in the k-th test. -/
def tol (k : ℕ) : ℝ := (k + 1 : ℝ)⁻¹

end Optic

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

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Observation

open SmoothBranching Set Filter MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

/-- A finite cover in volume coordinates. The smaller concentric balls
cover the spatial manifold and determine where convergence is tested. -/
class Cover (Y : Mfd 3) where
  reg : Reg Y ∞
  det : Atlas.Volume Y
  count : ℕ
  radius : ℝ
  radius_pos : 0 < radius
  center : Fin count → V 3
  anchor : Fin count → Y
  patch : Fin count → OpenPartialHomeomorph Y (V 3)
  patch_eq (i) : patch i = Y.chart (anchor i)
  target (i) : (patch i).target = Metric.ball (center i) radius
  pref : Y → Fin count
  pref_eq (p) : patch (pref p) = Y.chart p
  pref_small (p) : Y.chart p p ∈ Metric.ball (center (pref p)) (radius / 4)
  /-- The momentum cutoff is uniform under changes of panel. -/
  change_bound : ∃ C : ℝ, 0 < C ∧ ∀ (i j : Fin count) (x : V 3),
    x ∈ (patch i).target → (patch i).symm x ∈ (patch j).source →
      let J : Mat 3 3 := Matrix.of fun b a => pd a (patch j ∘ (patch i).symm) x b
      ∀ v : V 3, √(∑ k, ((Jᵀ *ᵥ v) k) ^ 2) ≤ C * √(∑ k, (v k) ^ 2)

abbrev Patch (Y : Mfd 3) [Cover Y] := Fin (Cover.count Y)

variable {Y : Mfd 3} [Cover Y]

/-- Closed coordinate disk, r in units of the chart radius. -/
def closedDisk (i : Patch Y) (r : ℝ) : Set (V 3) :=
  Metric.closedBall (Cover.center i) (r * Cover.radius Y)

open Cover

def panel (i : Patch Y) : OpenPartialHomeomorph (ℝ × Y) (V 4) :=
  prodChart line Y (line.chart 0) (patch i)

def box (i : Patch Y) : Set (V 4) := plank (patch i).target

def core (i : Patch Y) : Set (V 4) := plank (closedDisk i (1 / 4))

def formula (g : MetricField Y) (i : Patch Y) : V 4 → Mat 4 4 :=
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
  ∀ (i : Patch Y), ∀ x ∈ (patch i).target, (patch i).symm x ∉ D →
    Coord.sliceData (formula g' i) 0 x = Coord.sliceData (formula g i) 0 x

/-- Density seen in panel coordinates (so input p is also
in panel coordinates). -/
def distribution (f : Density Y) (i : Patch Y) (z : V 4) (p : V 3) : ℝ :=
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

open Optic

def Inside (i : Patch Y) (x : StateOn Y) : Prop := x.event ∈ (panel i).source

/-- Event and frame in panel coordinates. Used inside the panel. -/
def see (i : Patch Y) (x : StateOn Y) : State :=
  (panel i x.event, jac (Stage Y) (flat 4) (panel i) x.event * x.F)

/-- Inverse of `see`, inside. -/
def here (i : Patch Y) (z : State) : StateOn Y :=
  ⟨(panel i).symm z.1, jac (flat 4) (Stage Y) (panel i).symm z.1 * z.2⟩

attribute [-instance] PolynormableSpace.continuousSMul in
/-- A null geodesic with parallel frame, parametrized by slice time
(column 0 is the tangent per unit affine parameter). -/
structure Ray (g : MetricField Y) (s : Set ℝ) (r : ℝ → StateOn Y) : Prop where
  level_eq : ∀ t ∈ s, level (r t) = t
  valid : ∀ t ∈ s, IsFrame (g (r t).event) (r t).F
  cont : ContinuousOn (fun t => (r t).event) s
  ode (i : Patch Y) : ∀ t ∈ s, Inside i (r t) →
    HasDerivWithinAt (see i ∘ r) (field (formula g i) (see i (r t))) s t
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

/-- One step of upper Cholesky factorization for the spatial metric. -/
def extend {n : ℕ} (next : Mat n n → Mat n n) (A : Mat (n + 1) (n + 1)) :
    Mat (n + 1) (n + 1) :=
  let row := fun i => A 0 i / √(A 0 0)
  let rest := next (Matrix.of fun i j => A i.succ j.succ - row i.succ * row j.succ)
  Matrix.of (Fin.cases row fun i => Fin.cases 0 (rest i))

/-- Use the same orthonormal coframe convention to launch the two beams. -/
def mounted (g F : Mat 4 4) : Mat 4 4 :=
  let c := extend (extend (extend (fun _ => 0))) (sliceMetric g)
  let frame : Mat 4 4 := Matrix.of (Fin.cons (Pi.single 0 (sliceLapse g))
    (fun i => tx ((c *ᵥ sliceShift g) i) (c i)))
  frame⁻¹ * F

/-- Match launches in a panel by using the same event and same
internal null frame. -/
def launch (g : MetricField Y) (i : Patch Y) (x : X) (F : Mat 4 4) : StateOn Y :=
  here i (x, mounted (formula g i x) F)

/-- The finite-accuracy tests for a matched pair of beams. -/
structure Comparison (g : MetricField Y) (u v : Pencil Y) (h : ℝ) (k : ℕ) : Prop where
  clock {s t} : Paired u v s t → |v.affine t - u.affine s| ≤ tol k
  track {s t} : Paired u v s t → ∀ i : Patch Y, Inside i (u.r s) →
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
  launchable {i : Patch Y} {x F} : x ∈ core i → IsFrame (eta 4) F →
    ∃ u, Shoots g (launch g i x F) u
  affine {x u} : Shoots g x u → StrictMonoOn u.affine band ∨ StrictAntiOn u.affine band
  finite {x u} : Shoots g x u → (zeros u.D band).Finite

/-- Optical agreement test: simultaneously on a bounded launch
family (in panel coordinates and slice coframes). -/
structure Agrees (g a : MetricField Y) (h : ℝ) (k : ℕ) : Prop where
  background : Sweeps g
  actual : Sweeps a
  compare (i : Patch Y) (x : X) (F : Mat 4 4) :
    x ∈ core i → IsFrame (eta 4) F → ‖F‖ ≤ k →
    ∀ u v, Shoots g (launch g i x F) u → Shoots a (launch a i x F) v →
      Comparison g u v h k

/-- Joint vacuum-wave realization: metric convergence, initial-data
localization and all optical conclusions. -/
structure Realization (g : MetricField Y) (D : Set Y)
    (h : ℕ → ℝ) (g' : ℕ → MetricField Y) : Prop where
  pos (n) : 0 < h n
  to_zero : Tendsto h atTop (𝓝 0)
  vacuum (n) : Vacuum (g' n)
  initial (n) : SameOutside D g (g' n)
  uniform (i : Patch Y) :
    TendstoUniformlyOn (fun n => formula (g' n) i) (formula g i) atTop (core i)
  weak (i : Patch Y) (a b c : Fin 4) :
    WeakZero (core i) fun n z => pd a (formula (g' n) i - formula g i) z b c
  wavelength (i : Patch Y) :
    AtWavelength (core i) h (fun n => formula (g' n) i - formula g i)
  optics (k : ℕ) : ∀ᶠ n in atTop, Agrees g (g' n) (h n) k

/-- Every smooth massless Einstein–Vlasov background on the slab, with
the stated momentum cutoffs, admits vacuum approximations on that same
slab. The beam tests include conjugate points counted with multiplicity. -/
theorem vacuumWaveFocusing :
    ∀ (M : Mfd 3) [CompactSpace M], Reg M ∞ → Atlas.Oriented M →
      ∃ c : Atlas.Change M, c.SameStructure ∧ ∃ _ : Cover c.on,
        ∀ {g : MetricField c.on} {f : Density c.on}, Gas g f →
          ∀ {D : Set c.on}, IsOpen D → fuel f ⊆ D → ∃ h g', Realization g D h g' := by
  sorry

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Observation
