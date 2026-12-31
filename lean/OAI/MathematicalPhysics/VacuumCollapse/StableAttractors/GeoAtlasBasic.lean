module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Manifold conventions

We work in subsets of ambient Hausdorff spaces; all maps are total,
with values off-domain ignored. This fits well with restriction,
coordinate calculations and Mathlib's APIs `ContinuousOn`, `MapsTo`,
`EqOn`, `IsCompact` etc.

Charts identify relatively open sets with subsets of `X d` with dense
interior. Smoothness up to any boundary means local extendibility, as in
`CNearAt` (for order `⊤` see the nuance there about neighborhoods). On
boundaryless manifolds this gives ordinary smoothness. `eDeriv` is the
derivative of an extension (derivative unique for C¹ by density).

We always supply the equivalent of a possibly discontinuous frame
of the tangent bundle: vectors at points are elements of `X d`.
Each chart specifies how to express them in chart coordinates
(`Chart.jac`). This convention avoids dependent types and bundles
without affecting which manifolds are considered: given any atlas
as usual, one can take, at each point, the frame of a chosen chart.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology
set_option autoImplicit false

section topology
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

/-- `t` relatively open in `s`, including containment. -/
def RelOpen (s t : Set P) : Prop :=
  t ⊆ s ∧ ∀ x ∈ t, t ∈ 𝓝[s] x

/-- Homeomorphism between subsets. -/
structure HomeoOn (s : Set P) (t : Set Q) (f : P → Q) (g : Q → P) : Prop where
  maps : MapsTo f s t
  inv_maps : MapsTo g t s
  left : LeftInvOn g f s
  right : LeftInvOn f g t
  cont : ContinuousOn f s
  inv_cont : ContinuousOn g t

/-- Dense interior (no closedness, convexity, etc. required). -/
def Thick (s : Set P) : Prop := s ⊆ closure (interior s)

end topology

variable {d e : ℕ} {P Q E F : Type}
  [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Locally extendible smoothness, intended at a point `x` of the domain.
For `k` finite: locally agrees on the domain with a map `C^k` on a
neighborhood. For `k = ⊤`: locally agrees on the domain with a map that
at every nearby point of the domain, for each `n : ℕ`, is `C^n` on a
neighborhood (that neighborhood can depend on `n`). -/
def CNearAt (k : ℕ∞) (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ g : E → F, g =ᶠ[𝓝[s] x] f ∧ ∀ᶠ y in 𝓝[s] x, CAt k g y

def CNear (k : ℕ∞) (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, CNearAt k f s x

/-- Derivative of a local C¹ extension (canonical on thick domains if such exists). -/
def eDeriv (s : Set E) (f : E → F) (x : E) : E →L[ℝ] F :=
  fderiv ℝ (Classical.epsilon fun g : E → F =>
    g =ᶠ[𝓝[s] x] f ∧ CAt 1 g x) x

/-- Matrix of `eDeriv`. -/
def eJac (s : Set (X d)) (f : X d → X e) (x : X d) : Mat e d :=
  fun i j => eDeriv s f x (axis (X d) j) i

/-- Chart data. `jac p` takes tangent vectors at `p` to coordinate columns. -/
structure Chart (d : ℕ) (P : Type) where
  dom : Set P
  box : Set (X d)
  coord : P → X d
  pt : X d → P
  jac : P → Mat d

namespace Chart

/-- Quality of a single chart. -/
structure Valid (c : Chart d P) (s : Set P) : Prop
    extends HomeoOn c.dom c.box c.coord c.pt where
  isOpen : RelOpen s c.dom
  thick : Thick c.box
  det : ∀ p ∈ c.dom, (c.jac p).det ≠ 0

/-- One-way compatibility from `c` to `b`. The local assertions are
written at a point of overlap; thus we can use all of `c.box`. -/
def Compat (c b : Chart d P) (k : ℕ∞) : Prop :=
  ∀ p ∈ c.dom, p ∈ b.dom →
    CNearAt (max 1 k) (b.coord ∘ c.pt) c.box (c.coord p) ∧
    eJac c.box (b.coord ∘ c.pt) (c.coord p) = (b.jac p).mm (c.jac p).inv

def sub (c : Chart d P) (s : Set P) : Chart d P :=
  { c with dom := c.dom ∩ s, box := c.box ∩ c.pt ⁻¹' s }

def euclid (s : Set (X d)) : Chart d (X d) :=
  ⟨s, s, id, id, fun _ => Mat.one d⟩

/-- Components of 2-covariant field in this chart. -/
def metric (c : Chart d P) (g : P → Mat d) (x : X d) : Mat d :=
  (g (c.pt x)).pull (c.jac (c.pt x)).inv

/-- Components of vector field. -/
def vec (c : Chart d P) (v : P → X d) (x : X d) : X d :=
  (c.jac (c.pt x)).mv (v (c.pt x))

/-- Components of covector field. -/
def cov (c : Chart d P) (u : P → X d) (x : X d) : X d :=
  (c.jac (c.pt x)).inv.tp.mv (u (c.pt x))

end Chart

/-- Manifold data. See `Atlas.Good` for the manifold conditions. -/
structure Atlas (d : ℕ) where
  Pt : Type
  [topo : TopologicalSpace Pt]
  [t2 : T2Space Pt]
  pts : Set Pt
  charts : Set (Chart d Pt)

attribute [instance] Atlas.topo Atlas.t2

instance : CoeSort (Atlas d) Type where coe := Atlas.Pt

namespace Atlas

variable (M : Atlas d) (N : Atlas e)

/-- Good at order `k`; always at least C¹. -/
structure Good (k : ℕ∞) : Prop where
  cover : ∀ p ∈ M.pts, ∃ c ∈ M.charts, p ∈ c.dom
  valid : ∀ ⦃c⦄, c ∈ M.charts → c.Valid M.pts
  compat : ∀ ⦃c⦄, c ∈ M.charts → ∀ ⦃b⦄, b ∈ M.charts → c.Compat b k

/-- A chosen chart around `p` (under `Good` and `p ∈ M.pts`). -/
def chart (p : M) : Chart d M :=
  letI : Nonempty (Chart d M) :=
    ⟨⟨∅, ∅, 0, fun _ => p, 0⟩⟩
  Classical.epsilon fun c => c ∈ M.charts ∧ p ∈ c.dom

/-- A compatible chart, not necessarily in `M.charts`. -/
structure IsChart (k : ℕ∞) (c : Chart d M) : Prop
    extends c.Valid M.pts where
  from_compat : ∀ ⦃b⦄, b ∈ M.charts → b.Compat c k
  to_compat : ∀ ⦃b⦄, b ∈ M.charts → c.Compat b k

/-- No boundary. -/
def Open : Prop := ∀ c ∈ M.charts, IsOpen c.box

/-- Euclidean subset (good if thick). -/
abbrev euclid (s : Set (X d)) : Atlas d where
  Pt := X d
  pts := s
  charts := {Chart.euclid s}

/-- Restrict to `M.pts ∩ s`, without changing the ambient type.
Preserves `Good` for thick restrictions. -/
abbrev sub (s : Set M) : Atlas d :=
  { M with pts := M.pts ∩ s, charts := (fun c => c.sub s) '' M.charts }

/-- Smoothness locally at `p` (intended at `p ∈ M.pts`). -/
def FuncAt (k : ℕ∞) (f : M → E) (p : M) : Prop :=
  ∀ ⦃c⦄, c ∈ M.charts → p ∈ c.dom →
    CNearAt k (f ∘ c.pt) c.box (c.coord p)

/-- Function of class `C^k` with values in a normed space. -/
def Func (k : ℕ∞) (f : M → E) : Prop :=
  ∀ p ∈ M.pts, M.FuncAt k f p

/-- Function differential (given `C¹`), applied to a tangent vector. -/
def deriv (f : M → E) (p : M) (v : X d) : E :=
  let c := M.chart p
  eDeriv c.box (f ∘ c.pt) (c.coord p) ((c.jac p).mv v)

/-- Differential of scalar as covector. -/
def grad (f : M → ℝ) (p : M) : X d :=
  fun i => M.deriv f p (axis (X d) i)

/-- Plot into the manifold. -/
structure Plot (k : ℕ∞) (f : E → M) (s : Set E) : Prop where
  maps : MapsTo f s M.pts
  cont : ContinuousOn f s
  reg : ∀ x ∈ s, ∀ ⦃c⦄, c ∈ M.charts → f x ∈ c.dom →
    CNearAt k (c.coord ∘ f) s x

/-- Plot differential; intended on thick domains. -/
def vel (s : Set E) (f : E → M) (x : E) (v : E) : X d :=
  let c := M.chart (f x)
  (c.jac (f x)).inv.mv (eDeriv s (c.coord ∘ f) x v)

/-- Tangent of a curve at a point of its domain, via `HasDerivWithinAt`
(no extension needed). -/
structure TangentAt (x : ℝ → M) (v : X d) (I : Set ℝ) (t : ℝ) : Prop where
  mem : ∀ᶠ u in 𝓝[I] t, x u ∈ M.pts
  cont : ContinuousWithinAt x I t
  deriv : ∀ ⦃c⦄, c ∈ M.charts → x t ∈ c.dom →
    HasDerivWithinAt (c.coord ∘ x) ((c.jac (x t)).mv v) I t

def Tangent (x : ℝ → M) (v : ℝ → X d) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, M.TangentAt x (v t) I t

/-- `C^k` map between manifolds. -/
structure Map (k : ℕ∞) (f : M → N) : Prop where
  maps : MapsTo f M.pts N.pts
  cont : ContinuousOn f M.pts
  reg : ∀ ⦃c⦄, c ∈ M.charts → ∀ p ∈ c.dom, ∀ ⦃b⦄, b ∈ N.charts → f p ∈ b.dom →
    CNearAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p)

/-- Differential (given `C¹`), in the possibly discontinuous frames (`X d` → `X e`). -/
def diff (f : M → N) (p : M) : Mat e d :=
  let c := M.chart p
  let b := N.chart (f p)
  ((b.jac (f p)).inv.mm
    (eJac c.box (b.coord ∘ f ∘ c.pt) (c.coord p))).mm (c.jac p)

/-- Embedding (intended for `k ≥ 1`), including immersion and topological embedding. -/
structure Embedding (k : ℕ∞) (f : M → N) : Prop extends M.Map N k f where
  inj : InjOn f M.pts
  tendsto_inv : ∀ (p : M), p ∈ M.pts → ∀ l : Filter M, M.pts ∈ l →
    Tendsto f l (𝓝 (f p)) → l ≤ 𝓝 p
  immersion : ∀ p ∈ M.pts, Function.Injective (M.diff N f p).mv

/-- Regularity of a 2-covariant field (symmetry, signature, etc., not implied). -/
def Metric (k : ℕ∞) (g : M → Mat d) : Prop :=
  ∀ c ∈ M.charts, CNear k (c.metric g) c.box

/-- Regularity of a vector field. -/
def Vector (k : ℕ∞) (v : M → X d) : Prop :=
  ∀ c ∈ M.charts, CNear k (c.vec v) c.box

/-- Regularity of a covector field. -/
def Covector (k : ℕ∞) (u : M → X d) : Prop :=
  ∀ c ∈ M.charts, CNear k (c.cov u) c.box

/-- Pullback of a 2-covariant field. -/
def pull (f : M → N) (g : N → Mat e) (p : M) : Mat d :=
  (g (f p)).pull (M.diff N f p)

end Atlas

/-- A sufficiently regular representative of a metric in a chart.
Convenient for curvature formulas at boundaries. -/
structure Chart.RepMetric (c : Chart d P) (k : ℕ∞) (g : P → Mat d)
    (G : X d → Mat d) : Prop where
  eq : EqOn G (c.metric g) c.box
  reg : COn k G c.box
  metric : ∀ x ∈ c.box, ∀ᶠ y in 𝓝 x, (G y).IsMetric

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
