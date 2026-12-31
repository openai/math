module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# The marked reflecting problem

Conventions of "Smooth branching and radiation at the anti-de Sitter boundary" and ADf3.
Also ADS ("The reflecting problem") and ABV ("The greatest reflecting development...").

* Cylinder and ball models
* `Wall`: conformal manifold with marked timelike boundary
* Developments and the greatest development (`Wall.MG`)
* Admissible initial data, topology by compactified spacetime jets

We use `Mfd`, `Lor` on subsets of ambient manifolds (cf. `Lor.Base`). Smoothness up
to wall means smooth through the wall, i.e. defined also on the other side with
no equations required there. This is just a convention for representing manifolds
with boundary; spacetimes are understood up to isomorphism. All manifolds are
Hausdorff, second countable and small. Causal concepts, unless specified as physical,
are in the conformal manifold including boundary.

The AdS radius is 1. To use different units locally one can just adjust the conformal
factor, i.e. write `Ω = λ * z`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Matrix Topology

/-! ## Model

Compactified AdS: use global stereographic coordinates on the spatial ball.
See `sph.factor`, `sph.stereo true`.
-/

/-- Closed ball. -/
def disk : Set (V 3) := {x | x ⬝ᵥ x ≤ 1}

/-- Background defining function, cos of the geodesic radius on the hemisphere. -/
def defZ (p : V 4) : ℝ := sph.factor (sp p) - 1

/-- Closed model region (physical interior plus wall). -/
def tube : Set (V 4) := sp ⁻¹' disk

/-- Initial slice. -/
def sheet : Set (V 4) := tx 0 '' disk

/-- Background compact metric. -/
def bg (p : V 4) : Mat 4 4 :=
  Matrix.diagonal fun i => if i = 0 then -1 else sph.factor (sp p) ^ 2

/-- Marked wall cylinder. -/
abbrev cyl : Mfd 3 := line ×ᵐ sph 2

def cylMap (q : cyl) : V 4 := tx q.1 q.2.1

/-- Cylinder metric −dt² + round on the 2-sphere. -/
def cylMetric : cyl → Mat 3 3 :=
  cyl.pullback (flat 4) cylMap bg

/-- Relative openness, with inclusion. -/
structure RelOpen {X : Type*} [TopologicalSpace X] (U V : Set X) : Prop where
  subset : U ⊆ V
  mem : ∀ x ∈ U, U ∈ 𝓝[V] x

/-- Smoothness on an ambient neighborhood. -/
def CdNear {i j : ℕ} (M : Mfd i) (N : Mfd j) (k : ℕ∞ω) (f : M → N) (U : Set M) : Prop :=
  ∃ O, IsOpen O ∧ U ⊆ O ∧ CdOn M N k f O

/-! ## Marked Dirichlet wall -/

/-- Fields for a conformal spacetime; validity in `Wall.Local`, `Wall.Good`. -/
structure Wall (M : Mfd 4) where
  h : Lor M
  Ω : M → ℝ
  mark : M → cyl

namespace Wall

variable {M N : Mfd 4} (W : Wall M)

/-- Physical metric on Ω>0, extended elsewhere preserving the cone.
Matches `Glue.Tab.g`. -/
def g : Lor M := ⟨fun x => (W.h.cone x).scale (if 0 < W.Ω x then (W.Ω x ^ 2)⁻¹ else 1)⟩

def face (U : Set M) : Set M := {x ∈ U | W.Ω x = 0}

/-- Domain on the cylinder. -/
def dom (U : Set M) : Set cyl := W.mark '' W.face U

/-- Inverse marking (used when injective). -/
def param [Nonempty M] (U : Set M) : cyl → M :=
  Function.invFunOn W.mark (W.face U)

/-- Relative openness in the compactified manifold. -/
abbrev Open (U : Set M) : Prop := RelOpen U {x | 0 ≤ W.Ω x}

/-- Regular conformal metric with defining function. -/
structure Basic (k : ℕ∞ω) (U : Set M) : Prop where
  low : 2 ≤ k
  high : k ≤ ∞
  isOpen : W.Open U
  regularNear : ∃ O, U ⊆ O ∧ W.h.Regular k O
  cdNear : CdNear M line k W.Ω U
  transverse : ∀ x ∈ W.face U, jac M line W.Ω x ≠ 0

/-- A local parametrization of the wall respects the marking and the oriented
conformal structure. -/
structure IsParam (k : ℕ∞ω) (U : Set M) (D : Set cyl) (f : cyl → M) : Prop where
  isOpen : IsOpen D
  maps : MapsTo f D (W.face U)
  mark : ∀ q ∈ D, W.mark (f q) = q
  cd : CdOn cyl M k f D
  conformal : ∀ q ∈ D, ∃ a : ℝ, 0 < a ∧ W.h.first cyl f q = a • cylMetric q
  time : ∀ q ∈ D, W.h.time (f q) (jac cyl M f q *ᵥ Pi.single 0 1)

/-- Dirichlet condition with local marking (no field equation). -/
structure Dirichlet (k : ℕ∞ω) (U : Set M) : Prop extends W.Basic k U where
  param_exists : ∀ x ∈ W.face U, ∃ D f, W.IsParam k U D f ∧ x ∈ f '' D

/-- Reflecting spacetime with local marking. -/
structure Local (k : ℕ∞ω) (U : Set M) : Prop extends W.Dirichlet k U where
  einstein : W.g.Einstein (-3) k (interior U)

/-- Reflecting spacetime with marking. Connectedness specified separately. -/
structure Good (k : ℕ∞ω) (U : Set M) : Prop extends W.Local k U where
  injOn : InjOn W.mark (W.face U)

/-- Marked local isometry. -/
structure Imm (X : Wall N) (k : ℕ∞ω) (U : Set M) (V : Set N) (f : M → N) : Prop where
  cdNear : CdNear M N (k + 1) f U
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0
  phys : W.g.LocalIso X.g k (interior U) (interior V) f
  face : MapsTo f (W.face U) (X.face V)
  mark : EqOn (X.mark ∘ f) W.mark (W.face U)

/-- Isometric embedding (physical isometry, extends diffeomorphically and
respects wall marking). -/
structure Emb (X : Wall N) (k : ℕ∞ω) (U : Set M) (V : Set N) (f : M → N) : Prop
    extends W.Imm X k U V f where
  injOn : InjOn f U

end Wall

/-! ## Initial data and development -/

/-- Physical induced metric and second form on the interior of the unit ball.
Use functions everywhere but set to zero elsewhere. Admissibility imposes the
constraint and compatibility conditions via formal solution jets; see
`IData.Admissible`. Use a fixed initial parametrization, in particular fixing the
cut marking at t = 0 (`Wall.Slice.mark`). -/
@[ext]
structure IData where
  h : V 3 → Mat 3 3
  k : V 3 → Mat 3 3

namespace Wall
variable {M : Mfd 4} (W : Wall M)

def data (σ : V 3 → M) : IData where
  h := (interior disk).indicator (W.g.first (flat 3) σ)
  k := (interior disk).indicator (W.g.dataK (flat 3) σ)

/-- Initial slice in a smooth spacetime.
The transverse condition at the wall follows from spacelikeness. -/
structure Slice (U : Set M) (σ : V 3 → M) : Prop where
  cdNear : CdNear (flat 3) M ∞ σ disk
  spacelike : ∀ x ∈ disk, (W.h.first (flat 3) σ x).PosDef
  maps : MapsTo σ disk U
  boundary : ∀ x : sph 2, σ x.1 ∈ W.face U
  mark : ∀ x : sph 2, W.mark (σ x.1) = (0, x)
  injOn : InjOn σ disk

/-- Smooth reflecting Cauchy development with marking. -/
structure Dev (U : Set M) (σ : V 3 → M) : Prop extends W.Good ∞ U where
  slice : W.Slice U σ
  cauchy : W.h.Cauchy U (σ '' disk)

/-- Greatest reflecting Cauchy development. -/
structure MG (U : Set M) (σ : V 3 → M) : Prop extends W.Dev U σ where
  terminal {M' : Mfd 4} {W' : Wall M'} {U' : Set M'} {σ' : V 3 → M'} :
    W'.Dev U' σ' → W'.data σ' = W.data σ →
    ∃ f, W'.Emb W ∞ U' U f ∧ EqOn (f ∘ σ') σ disk

end Wall

/-! ## Compactified jets -/

/-- Chart components of compact metric in regular coordinates respecting
the marking. We will use these near initial slice and in longer slabs. -/
abbrev Rep := V 4 → Mat 4 4

namespace Rep
variable (a : Rep)

def wall : Wall (flat 4) where
  h := Lor.ofSlice a
  Ω := defZ
  mark := Function.invFun cylMap

def data : IData := a.wall.data (tx 0)

open scoped Matrix.Norms.Elementwise

/-- Size of initial spacetime jets through order j. Used for differences. -/
def size (j : ℕ) : ℝ := ⨆ p ∈ sheet, jnorm j a p

/-- Initial Cʲ jet size relative to empty AdS (`ε_j` in the paper).
In fixed regular coordinates, equivalent max norms at each order are immaterial. -/
def eps (j : ℕ) : ℝ := size (a - bg) j

/-- The bottom is spacelike and the chart uses timelike threading. -/
structure Adapted : Prop where
  spacelike : ∀ x ∈ disk, (a.wall.h.first (flat 3) (tx 0) x).PosDef
  time : ∀ p ∈ sheet, a.wall.h.time p (tx 1 0)

/-- Compatible formal solution to all orders at the initial slice.
We represent formal jets by smooth functions. Marked Dirichlet data on
the wall can be imposed on the representative itself.
We use the physical Einstein equation for testing vanishing of the
defect; equivalently multiply by suitable powers of the defining function
to get a smooth defect and include the edge (then vanishing at the
edge follows by continuity). -/
structure Compatible : Prop extends a.Adapted where
  regular : ∃ U, sheet ⊆ U ∧ a.wall.Dirichlet ∞ U
  formal : ∀ x ∈ interior disk, ∀ j : ℕ,
    iteratedFDeriv ℝ j ((flat 4).ricci a.wall.g.mat + (3:ℝ) • a.wall.g.mat) (tx 0 x) = 0

/-- Actual regular solution germ in these coordinates. -/
structure Germ : Prop extends a.Adapted where
  solution : ∃ U, sheet ⊆ U ∧ a.wall.Good ∞ U

end Rep

/-- Compatible data for the marked reflecting problem. This definition via
spacetime jets includes the slice constraints as part of the formal solution. -/
def IData.Admissible (d : IData) : Prop :=
  ∃ a : Rep, a.Compatible ∧ a.data = d

/-- Smooth topology on admissible data. This is the spacetime-jet description in
ADf3 (compactified jets in gauges respecting the marking, using actual regular
germs from local theory). Fixed initial parametrization; no quotient by
diffeomorphisms of the initial slice. -/
structure IData.Open (O : Set IData) : Prop where
  admissible : ∀ d ∈ O, d.Admissible
  jet : ∀ a : Rep, a.Germ → a.data ∈ O → ∃ j : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ b : Rep, b.Germ → Rep.size (b - a) j < ε → b.data ∈ O

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
