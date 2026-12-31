module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs

/-!
# Lorentzian regions

`Lor M` stores a field of (metric + time-orientation) data on a four-manifold.
As with vector fields in this library, the components are in the preferred chart
at the point. `g.GoodOn U` gives a continuous time-oriented Lorentz metric on U;
`g.Regular k U` gives a C^k one.

Throughout, fields/maps may have a region of validity smaller than the whole type;
we work with subsets of ambient manifolds, e.g., for collars, chart neighborhoods
and spacetimes presented as open submanifolds.
This also allows talking about causal curves staying in arbitrary sets.

`Region` packages the three pieces (M, g and U) where convenient.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

/-- A field of oriented Lorentz metric data. Validity asserted separately. -/
structure Lor (M : Mfd 4) where
  cone : M → Cone 4

namespace Lor
variable {M N : Mfd 4} (g : Lor M)

/-- Metric matrix in the preferred chart. -/
abbrev mat (x : M) : Mat 4 4 := (g.cone x).g

/-- Future timelike. -/
abbrev time (x : M) (v : V 4) := (g.cone x).time v

/-- Future causal; permits zero. -/
abbrev causal (x : M) (v : V 4) := (g.cone x).causal v

def reverse : Lor M :=
  ⟨fun x => (g.cone x).reverse⟩

def pullback (N : Mfd 4) (f : N → M) : Lor N :=
  ⟨fun x => (g.cone (f x)).pull (jac N M f x)⟩

def ofSlice (a : V 4 → Mat 4 4) : Lor (flat 4) :=
  ⟨fun x => Cone.ofSlice (a x)⟩

def inChart (e : OpenPartialHomeomorph M (V 4)) : Lor (flat 4) :=
  g.pullback (flat 4) e.symm

/-- Continuous, time-oriented Lorentz metric on U (relative continuity). -/
structure GoodOn (U : Set M) : Prop where
  good : ∀ x ∈ U, (g.cone x).Good
  cont : ∀ x ∈ U, ∀ p : M, x ∈ (M.chart p).source →
    ContinuousWithinAt (fun y => (g.inChart (M.chart p)).cone (M.chart p y)) U x

/-- C^k, time-oriented Lorentz metric on open U, on an atlas C^(k+1) there.
We also require C² atlas on the whole ambient manifold to form its tangent bundle. -/
structure Regular (k : ℕ∞ω) (U : Set M) : Prop extends g.GoodOn U where
  isOpen : IsOpen U
  reg₂ : Reg M 2
  reg : CdOn M M (k + 1) id U
  smooth : ∀ x ∈ U, ∀ p : M, x ∈ (M.chart p).source →
    ContDiffAt ℝ k (fun z : V 4 => (g.inChart (M.chart p)).mat z) (M.chart p x)

/-- Time-oriented local isometry, at metric order k (map order k+1). -/
structure LocalIso (h : Lor N) (k : ℕ∞ω) (U : Set M) (W : Set N) (f : M → N) : Prop where
  isOpen : IsOpen U
  mapsTo : MapsTo f U W
  cd : CdOn M N (k + 1) f U
  cone : ∀ x ∈ U, (h.cone (f x)).pull (jac M N f x) = g.cone x
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0

/-- Time-oriented isometric embedding onto an open subset. Openness follows
by the inverse function theorem. -/
structure IsoEmb (h : Lor N) (k : ℕ∞ω) (U : Set M) (W : Set N) (f : M → N) : Prop
    extends g.LocalIso h k U W f where
  injOn : InjOn f U

/-- Convergence of cones as both metric and point vary. -/
structure ConeLimit {ι : Type*} (l : Filter ι) (G : ι → Lor M)
    (X : ι → M) (x : M) : Prop where
  good : (g.cone x).Good
  eventually_good : ∀ᶠ i in l, ((G i).cone (X i)).Good
  base : Tendsto X l (𝓝 x)
  chart : ∀ p : M, x ∈ (M.chart p).source →
    Tendsto (fun i => ((G i).inChart (M.chart p)).cone (M.chart p (X i))) l
      (𝓝 ((g.inChart (M.chart p)).cone (M.chart p x)))

end Lor

/-- A bundled region. The events of interest are those in U. -/
structure Region where
  M : Mfd 4
  g : Lor M
  U : Set M

namespace Region
variable (X Y : Region)

abbrev Regular (k : ℕ∞ω) : Prop := X.g.Regular k X.U

abbrev LocalIso (k : ℕ∞ω) (f : X.M → Y.M) : Prop := X.g.LocalIso Y.g k X.U Y.U f

abbrev IsoEmb (k : ℕ∞ω) (f : X.M → Y.M) : Prop := X.g.IsoEmb Y.g k X.U Y.U f

end Region

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
