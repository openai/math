module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Test

/-!
# A marking-based alignment test

The test selects hot points in any mission; here it fits between
two target sets in a workspace seed. The construction follows
finitely many control paths through the gate (see
`AlignmentProof`).

The plan is set out in two consecutive sets of coordinates, middle
and far. The middle runs forward from the marking at level zero to a
gate at level one. We use the spatial labels in the anchor there.
In the far coordinates we go **down** from the gate, where the
spatial labels still agree. In these far coordinates is an open route
(everywhere beyond the gate) including an inner half-neighborhood at
the anchored gate. Inside the route is a compact core with an open
halo. Every core component is accessible inside the route from the
anchored gate.

The hypotheses concern sequences of realizations, in which we need
the route and reliable geometry only in the sense of eventual
availability and convergence on compact pieces. `API.test` returns a
test **independent of the sequence**, with these properties:

* Its hot region eventually covers all the core markings (far-chart core images).
* It eventually tests hot only in the chronological future of the halo markings;
  for this upper bound even some compact subset of the halo works.

For the use in the seed, a separate argument ensures these halo
markings already lie in a strict black region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Alignment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

/-- Everything here can be chosen at the limiting reference geometry. -/
structure Plan where
  gate : ℝ
  anchor : Set (V 3)
  route : Set (V 4)
  core : Set (V 4)
  halo : Set (V 4)
  mid : V 4 → Mat 4 4
  far : V 4 → Mat 4 4

def middle : Set (V 4) := {x | x 0 ∈ Icc 0 1}

def Clear (m : V 4 → Mat 4 4) (x : V 4) : Prop :=
  Sliced (m x) ∧ ContDiffAt ℝ 2 m x

namespace Plan
variable (p : Plan)

/-- Middle coordinates on the vertical columns. -/
def shaft := middle ∩ sp ⁻¹' p.anchor

def gatePoints := (tx p.gate) '' p.anchor
def way := p.route ∪ p.gatePoints

structure Good : Prop where
  anchor : IsOpen p.anchor
  route : IsOpen p.route
  beyond : ∀ x ∈ p.route, x 0 < p.gate
  inward : ∀ x ∈ p.gatePoints, ∀ᶠ y in 𝓝 x, y 0 < p.gate → y ∈ p.route
  compact : IsCompact p.core
  cover : p.core ⊆ p.halo
  halo : IsOpen p.halo
  within : p.halo ⊆ p.route
  path : ∀ x ∈ p.core, (closure (connectedComponentIn p.route x) ∩ p.gatePoints).Nonempty
  mid : ∀ x ∈ p.shaft, ∀ᶠ y in 𝓝 x, Clear p.mid y
  far : ∀ x ∈ p.way, ∀ᶠ y in 𝓝 x, Clear p.far y

end Plan

def lor (rev : Bool) (m : V 4 → Mat 4 4) : Lor (flat 4) :=
  if rev then (Lor.ofSlice m).reverse else Lor.ofSlice m

/-- Chart germs along compact subsets of a set S in the coordinates;
the convergence can be one-sided (no uniform overlap across the gate). -/
def Reads (a : V 4 → Mat 4 4) (S : Set (V 4)) (rev : Bool)
    (X : ℕ → Mission) (f : ∀ i, V 4 → (X i).M) : Prop :=
  ∃ b : ℕ → V 4 → Mat 4 4, ∀ x ∈ S,
    Tendsto (fun q => b q.1 q.2) (atTop ×ˢ 𝓝[S] x) (𝓝 (a x)) ∧
    Tendsto (fun q => fderiv ℝ (b q.1) q.2) (atTop ×ˢ 𝓝[S] x) (𝓝 (fderiv ℝ a x)) ∧
    ∀ᶠ q in atTop ×ˢ 𝓝[S] x,
      Clear (b q.1) q.2 ∧
      ∃ U : Set (V 4), q.2 ∈ U ∧
        (lor rev (b q.1)).LocalIso (X q.1).g 1 U (X q.1).U (f q.1)

structure Travels (p : Plan) (X : ℕ → Mission)
    (m f : ∀ i, V 4 → (X i).M) : Prop where
  valid : ∀ᶠ i in atTop, (X i).Valid
  mid : Reads p.mid p.shaft false X m
  far : Reads p.far p.way true X f
  gate : ∀ z ∈ p.anchor, ∀ᶠ q in atTop ×ˢ 𝓝 z, m q.1 (tx 1 q.2) = f q.1 (tx p.gate q.2)
  mark : ∀ z ∈ p.anchor, ∀ᶠ q in atTop ×ˢ 𝓝 z, m q.1 (tx 0 q.2) = (X q.1).σ q.2

class API : Prop where
  test (p : Plan) (hp : p.Good) :
    ∃ (T : Test) (C : Set (V 4)), IsCompact C ∧ C ⊆ p.halo ∧
      ∀ {X : ℕ → Mission} {m f : ∀ i, V 4 → (X i).M}, Travels p X m f →
        ∀ᶠ i in atTop,
          f i '' p.core ⊆ T.hot (X i) ∧
          ∀ x ∈ T.hot (X i), ∃ y ∈ C, (X i).g.Chron (X i).U (f i y) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Alignment
