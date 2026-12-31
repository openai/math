module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase

/-!
# Building blocks for wall developments

We will build compact pieces incrementally, retaining open margins and
pasting at seams with local temporal separation.
Cf. ADd3, ADj2.2–2.3, ADl.

Pieces do not need a specified outflow boundary or global product structure.
Our past condition `down` is pointwise: at each point except the
entry the piece must contain all short causal predecessors.
On composing, an upper piece can for instance have a narrower entry, leaving
an unused part of the previous spacelike top or a step in an artificial
outflow boundary.

Convention: orientation forward for the construction, including for
pieces used in reverse time.

These are the static definitions used for communicating the pieces and
ports. See other files in this directory for the operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Matrix Topology

namespace Wall

variable {M N : Mfd 4} (W : Wall M)

/-- Solution with margin. -/
def Around (k : ℕ∞ω) (K : Set M) : Prop :=
  ∃ U, W.Local k U ∧ K ⊆ U

/-- A copy of K, with margin, in another solution.
Use with K compact. In particular, to paste we will use a copy
of a common spacelike seam in the two pieces. -/
def Copy (X : Wall N) (k : ℕ∞ω) (K : Set M) (f : M → N) : Prop :=
  ∃ U V, W.Local k U ∧ X.Local k V ∧ K ⊆ U ∧ W.Emb X k U V f

/-- All short causal predecessors of x (in compactified spacetime) lie in K. -/
def Down (K : Set M) (x : M) : Prop :=
  ∃ U ∈ 𝓝[{y | 0 ≤ W.Ω y}] x, ∀ y, W.h.Causal U y x → y ∈ K

/-- A compact spacelike slice or partial slice in W, with no specific
requirements on how it meets the wall. -/
structure Section (k : ℕ∞ω) (B : Set (V 3)) (σ : V 3 → M) : Prop where
  compact : IsCompact B
  around : W.Around k (σ '' B)
  cd : CdNear (flat 3) M k σ B
  spacelike : ∀ x ∈ B, (W.h.first (flat 3) σ x).PosDef
  injOn : InjOn σ B

/-- A slice spanning a disk is wall-to-wall if its edge maps to the
conformal boundary. -/
def ToFace (σ : V 3 → M) : Prop :=
  ∀ x : sph 2, W.Ω (σ x.1) = 0

/-- Local clock vanishing on a spacelike surface. -/
def Clock (σ : V 3 → M) (x : V 3) (t : M → ℝ) : Prop :=
  W.h.TemporalAt t (σ x) ∧ ∀ᶠ y in 𝓝 x, t (σ y) = 0

end Wall

/-- A port is a compact spacelike seam in a model (single chart)
with a given temporal clock vanishing on the seam. -/
structure Port where
  W : Wall (flat 4)
  S : Set (V 4)
  t : V 4 → ℝ

structure Port.Ok (D : Port) (k : ℕ∞ω) : Prop where
  around : D.W.Around k D.S
  compact : IsCompact D.S
  temporal : D.W.h.TemporalOn D.t D.S
  zero : ∀ x ∈ D.S, D.t x = 0

/-- A piece consists of a compact part K of a solution and a designated entry E.
The entry need not be spacelike (we impose spacelikeness only when needed). -/
structure Piece where
  M : Mfd 4
  W : Wall M
  K : Set M
  E : Set M

namespace Piece

variable (P : Piece)

structure Ok (k : ℕ∞ω) : Prop where
  low : 30 ≤ k
  around : P.W.Around k P.K
  compact : IsCompact P.K
  temporal : ∃ t, P.W.h.TemporalOn t P.K
  entry : P.E ⊆ P.K
  compact_entry : IsCompact P.E
  down : ∀ x ∈ P.K \ P.E, P.W.Down P.K x

/-- A port at top. Can be used to continue with any piece having the
port at bottom. -/
structure Top (k : ℕ∞ω) (D : Port) (f : V 4 → P.M) : Prop where
  ok : D.Ok k
  copy : D.W.Copy P.W k D.S f
  maps : MapsTo f D.S (P.K \ P.E)
  below : ∀ x ∈ D.S, ∀ᶠ y in 𝓝 x, f y ∈ P.K → D.t y ≤ 0

/-- Port at bottom. -/
structure Bottom (k : ℕ∞ω) (D : Port) (f : V 4 → P.M) : Prop where
  ok : D.Ok k
  copy : D.W.Copy P.W k D.S f
  entry : f '' D.S = P.E
  above : ∀ x ∈ D.S, ∀ᶠ y in 𝓝 x, f y ∈ P.K → 0 ≤ D.t y ∧ (D.t y = 0 → y ∈ D.S)

/-- An alternative description of the bottom without the full margin. -/
structure Foot (k : ℕ∞ω) (B : Set (V 3)) (σ : V 3 → P.M) : Prop
    extends P.W.Section k B σ where
  entry : σ '' B = P.E
  above : ∀ x ∈ B, ∃ t, P.W.Clock σ x t ∧
    ∀ᶠ y in 𝓝 (σ x), y ∈ P.K → 0 ≤ t y ∧ (t y = 0 → y ∈ P.E)

/-- Standard paste output: R is obtained from P (with port D at top by f)
and Q (port D at bottom by g). Copies `a` and `b` agree at the seam as
germs in the ambient manifolds; this will ease transfer of labels.
Any bottom of P or top of Q then gives a bottom or top of R. -/
structure Paste (Q R : Piece) (k : ℕ∞ω) (D : Port)
    (f : V 4 → P.M) (g : V 4 → Q.M) (a : P.M → R.M) (b : Q.M → R.M) : Prop where
  ok_left : P.Ok k
  ok_right : Q.Ok k
  top : P.Top k D f
  bottom : Q.Bottom k D g
  ok : R.Ok k
  left : P.W.Copy R.W k P.K a
  right : Q.W.Copy R.W k Q.K b
  germ : ∀ x ∈ D.S, a ∘ f =ᶠ[𝓝 x] b ∘ g
  inter : a '' P.K ∩ b '' Q.K = b '' Q.E
  core : R.K = a '' P.K ∪ b '' Q.K
  entry : R.E = a '' P.E

end Piece

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
