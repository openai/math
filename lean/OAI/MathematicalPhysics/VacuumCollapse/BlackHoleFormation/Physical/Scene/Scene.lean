module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangent

/-!
# The auxiliary spacetime

Shared language for the early-late join, the chase, and the passage to MG.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix
open SmoothBranching

/-- Auxiliary spacetime with attached future null infinity, before deletion.
Not a development: may include portions *beyond* the Cauchy horizon, and
need not be vacuum there. The physical and unphysical metrics are `g` and `h`.
The early `E` and late `L` include their seam `G`, all omitting any exit wall;
`E0` is the pre (retained) part of `E`.

`γ`: two emitters, on intervals (`a`, 0), true timelike and false null. -/
structure Scene where
  N : Mfd 4
  h : Lor N
  g : Lor N
  Ω : N → ℝ
  E : Set N
  L : Set N
  E0 : Set N
  γ : Bool → ℝ → Tangent N
  a : Bool → ℝ

namespace Scene
variable (S : Scene)

def A := S.E ∪ S.L
def G := S.E ∩ S.L
def cap := S.G \ S.E0
def W := {x | 0 < S.Ω x}
def scri := S.A \ S.W

def normal (x : S.N) : V 4 := (S.h.mat x)⁻¹ *ᵥ jac S.N line S.Ω x 0

def I (d : Bool) := Ioo (S.a d) 0
def emit (d : Bool) (t : ℝ) : S.N := (S.γ d t).base

/-- Geometry and regularity up to Scri. -/
structure Geometry : Prop where
  atlas : Reg S.N 3
  nbd : ∃ U, S.A ⊆ U ∧ S.h.Regular 1 U
  cd : ∀ x ∈ S.A, CdAt S.N line 2 S.Ω x
  side : ∀ x ∈ S.A, ∀ᶠ y in 𝓝 x, y ∈ S.A ↔ 0 ≤ S.Ω y
  conformal : ∀ x ∈ S.A ∩ S.W, S.h.mat x = S.Ω x ^ 2 • S.g.mat x
  same : S.h.SameCones S.g
  regular : S.g.Regular 40 (S.A ∩ S.W)
  regular_h : S.h.Regular 2 (S.A ∩ S.W)
  light : ∀ x ∈ S.scri, S.h.causal x (S.normal x) ∧
    bil (S.h.mat x) (S.normal x) (S.normal x) = 0 ∧ S.normal x ≠ 0

structure Shape : Prop extends S.Geometry where
  closedE : closure S.E ∩ S.A ⊆ S.E
  closedL : closure S.L ∩ S.A ⊆ S.L
  pastE : S.h.PastSet S.A S.E
  futureL : S.h.reverse.PastSet S.A S.L
  acausalG : S.h.Acausal S.A S.G
  subE0 : S.E0 ⊆ S.E
  pastE0 : S.h.PastSet S.E S.E0
  nhdsE0 : ∀ x ∈ S.E0, S.E0 ∈ 𝓝[S.E] x
  a_neg : ∀ d, S.a d < 0
  emit_mem : ∀ d, MapsTo (S.emit d) (S.I d) ((S.E0 \ S.L) ∩ S.W)

end Scene

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
