module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityWeight

/-!
# Future conformal null boundaries and their comparison

Definitions for Theorem A, following V.R4. These concern the meaning of
"canonical" (Corollary "Canonicity of the endpoint").

A boundary is presented by a collar, so one doesn't need a conformal metric on the
whole spacetime. For the comparison we allow **any patch**, in particular no
maximality, global topology or compatibility with all of the physical spacetime is
required. For the distinguished ℐ we will in addition require Hausdorff attachment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

/-- A collar spacetime with defining function and identification of its interior
with part of the physical spacetime. -/
structure NullBoundary (S : ST) where
  collar : ST
  Ω : collar → ℝ
  place : collar → S

namespace NullBoundary

variable {S : ST} (B : NullBoundary S)

def edge : Set B.collar := {p ∈ B.collar.pts | B.Ω p = 0}
def inner : Set B.collar := {p ∈ B.collar.pts | 0 < B.Ω p}
def normal (p : B.collar) : X 4 := (B.collar.g p).inv.mv (B.collar.grad B.Ω p)

/-- Basic collar requirements: C³ charts, C² defining function,
C^k conformal metric and future null boundary. -/
structure Basic (k : ℕ∞) : Prop where
  regular : B.collar.Regular k
  atlas : B.collar.Good 3
  function : B.collar.Func 2 B.Ω
  nonneg : ∀ p ∈ B.collar.pts, 0 ≤ B.Ω p
  shape : ∀ c ∈ B.collar.charts, ∀ x ∈ c.box,
    ∃ w, CAt 2 w x ∧ w =ᶠ[𝓝[c.box] x] B.Ω ∘ c.pt ∧
      ∀ᶠ y in 𝓝 x, (y ∈ c.box ↔ 0 ≤ w y)
  embedding : (B.collar.sub B.inner).Embedding S.toAtlas 3 B.place
  future : (B.collar.sub B.inner).PreservesFuture S B.place
  conformal : ∀ p ∈ B.inner, B.collar.g p =
    B.Ω p ^ 2 • (B.collar.sub B.inner).pull S.toAtlas B.place S.g p
  null : ∀ p ∈ B.edge, B.collar.Lightlike p (B.normal p)

/-- C³ chart transitions and C¹ conformal metric in divergence-free normalization. -/
structure Valid : Prop extends B.Basic 1 where
  normalization : ∀ p ∈ B.edge, B.collar.box B.Ω p = 0

/-- A piece of one collar chart with local representatives `o` (defining function)
and `h` (conformal metric), extended across the edge (C² and continuous resp.).
`√o Γ` is locally bounded on the interior side. -/
structure Patch where
  c : Chart 4 B.collar
  hc : c ∈ B.collar.charts
  D : Set (X 4)
  op : IsOpen D
  h : X 4 → Mat 4
  o : X 4 → ℝ
  metric : ∀ x ∈ D, MetricAt 0 h x
  bound : ∀ x ∈ D, Global.HalfBound h o x
  sm : ∀ x ∈ D, CAt 2 o x
  shape : ∀ x ∈ D, x ∈ c.box ↔ 0 ≤ o x
  heq : ∀ x ∈ D, x ∈ c.box → h x = c.metric B.collar.g x
  oeq : ∀ x ∈ D, x ∈ c.box → o x = B.Ω (c.pt x)

/-- A C¹ extension of the *trace* of the metric in edge coordinates, with
the gradient of `o` transporting the screen metric. Indeed on edge-tangent
vectors twice this Hessian is the (intrinsic) Lie derivative of the induced
metric along the generator. -/
structure Shadow (edge : Set (X 4)) (h : X 4 → Mat 4) (o : X 4 → ℝ) where
  g : X 4 → Mat 4
  metric : ∀ x ∈ edge, MetricAt 1 g x
  agrees : EqOn g h edge
  transported : ∀ x ∈ edge, ∀ v, fderiv ℝ o x v = 0 → (hess g o x).bil v v = 0

/-- Competitor as in Series II §2.5. -/
structure Competes : Prop extends B.Basic 0 where
  cover : ∀ p ∈ B.edge, ∃ W : B.Patch,
    Nonempty (Shadow {x ∈ W.D | W.o x = 0} W.h W.o) ∧
    ∃ x ∈ W.D, W.o x = 0 ∧ W.c.pt x = p

/-- Attaching to S is Hausdorff: even an edge point and an arbitrary point in S
can be separated. Within each side Hausdorffness is already part of `ST`.
Identification of the interior maps to an open set by the inverse function theorem. -/
def Separated : Prop :=
  ∀ p ∈ B.edge, ∀ x ∈ S.pts,
    ∃ U ∈ 𝓝[B.collar.pts] p, ∃ V ∈ 𝓝[S.pts] x, Disjoint (B.place '' (U ∩ B.inner)) V

/-- Local Hölder-half bounds on first derivatives of conformal metric. -/
def Holder : Prop :=
  ∀ c ∈ B.collar.charts, ∀ x ∈ c.box,
    ∃ C, ∃ U ∈ 𝓝[c.box] x, ∀ y ∈ U, ∀ z ∈ U,
      ‖eDeriv c.box (c.metric B.collar.g) y - eDeriv c.box (c.metric B.collar.g) z‖ ≤
        C * Real.sqrt ‖y - z‖

/-- A generator with parameter normalized by the normal field. -/
def Generator (x : ℝ → B.collar) (I : Set ℝ) : Prop :=
  MapsTo x I B.edge ∧ B.collar.Tangent x (B.normal ∘ x) I

/-- There is a C¹ identification, up to the boundary, of the alternative collar C
near its edge with an open subset of the distinguished B, extending the physical
identification. The generator parameters differ only by positive affine changes:
the images of integral curves of C's normal are integral curves of B's normal up to
a constant positive reparametrization on each curve.

This holds for rough competitors (`Competes`). And these include the C¹
competitors in divergence-free normalization (`Valid`); for those we also have
vanishing Hessian on C's edge, so the parameters are affine. -/
structure Canonical : Prop where
  includes : ∀ C : NullBoundary S, C.Valid →
    C.Competes ∧ ∀ x ∈ C.edge, C.collar.hess C.Ω x = 0
  comparison : ∀ C : NullBoundary S, C.Competes →
    ∃ U, RelOpen C.collar.pts U ∧ C.edge ⊆ U ∧
    ∃ F : C.collar → B.collar, (C.collar.sub U).Embedding B.collar.toAtlas 1 F ∧
      RelOpen B.collar.pts (F '' U) ∧
      MapsTo F C.edge B.edge ∧ MapsTo F (U ∩ C.inner) B.inner ∧
      EqOn (B.place ∘ F) C.place (U ∩ C.inner) ∧
      ∀ x (I : Set ℝ), I.OrdConnected → C.Generator x I →
        ∃ b : ℝ, 0 < b ∧ B.collar.Tangent (F ∘ x) (fun t => b • B.normal (F (x t))) I

end NullBoundary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
