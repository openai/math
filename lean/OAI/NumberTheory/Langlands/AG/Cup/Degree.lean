module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.Langlands.AG.Cup.Stage
public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.ProjLine.Basic

/-!
# Base degree functional

For a charted space `O` with groupoid `G`, and integer `d`, we consider
a mass functional for étale cycles in dimension `d` on stable closed
subspaces of dimension ≤ `d`.

`Degree.Valid` says that the functional has suitable compatibility with
pencils: it does not tell apart two fiber cuts on cycles of dimension
`d+1` in the product of `O` with the perfected projective line.

-/

@[expose] public section

open CategoryTheory

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y : Space k} {G : GD O} {H : GD X} {I : GD Y} {f : X ⟶ O}
variable {d m n : ℤ}

/-- Small closed subspace (on which base mass is defined). -/
structure Thin (G : GD O) (d : ℤ) (f : X ⟶ O) : Prop where
  charted : Charted X
  dim : DimLE X d
  closed : ClosedImm f
  stable : G.Stable (Set.range (ptMap f))

/-- Raw mass assignment; use with `Thin`. -/
structure Degree (G : GD O) (d : ℤ) where
  mass {X : Space k} (f : X ⟶ O) : ECy X d →ₗ[ℚ] ℝ

namespace Degree

/-- Subspace representing a fiber, also thin in O. -/
structure Fiber (G : GD O) (d : ℤ) (f : X ⟶ O) {L : QC X} (s : L.Sec)
    (j : Y ⟶ X) : Prop where
  closed : ClosedImm j
  range : Set.range (ptMap j) = s.zeroSet
  thin : Thin G d (j ≫ f)

section
variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Coordinate section. -/
def coord (q : X ⟶ (ProjLine (pt k)).perfection p) (i : Fin 2) :=
  (ProjLine.coord (pt k) i).pull (q ≫ perfection.proj p _)

end

/-- Mass assignment with the requisite properties for constructing
higher intersections. -/
structure Valid (μ : Degree G d) : Prop where
  charted : Charted O
  fresh : G.Fresh
  nonneg {X : Space k} {f : X ⟶ O} (hx : Thin G d f)
    {z : ECy X d} (hz : z.Effective) : 0 ≤ μ.mass f z
  push {X Y : Space k} {f : X ⟶ O} (hx : Thin G d f)
    (g : Y ⟶ X) (hg : ClosedImm g) (hy : Thin G d (g ≫ f))
    (z : ECy Y d) : μ.mass f (ECy.push g z) = μ.mass (g ≫ f) z
  pencil (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Y Y' : Space k} {f : X ⟶ O} {H : GD X}
    (hx : Stage G H f) (hxdi : DimLE X (d+1)) (hi : IrreducibleSpace X.Pt)
    (q : X ⟶ (ProjLine (pt k)).perfection p)
    (he : H.src ≫ q = H.tgt ≫ q)
    (hc : ClosedImm (prod.lift f q))
    {j : Y ⟶ X} {j' : Y' ⟶ X}
    (h : Fiber G d f (coord q 0) j)
    (h' : Fiber G d f (coord q 1) j')
    (z : ECy X (d+1)) :
    μ.mass (j ≫ f) (ECy.cap (eulerAt (coord q 0) j) d z) =
    μ.mass (j' ≫ f) (ECy.cap (eulerAt (coord q 1) j') d z)

end Degree
end Cup
end OAI.NumberTheory.Langlands.AG
