module

public import OAI.NumberTheory.Langlands.AG.Cup.Degree
public import OAI.NumberTheory.Langlands.AG.Cup.Stroke

/-!
# Stage mass extension (degree base case interface)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y : Space k} {G : GD O} {H : GD X} {I : GD Y} {f : X ⟶ O}
variable {d m n : ℤ}

/-- Extend mass from thin spaces to all stages of dimension ≤ d,
maintaining disjoint-cut invariance. -/
structure Degree.Extends (μ ν : Degree G d) : Prop where
  eq {X : Space k} {f : X ⟶ O} (hx : Thin G d f) :
    ν.mass f = μ.mass f
  push {X Y : Space k} {f : X ⟶ O} {g : Y ⟶ X} {H : GD X} {I : GD Y}
    (hx : Stage G H f) (hxd : DimLE X d)
    (hy : Stage H I g) (hyd : DimLE Y d) (z : ECy Y d) :
    ν.mass f (ECy.push g z) = ν.mass (g ≫ f) z
  nonneg {X : Space k} {f : X ⟶ O} {H : GD X} (hx : Stage G H f) (hxd : DimLE X d)
    {z : ECy X d} (hz : z.Effective) : 0 ≤ ν.mass f z
  pencil {X Y : Space k} {f : X ⟶ O} {j : Y ⟶ X} {H : GD X} {I : GD Y}
    (hx : Stage G H f) (hxd : DimLE X (d+1)) (hi : IrreducibleSpace X.Pt)
    (hy : Stage H I j) (hyd : DimLE Y d) (hj : ClosedImm j)
    (hd : Dense (Set.range (ptMap j))ᶜ) (D E : Stroke H)
    (hD : D.zeros ⊆ Set.range (ptMap j)) (hE : E.zeros ⊆ Set.range (ptMap j))
    (hne : Disjoint D.zeros E.zeros) (h : D.L.cls = E.L.cls)
    (z : ECy X (d+1)) :
    ν.mass (j ≫ f) (ECy.cap (eulerAt D.s j) d z) =
    ν.mass (j ≫ f) (ECy.cap (eulerAt E.s j) d z)

variable (k)

class DegreeBaseAPI : Prop where
  extend {O : Space k} {G : GD O} {d} (μ : Degree G d) (h : μ.Valid) :
    ∃ ν, μ.Extends ν

end Cup
end OAI.NumberTheory.Langlands.AG
