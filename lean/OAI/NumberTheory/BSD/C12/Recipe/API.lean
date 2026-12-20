module

public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C06.Decor.Core

@[expose] public section

namespace OAI.NumberTheory.BSD.C12

open AC ShaFiniteness Stage HeckeWeil.AR AG
open RankCircuits.EC (Geo)

namespace Recipe

variable {A : AC} {B C : A.Bundle}

/-- Certificate computed by a stencil: the arrow is strict, and
its kernel has the prescribed length and price. -/
structure Cert (K : A.Bundle) (w : B ⟶ᵦ C) : Prop where
  strict : w.IsStrict
  length : len w.fiber.ker = K.rank
  price : B.price w.fiber.ker = K.mass

end Recipe

class RecipeAPI : Prop where
  mixed {E : Geo} {A : AC} [A.Tensor] (k : A.KLin Kalg)
    (D : A.Decor) [D.Lawful]
    (i j : Axis) (hne : i ≠ j) (hc : i.color = j.color)
    (di : i.div = true) (dj : j.div = true)
    (r : MarkRow) (hr : r = i.row + j.row ∨ r = i.row - j.row)
    (G : BLex (widthChart E {j}) A) (hg : G.Exact) (hg' : G.IsLinear k)
    (d₀ : D.Mark (G.eval 0).fiber)
    (d₄ : D.Mark (G.eval (4 • j.sq)).fiber)
    (h₀ : d₀.form = (G.eval 0).form)
    (h₄ : d₄.form = (G.eval (4 • j.sq)).form)
    (ha : ∀ s ∈ marks E (4 • j.sq), d₀.Allows d₄ (G.act 0 (4 • j.sq) s).fiber) :
    ∃ (B C : A.Bundle) (b : D.Mark B.fiber) (c : D.Mark C.fiber)
      (n : ℕ) (t : Fin n → MarkVal) (g : Fin n → B ⟶ᵦ C),
      b.form = B.form ∧ c.form = C.form ∧
      (∀ l, t l ∈ marks E (4 • i.sq)) ∧
      (∀ l, b.Allows c (g l).fiber) ∧
      ∀ (F : BLex (widthChart E {i}) A), F.Exact → F.IsLinear k →
        Recipe.Cert ((F.box ({i} ∪ {j}) G).eval (-(2 • FMat.outer r)))
          (∑ l, F.act 0 (4 • i.sq) (t l) ⊗ₕᵦ g l)

end OAI.NumberTheory.BSD.C12
