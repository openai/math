module

public import OAI.NumberTheory.Langlands.AG.Gr.Linear
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.GD
public import OAI.NumberTheory.Langlands.AG.Gr.Perfection
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.Torsor
public import OAI.NumberTheory.Langlands.AG.SmoothModel
public import OAI.NumberTheory.Langlands.AG.ELine.Line

/-! # Hypotheses giving smooth equivariant approximation -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k]

/-- Actor admitting linear approximations. -/
structure Actor (G : Space k) [Gr G] : Prop where
  qp : QP G
  affine : IsAffine G
  smooth : Smooth (toPt G)
  pure : ∃ d, PureDim G d
  linear : LinearGroup G

namespace Ac

variable {G X : Space k} [Gr G]

/-- Linearized ample line bundle on a smooth scheme. -/
structure Stage (a : Ac G X) : Prop where
  qp : QP X
  smooth : Smooth (toPt X)
  pure : ∃ d, PureDim X d
  ample : ∃ L : ELine a.gd, Ample L.val

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- Smooth model on every twist. -/
structure Rug (a : Ac (G.perfection p) X) : Prop where
  zariski : Zariski X
  perfect : PerfectLocal p X
  smooth {B P T : Space k} [QP B] [Zariski P] [Zariski T]
    {b : Ac G P} {f : P ⟶ B} {q : P.perfection p ×ₛ X ⟶ T} :
    Smooth (toPt B) → (∃ d, PureDim B d) → b.IsTorsor f →
    ((b.perfection p).prod a).IsTorsor q → ∃ d, SmoothModel p T d

end OAI.NumberTheory.Langlands.AG.Gr.Ac
