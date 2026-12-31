module

public import OAI.NumberTheory.Langlands.AG.Bev.Cuts
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

/-! # Monic relation on a smooth blowup -/

public section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

/-- Bev lemma. The graph-class hypothesis is g = PD([C]), formulated bivariantly.
Coefficients b of degrees 1 through r−1 work with any choice of extensions to Z. -/
class BevAPI (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] : Prop where
  monic {C Z : Space k} [QP C] [QP Z] {i : C ⟶ Z} {c r : ℕ} :
    ClosedImm i → Smooth (toPt C) → Smooth (toPt Z) →
    FibersPureDim (toPt C) c → FibersPureDim (toPt Z) (c+r) → 0 < r →
    ∀ (g : A Z), (flatOp (toPt Z)).thenAs g (Category.id_comp _) = (flatOp (toPt C)).post i rfl →
    ∃ b : Fin (r-1) → A C, (∀ j, (b j).HasDegree ((j.val : ℤ)+1)) ∧
      ∀ (a : Fin (r-1) → A Z), (∀ j, A.pull i (a j) = b j) →
        ∀ {Q : QC Z} (m : Q ⟶ QC.unit Z), Bev.Cuts i m →
          A.pull (Grass.π Q 1) g + hyperplane Q ^ r +
            ∑ j : Fin (r-1), A.pull (Grass.π Q 1) (a j) * hyperplane Q ^ (r-1-j.val) = 0
  geometry {C Z : Space k} [QP C] [QP Z] {i : C ⟶ Z} {Q : QC Z}
    {m : Q ⟶ QC.unit Z} {c r : ℕ} :
    Bev.Cuts i m → Smooth (toPt C) → Smooth (toPt Z) →
    FibersPureDim (toPt C) c → FibersPureDim (toPt Z) (c+r) → 0 < r →
    QP (ProjB Q) ∧ Smooth (toPt (ProjB Q)) ∧
      FibersPureDim (toPt (ProjB Q)) (c+r) ∧ ProjMap (Grass.π Q 1)

end OAI.NumberTheory.Langlands.AG
