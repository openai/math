module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Match

/-! Compatibility of interpolation with binary products. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GrAssign

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC

class BinaryService : Prop where

  cofinal {Ω : Type} {C : Ω → Sheet} {D : Sheet}
    [∀ ω, (C ω).Ab] [∀ ω, (C ω).Length] [∀ ω, (C ω).Ranked]
    [∀ ω, (C ω).Linear KB]
    [D.Ab] [D.Length] [D.Ranked] [D.Linear KB]
    {I Λ : Type} [Fintype I] [Fintype Λ]
    {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
    {gr : GrAssign X W} {ops : (ω : Ω) → GaugeOp (X ω) I}
    {sel : Selector W.End Λ} {T : Λ → Matrix I I ℤ}
    {P : GaugeOp W I}
    (h : gr.Setup sel T)
    (comm : ∀ s, P.Comm (sel s))
    {w : I → ℤ}
    (match_high : ∀ a t (b : ℤ), ∃ L d, b ≤ d ∧ IsTwist L d ∧ ∀ S,
      Large T w d S →
        ((sel {t}).cols S).arr.map (gr.grSec ops a w L d S) =
          ((sel {t}).cols S).arr.map (P.sec a w (L + adj a w (T t)) (d + qval (T t) w) S)) :
    gr.MatchAt ops sel T P w

  zero {Ω : Type} {C : Ω → Sheet} {D : Sheet}
    [∀ ω, (C ω).Ab] [∀ ω, (C ω).Length] [∀ ω, (C ω).Ranked]
    [∀ ω, (C ω).Linear KB]
    [D.Ab] [D.Length] [D.Ranked] [D.Linear KB]
    {I Λ : Type} [Fintype I] [Fintype Λ]
    {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
    {gr : GrAssign X W} {ops : (ω : Ω) → GaugeOp (X ω) I}
    {sel : Selector W.End Λ} {T : Λ → Matrix I I ℤ}
    {P : GaugeOp W I}
    (h : gr.Setup sel T) :
    gr.MatchAt ops sel T P 0

  reindex {Ω : Type} {C : Ω → Sheet} {D : Sheet}
    [∀ ω, (C ω).Ab] [∀ ω, (C ω).Length] [∀ ω, (C ω).Ranked]
    [∀ ω, (C ω).Linear KB]
    [D.Ab] [D.Length] [D.Ranked] [D.Linear KB]
    {I Λ : Type} [Fintype I] [Fintype Λ]
    {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
    {gr : GrAssign X W} {ops : (ω : Ω) → GaugeOp (X ω) I}
    {sel : Selector W.End Λ} {T : Λ → Matrix I I ℤ}
    {P : GaugeOp W I}
    (h : gr.Setup sel T)
    {I₁ Λ₁ : Type} [Fintype I₁] [Fintype Λ₁]
    {X₁ : (ω : Ω) → (C ω).Ob} {W₁ : D.Ob}
    {gr₁ : GrAssign X₁ W₁} {ops₁ : (ω : Ω) → GaugeOp (X₁ ω) I₁}
    {sel₁ : Selector W₁.End Λ₁} {T₁ : Λ₁ → Matrix I₁ I₁ ℤ}
    {P₁ : GaugeOp W₁ I₁}
    (h₁ : gr₁.Setup sel₁ T₁)
    {f : ∀ ω, (C ω).Arr} {F : D.Arr}
    (e : I₁ ≃ I) (l : Λ₁ ≃ Λ)
    (gb : gr₁.Reindex gr f F)
    (ob : ∀ ω, (ops₁ ω).Reindex (ops ω) e (f ω))
    (pb : P₁.Reindex P e F)
    (sb : ∀ t, F ⊚ (sel₁ {t}).arr = (sel {l t}).arr ⊚ F)
    (tb : ∀ t, (T (l t)).submatrix e e = T₁ t)
    (comm : ∀ s, P.Comm (sel s))
    (w) (m₁ : gr₁.MatchAt ops₁ sel₁ T₁ P₁ (w ∘ e)) :
    gr.MatchAt ops sel T P w

  product {Ω : Type} {C : Ω → Sheet} {D : Sheet}
    [∀ ω, (C ω).Ab] [∀ ω, (C ω).Length] [∀ ω, (C ω).Ranked]
    [∀ ω, (C ω).Linear KB]
    [D.Ab] [D.Length] [D.Ranked] [D.Linear KB]
    {I Λ : Type} [Fintype I] [Fintype Λ]
    {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
    {gr : GrAssign X W} {ops : (ω : Ω) → GaugeOp (X ω) I}
    {sel : Selector W.End Λ} {T : Λ → Matrix I I ℤ}
    {P : GaugeOp W I}
    (h : gr.Setup sel T)
    [∀ ω, (C ω).Tensor] [∀ ω, (C ω).Rectangle]
    [∀ ω, (C ω).Biexact] [∀ ω, (C ω).Compatible KB]
    [D.Tensor] [D.Rectangle] [D.Biexact] [D.Compatible KB]
    {I₁ Λ₁ : Type} [Fintype I₁] [Fintype Λ₁]
    {X₁ : (ω : Ω) → (C ω).Ob} {W₁ : D.Ob}
    {gr₁ : GrAssign X₁ W₁} {ops₁ : (ω : Ω) → GaugeOp (X₁ ω) I₁}
    {sel₁ : Selector W₁.End Λ₁} {T₁ : Λ₁ → Matrix I₁ I₁ ℤ}
    {P₁ : GaugeOp W₁ I₁}
    (h₁ : gr₁.Setup sel₁ T₁)
    {I₂ Λ₂ : Type} [Fintype I₂] [Fintype Λ₂]
    {X₂ : (ω : Ω) → (C ω).Ob} {W₂ : D.Ob}
    {gr₂ : GrAssign X₂ W₂} {ops₂ : (ω : Ω) → GaugeOp (X₂ ω) I₂}
    {sel₂ : Selector W₂.End Λ₂} {T₂ : Λ₂ → Matrix I₂ I₂ ℤ}
    {P₂ : GaugeOp W₂ I₂}
    (h₂ : gr₂.Setup sel₂ T₂)
    {f : ∀ ω, (C ω).Arr} {F : D.Arr}
    (e : I₁ ⊕ I₂ ≃ I) (l : Λ₁ × Λ₂ ≃ Λ)
    (gb : gr₁.Product gr₂ gr f F)
    (ob : ∀ ω, (ops₁ ω).Product (ops₂ ω) (ops ω) e (f ω))
    (pb : P₁.Product P₂ P e F)
    (sb : ∀ t u, F ⊚ ((sel₁ {t}).arr * (sel₂ {u}).arr) = (sel {l (t,u)}).arr ⊚ F)
    (tb : ∀ t u, (T (l (t,u))).submatrix e e = Matrix.fromBlocks (T₁ t) 0 0 (T₂ u))
    (comm : ∀ s, P.Comm (sel s))
    (w)
    (m₁ : gr₁.MatchAt ops₁ sel₁ T₁ P₁ (w ∘ e ∘ Sum.inl))
    (m₂ : gr₂.MatchAt ops₂ sel₂ T₂ P₂ (w ∘ e ∘ Sum.inr)) :
    gr.MatchAt ops sel T P w

end OAI.NumberTheory.BSD.RADCOM.C11.GrAssign
