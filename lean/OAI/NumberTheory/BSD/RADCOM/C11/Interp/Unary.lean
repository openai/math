module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Match
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Minimal

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GrAssign

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC

/-- Construct the operator family. -/
class UnaryService : Prop where
  interp {Ω : Type} {C : Ω → Sheet} {D : Sheet}
    [∀ ω, (C ω).Ab] [∀ ω, (C ω).Length] [∀ ω, (C ω).Ranked]
    [∀ ω, (C ω).Linear KB]
    [D.Ab] [D.Length] [D.Ranked] [D.Linear KB] [D.Linear ℂ] [D.Tower KB ℂ]
    {X : (ω : Ω) → (C ω).Ob} {W : D.Ob} {Λ : Type} [Fintype Λ]
    {gr : GrAssign X W} {ops : (ω : Ω) → GaugeOp (X ω) (Fin 2)}
    {sel : Selector W.End Λ} {T : Λ → BMat}
    (h : gr.Setup sel T)
    (hdet : ∑ t, len (sel.cut {t}) * ((T t).det : ℝ) = 0)
    (detect : gr.Detect ops sel T) :
    ∃ P : GaugeOp W (Fin 2),
      P.Minimal ∧ P.Normalized ∧
      (∀ p, sel.Commutes p → gr.Keeps p → P.Comm p) ∧
      ∀ w, IsCoprime (w 0) (w 1) → gr.MatchAt ops sel T P w

end OAI.NumberTheory.BSD.RADCOM.C11.GrAssign
