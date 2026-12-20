module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.VarianceDefs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy Set OAI.NumberTheory.HeckeWeil.AR

/-- Scalar cell identities. `rational` guards the variance identity. -/
structure CellLaw {L₁ L₂ L : Type*} [RankLat L₁] [RankLat L₂] [RankLat L]
    (d₁ : Deg L₁ ℝ) (d₂ : Deg L₂ ℝ) (d : Deg L ℝ)
    (X₁ Y₁ : L₁) (X₂ Y₂ : L₂) (X Y : L) (rational : Prop) : Prop where
  reg_lo : d.Reg X
  reg_hi : d.Reg Y
  deg : d.deg Y - d.deg X =
    (len Y₂ - len X₂) * (d₁.deg Y₁ - d₁.deg X₁) +
    (len Y₁ - len X₁) * (d₂.deg Y₂ - d₂.deg X₂)
  variance [Fact (X₁ ≤ Y₁)] [Fact (X₂ ≤ Y₂)] [Fact (X ≤ Y)] (h : rational) :
    (d.interval X Y).variance =
      ((len Y₂ - len X₂ : ℝ) : EReal) * (d₁.interval X₁ Y₁).variance +
      ((len Y₁ - len X₁ : ℝ) : EReal) * (d₂.interval X₂ Y₂).variance

class SectionProduct : Prop where
  cell
    {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    [C.Ab] [C.Biexact] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    {V₁ V₂ V : C.Ob}
    {I₁ I₂ I Λ₁ Λ₂ Λ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype Λ₁]
    [Fintype I₂] [DecidableEq I₂] [Fintype Λ₂]
    [Fintype I] [DecidableEq I] [Fintype Λ]
    {g₁ : Grid V₁ I₁ Λ₁} {g₂ : Grid V₂ I₂ Λ₂} {g : Grid V I Λ}
    {e l f} (hg : g.IsProd g₁ g₂ e l f)
    {A₁ : Atlas I₁ Λ₁} {A₂ : Atlas I₂ Λ₂} {A}
    (hA : A = A₁.prod A₂ e l)
    {X₁ Y₁ : Iic V₁.full} (le₁ : X₁ ≤ Y₁)
    (hx₁ : (g₁.dLat A₁).Reg X₁) (hy₁ : (g₁.dLat A₁).Reg Y₁)
    {X₂ Y₂ : Iic V₂.full} (le₂ : X₂ ≤ Y₂)
    (hx₂ : (g₂.dLat A₂).Reg X₂) (hy₂ : (g₂.dLat A₂).Reg Y₂)
    {X Y : Iic V.full}
    (hx : X.val = f.map (X₁.val * V₂.full ⊔ Y₁.val * X₂.val))
    (hy : Y.val = f.map (X₁.val * V₂.full ⊔ Y₁.val * Y₂.val))
    (x : I → ℝ) :
    CellLaw
      ((g₁.dLat A₁).test ((1 : Beta).sq (x ∘ e ∘ Sum.inl)))
      ((g₂.dLat A₂).test ((1 : Beta).sq (x ∘ e ∘ Sum.inr)))
      ((g.dLat A).test ((1 : Beta).sq x))
      X₁ Y₁ X₂ Y₂ X Y
      (∃ (z : I → ℤ) (c : ℝ), 0 < c ∧ ∀ i, (z i : ℝ) = c * x i)

end OAI.NumberTheory.BSD.RADCOM.C11
