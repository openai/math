module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]

/-- Full scalar degrees compatible on total value and charged prefixes. -/
structure PrefixCompat (V₁ V₂ V : C.Ob) (f : C.Arr)
    (d₁ d₂ d : Deg C.Cut ℝ) : Prop where
  on : f :ₒ V₁ * V₂ ⟶ V
  iso : f.Iso
  full₁ : d₁.FullOn V₁.full
  full₂ : d₂.FullOn V₂.full
  full : d.FullOn V.full
  deg_full : d.deg V.full = d₁.deg V₁.full * len V₂.full + len V₁.full * d₂.deg V₂.full
  inclusion
      {ι κ : Type} [Fintype ι] [Fintype κ]
      (F : ι → C.Cut) (G : κ → C.Cut)
      (hF : ∀ i, F i ≤ V₁.full) (hG : ∀ j, G j ≤ V₂.full)
      (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (s t : ℝ) :
    f.map ((d₁.addCuts F a).hi s * (d₂.addCuts G b).hi t) ≤
      (d.addCuts
        (Sum.elim (fun i ↦ f.map (F i * V₂.full)) (fun j ↦ f.map (V₁.full * G j)))
        (Sum.elim a b)).hi (s + t)

class PrefixCell : Prop where
  convolution
      {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
      [C.Ab] [C.Biexact] [C.PureRects] [C.ProductLength] [C.Complete]
      {V₁ V₂ V : C.Ob} {f} {d₁ d₂ d} (h : PrefixCompat V₁ V₂ V f d₁ d₂ d)
      {A B A' B'} (le : A ≤ B) (le' : A' ≤ B')
      (ha : d₁.Reg A) (hb : d₁.Reg B) (ha' : d₂.Reg A') (hb' : d₂.Reg B') :
    d.Reg (f.map (A * V₂.full ⊔ B * A')) ∧ d.Reg (f.map (A * V₂.full ⊔ B * B')) ∧
    (d.interval (f.map (A * V₂.full ⊔ B * A')) (f.map (A * V₂.full ⊔ B * B'))).slope =
      (d₁.interval A B).slope * (d₂.interval A' B').slope

end OAI.NumberTheory.BSD.RADCOM.C11
