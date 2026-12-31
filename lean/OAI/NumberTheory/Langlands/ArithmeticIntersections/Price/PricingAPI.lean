module

public import OAI.NumberTheory.Langlands.PaletteGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Priced.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Pricing API (statement)

Exact prices and spectrum, already from the preliminary criterion.
Thus in particular any active tape is priced.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

/-- Pricing theorem. -/
class PricingTheory : Prop where
  preprice {R : Arith} {F : GField} {A : Palette R F} {X : R.Bundle}
    {r w : ℝ} {P : Profile F.G → X.Cut}
    (h : IsSlots X r w P) (hc : WeakCheap X r w P)
    (ha : ∀ v : FinPlace F, PairApex r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v)) :
    Preprice A X r w P
  price {R : Arith} [R.Ambient] {F : GField} {A : Palette R F} {X : R.Bundle}
    {r w : ℝ} {P : Profile F.G → X.Cut}
    (h : Preprice A X r w P) (hg : A.Good) :
    Priced F X r w P ∧ (0 < r → 0 < w → IsSpectrum (ramPrimes F) (frobLaw F))

variable [PricingTheory] {R : Arith} {F : GField} {A : Palette R F} {X : R.Bundle}
  {r w : ℝ} {P : Profile F.G → X.Cut}

theorem IsActive.preprice (h : IsActive A X r w P) : Preprice A X r w P :=
  PricingTheory.preprice h.toIsSlots h.cheap.weakCheap h.apex

variable [R.Ambient]

theorem Preprice.priced (h : Preprice A X r w P) (hg : A.Good) : Priced F X r w P :=
  (PricingTheory.price h hg).1

theorem Preprice.spectrum (h : Preprice A X r w P) (hg : A.Good)
    (hr : 0 < r) (hw : 0 < w) :
    IsSpectrum (ramPrimes F) (frobLaw F) :=
  (PricingTheory.price h hg).2 hr hw

theorem IsActive.priced (h : IsActive A X r w P) (hg : A.Good) : Priced F X r w P :=
  h.preprice.priced hg

theorem IsActive.spectrum (h : IsActive A X r w P) (hg : A.Good)
    (hr : 0 < r) (hw : 0 < w) :
    IsSpectrum (ramPrimes F) (frobLaw F) :=
  h.preprice.spectrum hg hr hw

/-- Combine criteria, upgrading a weak strip bound. -/
theorem IsSlots.isActive (h : IsSlots X r w P) (hg : A.Good) (hc : WeakCheap X r w P)
    (ha : ∀ v : FinPlace F, PairApex r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v))
    (hb : ∀ v : FinPlace F, BlocksMatch r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v)) :
    IsActive A X r w P where
  toIsSlots := h
  cheap := ((PricingTheory.preprice h hc ha).priced hg).cheap
  apex := ha
  blocks := hb

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
