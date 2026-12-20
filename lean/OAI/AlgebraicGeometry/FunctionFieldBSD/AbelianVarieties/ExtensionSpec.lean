module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Kernel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Pic

/-!
# Torsion characters and divisibility via extensions
-/

public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

class ExtensionCriteria : Prop where
  /-- If the row splits over A[n], its parameter is divisible by n. -/
  divide {k : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]
    {A D : AGp (Sp k)} {B : Biext A D} (h : DualPair A D B.pic)
    {n : ℕ} (hn : n ≠ 0) (y : D.ratPt) (E : Depot.Skein B.flip y)
    (f : kernel (n • 𝟙 A) ⟶ E.G) (hf : f ≫ E.p = kernel.ι (n • 𝟙 A)) :
    ∃ z, n • z = y

  /-- Each character on A[n] is obtained by lifting through a row. -/
  realize {k : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]
    {A D : AGp (Sp k)} {B : Biext A D} (h : DualPair A D B.pic)
    {n : ℕ} (hn : n ≠ 0) (c : kernel (n • 𝟙 A) ⟶ GmGroup k) :
    ∃ y : D.ratPt, n • y = 0 ∧ (y = 0 → c = 0) ∧
      ∀ E : Depot.Skein B.flip y, ∃ s : A ⟶ E.G,
        s ≫ E.p = n • 𝟙 A ∧ kernel.ι (n • 𝟙 A) ≫ s = c ≫ E.i

end OAI.NumberTheory.Transcendence.AGp
