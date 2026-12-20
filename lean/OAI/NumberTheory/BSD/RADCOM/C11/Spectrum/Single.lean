module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.CutMass

/-!
# Single-column optimization theorem

On a pure-line evaluation at a lens test along the first direction,
calls can be computed on flats, even when charging positively for
overlap with any given flat.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

class SingleTheorem : Prop where
  optimum {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
    {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
    {D : Scene S β I} :
    D.Centered → ∀ (l : Lens I) (B : BiDir) (U V : MonoWord I),
      let d := (D.lens l B.z).D (D.line (B.pureLine U V))
      ∀ {K}, D.Flat K → ∀ {r}, 0 ≤ r → ∀ t, ∃ x, D.Flat x ∧
        ∀ y, D.c.Reg D.base y → prize d K r t y ≤ prize d K r t x

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
