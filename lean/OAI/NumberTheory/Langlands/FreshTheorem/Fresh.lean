module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.ImagSplit
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.PlacesGalois

/-!
# Split field with fresh ramification

P8 ascent from imaginary quadratics.
-/

public section

namespace OAI.NumberTheory.Langlands

/-- Existence of split imaginary quadratics ramified at a fresh place. -/
class FreshTheorem : Prop where
  exists_fresh (s : Finset Nat.Primes) {S : Set (FinPlace ℚ)} (hS : S.Finite) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      ImagQuad F ∧ (∀ p : Nat.Primes, p ∈ s → ImagSplit F p.val) ∧
      ∃ v : FinPlace ℚ, v ∉ S ∧ ∀ e : ClosureHom ℚ F, ∃ g ∈ AbsGal.inertia v.Comp,
        v.loc.galMap g ∉ e.galMap.toMonoidHom.range

end OAI.NumberTheory.Langlands
