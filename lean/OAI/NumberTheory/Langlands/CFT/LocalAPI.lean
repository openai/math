module

public import OAI.NumberTheory.Langlands.CFT.Brauer
public import OAI.NumberTheory.Langlands.CFT.Invariant
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# The invariant of a local Brauer class

Statement interface for the local class formation theorem. Normalization:
uniformizer to arithmetic Frobenius.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

abbrev LocalInvFamily : Type 1 :=
  ∀ {K L : Type}
    [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L]
    (f : K →+* L), Br f →* Multiplicative QZ

/-- Characteristic properties of the local invariant. -/
structure LocalInvLaws (I : LocalInvFamily) : Prop where
  isInvariant {K L : Type}
      [NontriviallyNormedField K] [LocalFld K]
      [NontriviallyNormedField L] [LocalFld L]
      {f : K →+* L} (hf : f.IsGalois) (cf : Continuous f) :
      IsInvariant f.degree (I f)
  res {K L K' L' : Type}
      [NontriviallyNormedField K] [LocalFld K]
      [NontriviallyNormedField L] [LocalFld L]
      [NontriviallyNormedField K'] [LocalFld K']
      [NontriviallyNormedField L'] [LocalFld L']
      {f : K →+* L} (hf : f.IsGalois) (cf : Continuous f)
      {f' : K' →+* L'} (hf' : f'.IsGalois) (cf' : Continuous f')
      {i : K →+* K'} (ci : Continuous i) {j : L →+* L'} (cj : Continuous j)
      (sq : j.comp f = f'.comp i) (x : Br f) :
      I f' (brRes hf f' i j sq x) = I f x ^ i.degree
  unram {K L : Type}
      [NontriviallyNormedField K] [LocalFld K]
      [NontriviallyNormedField L] [LocalFld L]
      [IsUltrametricDist K] [IsUltrametricDist L]
      {f : K →+* L} (hf : f.IsGalois) (cf : Continuous f)
      (s : f.Gal) (hs : ∀ x : L, ‖x‖ ≤ 1 → ‖s x - x ^ resCard K‖ < 1)
      (χ : f.Gal →* Multiplicative QZ)
      (hχ : ∀ g : f.Gal, (∀ x : L, ‖x‖ ≤ 1 → ‖g x - x‖ < 1) → χ g = 1)
      (a : Kˣ) :
      I f (brSymbol f χ a) = χ s ^ ordInt (a : K)

/-- Invariant of relative local Brauer classes, totalized on non-(Galois,
continuous) field extensions. See `LocalFormation.laws`. -/
def localInv : LocalInvFamily :=
  @Classical.epsilon LocalInvFamily _ LocalInvLaws

/-- The local class formation theorem (see also Hilbert 90, `CFT.Hilbert90`). -/
class LocalFormation : Prop where
  laws : LocalInvLaws localInv

theorem LocalFormation.of_exists (h : ∃ I, LocalInvLaws I) : LocalFormation :=
  ⟨Classical.epsilon_spec h⟩

variable {K L : Type}
  [NontriviallyNormedField K] [LocalFld K]
  [NontriviallyNormedField L] [LocalFld L]

/-- Local fundamental class. -/
@[expose] def localFund (f : K →+* L) : Br f :=
  invGen f.degree (localInv f)

theorem localInv_fund [LocalFormation] {f : K →+* L} (hf : f.IsGalois)
    (cf : Continuous f) :
    localInv f (localFund f) = Multiplicative.ofAdd (QZ.frac f.degree) :=
  (LocalFormation.laws.isInvariant hf cf).invGen_spec

end OAI.NumberTheory.Langlands.CFT
