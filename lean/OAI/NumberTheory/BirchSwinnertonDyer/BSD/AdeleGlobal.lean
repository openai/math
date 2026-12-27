module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlobalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Auxiliary.Auxiliary

/-! Hasse norm theorem; existence of auxiliary characters. -/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem hasse_norm (χ : GalAbs K →* Multiplicative (AddCircle (1 : ℚ)))
    (hχ : IsOpen (χ.ker : Set (GalAbs K))) (x : Kˣ) :
    NormFrom χ x ↔ ∀ v : Place K, NormFrom (χ.comp v.loc.toMonoidHom)
      (Units.map (algebraMap K _).toMonoidHom x) := by
  exact CFT.GChar.hasse ⟨χ,hχ⟩ x

theorem exists_cyclicAux (S : Finset (FPlace K)) {n : ℕ} (hn : 0 < n) :
    Nonempty (CyclicAux S n) := by
  exact CFT.Auxiliary.exists_aux S hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
