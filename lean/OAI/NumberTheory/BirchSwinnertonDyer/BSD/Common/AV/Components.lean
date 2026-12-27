module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ComponentImpl.ComponentsImpl

/-!
# Components at arbitrary finite completions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open BSDSpec.Abelian

namespace AV

variable {K : Type} [Field K] [NumberField K] [Places K]
variable (A : AV K)

lemma tamagawa_eq_completion (v : FPlace K) (L : FiniteLocal v.toPrime) :
    (A.bc (algebraMap K L.F)).localTamagawa = A.tamagawa v := by
  exact (ComponentImpl.completion A v L).1

lemma kills_iff_completion (v : FPlace K) (L : FiniteLocal v.toPrime) (m : ℤ) :
    (A.bc (algebraMap K L.F)).special.Kills m ↔ A.KillsComponentAt v m := by
  exact (ComponentImpl.completion A v L).2 m

lemma spec_killsComponentAt_iff (v : FPlace K) (m : ℤ) :
    A.spec.KillsComponentAt v.toPrime m ↔ A.KillsComponentAt v m := by
  exact ComponentImpl.spec_iff A v m

lemma spec_killsComponents_iff (m : ℤ) :
    A.spec.KillsComponents m ↔ A.KillsComponents m := by
  constructor
  · exact fun h v => (A.spec_killsComponentAt_iff v m).mp (h v.toPrime)
  · intro h v
    obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
    exact (A.spec_killsComponentAt_iff w m).mpr (h w)

lemma spec_componentUnit_iff (p : ℕ) :
    A.spec.ComponentUnit p ↔ A.ComponentUnit p := by
  unfold Points.ComponentUnit ComponentUnit
  simp_rw [spec_killsComponents_iff]

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
