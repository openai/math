module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Tube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.CutsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.ShapeImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.LocalImpl

/-!
# Fixed geometry results for seed
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


lemma Surface.eventually_sound (X : Surface) : ∀ᶠ q in cofinite, X.Sound q := by
  exact X.eventually_sound_impl

namespace Seed

variable (X : Surface)

lemma equations : Nonempty (Equations X) := by
  exact equations_impl X

lemma laws : Nonempty (Laws X) := by
  exact laws_impl X

lemma projection : ∃ p : Projection X, ∀ᶠ q in cofinite, p.Good q := by
  exact projection_impl X

lemma cutFacts : Nonempty (CutFacts X) := by
  exact cutFacts_impl X

lemma independent : Nonempty (Independent X) :=
  let ⟨_,h⟩ := X.eventually_sound.exists
  h.independent

lemma good : ∀ᶠ q in cofinite, X.Good q :=
  X.eventually_sound.mono fun _ h => h.toGood

lemma division : ∀ᶠ q in cofinite, Division X q := by
  have : ∀ᶠ q : Nat.Primes in cofinite, q.val ≠ 2 := by
    rw [eventually_cofinite]
    simp only [ne_eq,not_not]
    exact Set.Subsingleton.finite fun _ hx _ hy => Subtype.ext (hx.trans hy.symm)
  exact (X.eventually_sound.and this).mono fun _ h => h.1.division h.2

lemma tubes : ∀ᶠ q in cofinite, Tubes X q :=
  X.eventually_sound.mono fun _ h => h.tubes

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
