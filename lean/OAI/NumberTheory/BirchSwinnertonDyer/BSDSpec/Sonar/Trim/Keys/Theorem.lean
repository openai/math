module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys.Keys
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys.Virtuoso
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys.Reading
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Weight

/-!
# Tensor multiplicities from recovered tables
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys

open Choir Center Abelian Trace Filter BSD BSD.Common
open scoped ComplexConjugate Topology

theorem main : Theorem := by
  refine ⟨exists_player, φ, φ_arithmetic, ?_⟩
  intro I _ X ℓ _ V h
  have s := scene h
  refine ⟨moment X, s.hear, fun _ _ hb _ => (s.rated hb).limit, ?_, s.even_word,
    fun F _ => base_change F h⟩
  intro l b hb d hd ε he
  obtain ⟨z,hz⟩ := (s.rated (l := l) hb).primes
  refine reading φ l b hb _ d ?_ _ (weighted hz) total_weight ε he
  filter_upwards [s.hear] with p hp i
  exact (hp i).2.2.trans (by exact_mod_cast hd i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys
