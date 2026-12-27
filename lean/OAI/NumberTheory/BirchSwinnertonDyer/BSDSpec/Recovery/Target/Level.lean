module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong

/-!
# Elliptic level API
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target

open Sonar
open BSD.Common

variable (T : Target)

theorem level_unique {N M : ℝ} : HasLevel T.A N → HasLevel T.A M → N = M :=
  BSD.Sonar.level_unique T.av

private theorem with_conductor (h : T.g = 1) :
    ∃ N : ℕ, HasLevel T.A N ∧
      ∀ p : ℕ, p.Prime → ((T.P p).natDegree = 2 ↔ ¬ p ∣ N) := by
  let E : EC ℚ := ⟨T.av.av, T.g_av.symm.trans h⟩
  refine ⟨_, ⟨_, BSD.Sonar.completion_page E⟩, ?_⟩
  intro p hp
  rw [show p = (⟨p,hp⟩ : Nat.Primes).val from rfl, T.degree_av]
  exact E.degree_two _

theorem exists_level (h : T.g = 1) : ∃ N : ℕ, HasLevel T.A N :=
  (with_conductor T h).imp fun _ e => e.1

theorem degree_two (h : T.g = 1) {N : ℕ} (hN : HasLevel T.A N)
    (p : ℕ) (hp : p.Prime) :
    (T.P p).natDegree = 2 ↔ ¬ p ∣ N := by
  obtain ⟨M,hM,d⟩ := with_conductor T h
  rw [show N = M from Nat.cast_injective (T.level_unique hN hM)]
  exact d p hp

theorem level_bound (h : T.g = 1) {N : ℕ} (hN : HasLevel T.A N) :
    T.Bound N := by
  constructor
  · obtain ⟨_,hΛ⟩ := hN
    exact_mod_cast hΛ.pos
  · intro p hp hnp
    rw [h, mul_one, T.degree_two h hN p hp]
    exact hnp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target
