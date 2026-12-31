module

public import OAI.NumberTheory.Langlands.FinPlace.Relative
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization

public section

open NumberField IsDedekindDomain Filter

namespace OAI.NumberTheory.Langlands.FinPlace

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

lemma eventually_ramIdx : ∀ᶠ w : FinPlace L in cofinite, w.ramIdx K = 1 := by
  rw [eventually_cofinite]
  have hd : differentIdeal (𝓞 K) (𝓞 L) ≠ 0 := differentIdeal_ne_bot
  refine (Ideal.finite_factors hd).subset fun w hw ↦ ?_
  by_contra h
  have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := not_dvd_differentIdeal_iff.mp h
  exact hw Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end OAI.NumberTheory.Langlands.FinPlace
