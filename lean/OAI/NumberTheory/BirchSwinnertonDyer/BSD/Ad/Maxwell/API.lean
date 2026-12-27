module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Sampler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Conclusion

/-!
# Existence of Maxwell samplers

Main result of this directory. Adapt §§E.2, E.7 and F.7 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*. First take a
Reynolds limit w on widening bands. Among one-copy states y, minimize
the supremum of squared distances per copy from tensor powers of y to rotated
powers of w. Grade compression yields Maxwell symmetry for the minimizer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

variable {α : Type} [Fintype α] [DecidableEq α]

theorem sampler_exists [Nonempty α] (q : (α → ℝ) →ₗ[ℝ] ℂ) : Nonempty (Sampler q) := by
  exact make_sampler q

/-- Choose a Maxwell sampler in each finite dimension and for each probe map. -/
def sampler [Nonempty α] (q : (α → ℝ) →ₗ[ℝ] ℂ) : Sampler q := Classical.choice (sampler_exists q)

end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
