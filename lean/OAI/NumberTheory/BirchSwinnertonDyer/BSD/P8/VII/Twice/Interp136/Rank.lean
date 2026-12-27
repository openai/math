module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136.RankData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136.Impl.RankProof

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136


theorem sample_t (n : ℕ) (hn : n < 97) : (sample n).t ≠ 0 := by
  exact Impl.sample_t n hn

/-- Recover four quartics by sampled equations on raw rational vectors,
normalizing at the origin. -/
theorem recover (q : Fin 4 → Key → ℚ) (hn : eval (q 3) (ori ℚ) = 1)
    (hp : ∀ n < 48, ∀ i, eval (q i) (k (sample n)) =
      eval (q 0) (k (sample n)) * k (sample (2 * n + 3)) i)
    {R : Type} [CommRing R] [Algebra ℚ R] (x : Fin 4 → R) (i : Fin 4) :
    eval (q i) x = δ x i := by
  exact Impl.recover q hn hp x i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136
