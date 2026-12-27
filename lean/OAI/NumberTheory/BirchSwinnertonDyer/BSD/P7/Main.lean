module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Kick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Sample

/-!
# Interface: no test responses on the palette

Applying the quantitative allocation bound.
See `Graph.allocation` in [Allocation](Graph/Allocation.lean) and `Graph.bound` in [Sample](Graph/Sample.lean).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open NumberField Filter

/-- At sufficiently large scales no palette can give strong polynomial
responses on all test rows of positive budget, where the actual digit
allocations have the margin in the plan and any positive allocation
charges a positive budget covering its fee. -/
theorem no_test (p : Plan) (ι : p.E →+* ℂ) (hι : InfinitePlace.mk ι = p.star)
    (w s : Fin p.u → ℝ)
    (strong : ∀ i, 0 < w i → p.α p.star - 1/2 + p.a/2 + w i < s i)
    (alloc : ∀ n i, 0 < p.e n i → 0 < w i ∧ p.fee n i ≤ p.X n ^ w i)
    {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ n in atTop, ∀ pal : Palette p n C,
      ¬ Kicks p.star.IsReal w s (p.X n) (p.R n) C
          (primeTest (fun q => ι (pal.val q)) (p.X n)) := by
  exact Graph.bound hι hC strong alloc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
