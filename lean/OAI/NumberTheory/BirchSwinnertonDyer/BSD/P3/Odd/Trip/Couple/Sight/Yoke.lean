module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Sight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.YokeProof

/-!
# Extending operators to a pair
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Sight
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log

variable {q : Couple} {R : Realization} [R.World] {p : Nat.Primes} (t : q.Sight R p)
    {d : Pole} (f : R.OSat (realAxis q.y) d)

/-- A y operator extends to the scalar sensor on the pair,
compatibly with `tube` whenever x has nonnegative width. -/
theorem yoke :
    ∃ F : Sat (t.S.X 1) (t.S.X 1) (STw.ofTT p (.unary true d)),
      ∀ {a b b' D D'} (h : D = shape p a b) (h' : D' = shape p a b'),
        0 ≤ mass a → ∀ (i : b+d ≤ b') (j : D+STw.ofTT p (.unary true d) ≤ D'),
        t.δ.map ((q.K R).map (𝟙 _) (f.app b b' i)) ≫ (t.tube h').hom =
          (t.tube h).hom ≫ F.Γ.app D D' j := by
  exact t.yokeCore f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Sight
