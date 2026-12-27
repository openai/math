module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Unary

/-! A consequence of using the full linear series, used to bootstrap
interpolation in the adapted-basis lemma. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

/-- If the divisor of one section is contained in that of another section,
we have divisibility in the graded ring. -/
def IsFull (P : Pencil) : Prop :=
  ∀ (n m : ℕ) (s t : P.USec),
  s.Pure (fun _ ↦ m) → t.Pure (fun _ ↦ n+m) → s ≠ 0 →
  (∀ x, (P.uExpansion x s).order ≤ (P.uExpansion x t).order) →
  ∃ u : P.USec, u.Pure (fun _ ↦ n) ∧ t = u*s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
