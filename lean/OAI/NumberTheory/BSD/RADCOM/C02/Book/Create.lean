module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Stage
public import OAI.NumberTheory.BSD.RADCOM.C02.Lift

/-!
# Producing books
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.BookData

open OAI.NumberTheory.HeckeWeil.Ent OAI.NumberTheory.HeckeWeil.G

/-- Stages with a Gaussian lift at an integral repetition scale are paged. -/
class Creation : Prop where
  paged {s : Scale} (n : s.idx → ℕ) (h : ∀ i, s.weight i * n i = 1)
    {P : Type} {ν : P → ℝ} {S : Sys s ν} {T : Stage ν}
    (lift : C02.GaussianLift S T) : T.Paged

end OAI.NumberTheory.BSD.RADCOM.BookData
