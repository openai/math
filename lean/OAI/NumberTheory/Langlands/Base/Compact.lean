module

public import OAI.NumberTheory.Langlands.Base.Prime
import OAI.NumberTheory.Langlands.BraidAnchor

/-!
# Places for compact windows

Do **not** identify `B.infinity` with any of the original designated places!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

variable (B : Base)

/-- Place obtained from contact at infinity (Paper 2 `fc:O10:infinity`). -/
@[no_expose] def infinity : B.R.Place := B.anchorPlace

/-- Prime places and the place at infinity. -/
def compact : Option Nat.Primes → B.R.Place
  | some p => B.prime p
  | none => B.infinity

theorem compact_some (p) : B.compact (some p) = B.prime p := rfl
theorem compact_none : B.compact none = B.infinity := rfl

/-- Normalization and independence in the sense of coprimality. -/
structure CompactLaw : Prop where
  weight (i) : (B.compact i).weight = 1
  coprime : Pairwise (fun i j => (B.compact i).Coprime (B.compact j))

end OAI.NumberTheory.Langlands.Base
