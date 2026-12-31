module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

/-! # Pole axioms for component fees -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac

variable {R : Arith} (ℓ : TorsionLength R)

/-- Rules used for component fees. -/
structure Tariff : Prop where
  le {X Y} (L : Form X) (M : Form Y) (f) : ℓ.pole L M f ≤ L.pole M f
  seq {X Y Z} (L : Form X) (M : Form Y) (N : Form Z) (f g) :
    ℓ.pole L N (f ≫ₐ g) ≤ ℓ.pole L M f + ℓ.pole M N g
  aid {X} {L : Form X} (M N : L.Component) :
    (ℓ.pole M N (aid X)).toReal = ℓ.deg (max M N) - ℓ.deg N
  modular {X} {L : Form X} (M N : L.Component) :
    ℓ.deg (min M N) + ℓ.deg (max M N) = ℓ.deg M + ℓ.deg N
  whisker {X Y Z} {L : Form X} {M : Form Y} {f} (hf : L.pole M f < ⊤) (N : Form Z) :
    ℓ.pole (L.tensor N) (M.tensor N) (f ▷ₐ Z) = ℓ.pole L M f * ENNReal.ofReal (R.rank Z)

/-- Total tariff. -/
structure FullTariff : Prop extends ℓ.Tariff where
  full {X Y} (L : Form X) (M : Form Y) (f) : ℓ.pole L M f = L.pole M f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
