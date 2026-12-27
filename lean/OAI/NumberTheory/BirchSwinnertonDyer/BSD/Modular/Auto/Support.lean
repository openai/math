module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Hecke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
# Two auxiliary facts used in foundational definitions

Aliases with lightweight imports.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

lemma Level.shrink (K : Level) (g : G) :
    ∃ L : Level, ∀ x ∈ L.sub, g⁻¹ * x * g ∈ K.sub := by
  exact K.shrink_sub g

variable {V : Type*}

lemma Smooth.translate [MulAction G V] {x : V} (hx : Smooth x) (g : G) :
    Smooth (g • x) := by
  exact hx.translate' g

lemma Localized.translate [AddCommGroup V] [DistribMulAction G V]
    {p : Nat.Primes} {t : Packet p} {x : V}
    (hx : Localized t x) (hs : Smooth x) (g : G) :
    Localized t (g • x) := by
  exact hx.translate' hs g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
