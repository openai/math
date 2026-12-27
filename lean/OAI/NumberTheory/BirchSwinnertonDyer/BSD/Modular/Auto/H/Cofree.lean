module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Reps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Cofree.Sign

/-!
# Cofreeness and level change

The neat level-fixed groups of `H` are divisible and (for centered level)
have an endomorphism averaging to identity under neat deck transformations.
This persists in the new part (with optional sign) at *one* prime outside 3
(deck representatives trivial there).
Also surjectivity of the pair of traces, even with torsion bounds.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H

variable {p q : Nat.Primes} {t : Packet p} {K : Level}

/-- Divisibility at neat levels. -/
theorem divisible (hk : K ≤ neat) {x : H t} (hx : Fixed K x) :
    ∃ y, Fixed K y ∧ (p : ℕ) • y = x := by
  exact Cofree.divisible hk hx

/-- Pair of traces jointly surjective. Use `m = 0` for no torsion bound. -/
theorem trace_pair (hk : K ≤ neat) (h3 : q ≠ prime3) (hq : K q = ⊤)
    {x y : H t} (hx : Fixed K x) (hy : Fixed K y)
    {m : ℕ} (hmx : m • x = 0) (hmy : m • y = 0) :
    ∃ z : H t, Fixed (K.update q (iw q)) z ∧ m • z = 0 ∧
      trK q z = x ∧ trK q (weyl q • z) = y := by
  exact Cofree.trace_pair hk h3 hq hx hy hmx hmy

/-- Divisibility with new condition. -/
theorem divisible_new (hk : K ≤ neat) (h3 : q ≠ prime3) (hq : K q = iw q)
    {x : H t} (hx : Fixed K x) (hn : NewAt q x) :
    ∃ y, Fixed K y ∧ NewAt q y ∧ (p : ℕ) • y = x := by
  exact Cofree.divisible_new hk h3 hq hx hn

/-- Divisibility with new and sign. -/
theorem divisible_sign (hk : K ≤ neat) (h3 : q ≠ prime3) (hq : K q = iw q)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {x : H t}
    (hx : Fixed K x) (hn : NewAt q x) (he : weyl q • x = s • x) :
    ∃ y, Fixed K y ∧ NewAt q y ∧ weyl q • y = s • y ∧ (p : ℕ) • y = x := by
  exact Cofree.divisible_sign hk h3 hq hs hx hn he

variable (t) {ι : Type*} [Fintype ι] {f : ι → G}

/-- Existence of an additive endomorphism averaging to identity.
Here the level must also contain compact center. -/
theorem average (hk : K ≤ neat) (hc : K.Centered)
    (hd : Deck K.sub f) (hf : ∀ i, f i ∈ neat.sub) :
    ∃ d : H t →+ H t, (∀ x, Fixed K (d x)) ∧
      ∀ x, Fixed K x → ∑ i, f i • d ((f i)⁻¹ • x) = x := by
  exact Cofree.average t hk hc hd hf

/-- Averaging with new condition, for deck away from that prime. -/
theorem average_new (hk : K ≤ neat) (hc : K.Centered)
    (h3 : q ≠ prime3) (hq : K q = iw q)
    (hd : Deck K.sub f) (hf : ∀ i, f i ∈ neat.sub) (ha : ∀ i, f i q = 1) :
    ∃ d : H t →+ H t, (∀ x, Fixed K (d x) ∧ NewAt q (d x)) ∧
      ∀ x, Fixed K x → NewAt q x → ∑ i, f i • d ((f i)⁻¹ • x) = x := by
  exact Cofree.average_new t hk hc h3 hq hd hf ha

/-- Averaging with new and sign. -/
theorem average_sign (hk : K ≤ neat) (hc : K.Centered)
    (h3 : q ≠ prime3) (hq : K q = iw q)
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hd : Deck K.sub f) (hf : ∀ i, f i ∈ neat.sub) (ha : ∀ i, f i q = 1) :
    ∃ d : H t →+ H t, (∀ x, Fixed K (d x) ∧ NewAt q (d x) ∧ weyl q • d x = s • d x) ∧
      ∀ x, Fixed K x → NewAt q x → weyl q • x = s • x →
        ∑ i, f i • d ((f i)⁻¹ • x) = x := by
  exact Cofree.average_sign t hk hc h3 hq hs hd hf ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H
