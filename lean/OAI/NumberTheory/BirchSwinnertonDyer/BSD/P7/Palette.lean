module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open NumberField

open P2

/-- Colors per side, indexed by a fixed type. -/
structure Colors (F : Level) (I : Type) (C : ℝ) where
  idx : Type
  [fintype : Fintype idx]
  color : I → idx → F.G
  inj : ∀ i, Function.Injective (color i)
  dense : Nat.card F.G ≤ C * Nat.card idx

attribute [instance] Colors.fintype

/-- Assignments at a single scale. -/
structure Palette (p : Plan) (n : ℕ) (C : ℝ) where
  bad : Finset Nat.Primes
  bad_card : bad.card ≤ C * p.B n
  val : Nat.Primes → 𝓞 p.E
  zero : ∀ q ∈ bad, val q = 0
  bound : ∀ (q : Nat.Primes) (j : InfinitePlace p.E), j ((val q : 𝓞 p.E) : p.E) ≤ C * (q : ℝ) ^ p.α j

  F : Level
  disc : F.logRootDisc ≤ C * p.B n
  unram : ∀ q, q ∉ bad → F.Unram q
  chi : F.G →* (p.W (p.M n))ˣ
  cyclo : ∀ q, q ∉ bad →
    (chi (F.res (ratPlace q).arithFrob) : p.W (p.M n)) = q.val

  col : F.G → Fin p.r → p.W (p.M n)
  pick : F.G → Fin p.r → p.W (p.M n)
  pick_dot : ∀ g, pick g ⬝ᵥ col g = 1
  row : F.G → Fin p.r → p.W (p.M n)
  dot : ∀ q, q ∉ bad → ∀ g h,
    IsConj (F.res (ratPlace q).arithFrob) (g⁻¹*h) →
    row h ⬝ᵥ col g = p.wd _ (val q)

  src : Colors F (Fin p.N) C
  snk : Colors F (Fin p.r) C
  parity : ∀ i z j, p.t _ ∣ row (snk.color i z) j - (if j = i then 1 else 0)
  spread : Spread (p:=p) (n:=n) (fun y => col (src.color y.1 y.2))
  aug : ∀ y i, spread.aug y i =
    p.red (p.b_le_M n) (↑((chi (src.color y.1 y.2))⁻¹)) ^ (i : ℕ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
