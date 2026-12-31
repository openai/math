module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Colors
public import OAI.NumberTheory.Langlands.PairHeart
public import OAI.NumberTheory.Langlands.Stock.Exterior
public import OAI.NumberTheory.Langlands.ScaleDef

/-!
# Reels and colors for a cup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Bow x} {w : Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open Fock

/-- Colors and reels before passing to the heart.
`tint l σ` acts by a palette permutation followed by relocating
palette labels along `l`, the latter not affecting readings. -/
structure Lyre (c : Cup r) where
  tint : (ℕ ↪ ℕ) → DyeIndex → (c.C.Obj ⥤ c.C.Obj)
  reels : Stock.Tandem (warehouse p) → Reel (rainbow p).wired c.C.triCat

namespace Cup

/-- Allowed pair price. -/
def Seat (c : Cup r) (Q : Price c.C.triCat) : Prop :=
  ∃ (t : Zone F) (k : ℝ), 0 < k ∧ ∃ θ, Q = (c.priceC t).scale k θ

end Cup

namespace Lyre

variable {p} {c : Cup r} (l : Lyre p c)


structure Tuned : Prop where
  projects {Q} : c.Seat Q → ∀ s, (l.reels s).Projects Q (len _)
  tint {Q} : c.Seat Q → ∀ n σ, Q.Display Q (l.tint n σ)
  fresh {t g k} : IsCharge g → (∀ X, |g X| ≤ k * (c.priceP t).mass X) →
    ∀ n σ i X, g ((c.u i).ob ((l.tint n σ).obj X)) = g ((c.u (i * σ)).ob X)
  good {Q} : c.Seat Q → ∀ {f k}, 0 ≤ k →
    IsCharge f → (∀ X, |f X| ≤ k * Q.mass X) → GoodReading (len _) l.reels Q f k
  pair {Q} : c.Seat Q → ∀ (e : Stock.Exterior (warehouse p)) (h f),
    (reelDuo (len _) l.reels e.pair Q h f).Pairable

end Lyre

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
