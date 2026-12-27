module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Defs

/-!
# Arithmetic prices of central values

Small interface for use especially in proof-path separations.
The input `Prices` holds for every A. In dimension one there is
a proof not using the general signed coefficient theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open CategoryTheory BSDSpec.Conductor

structure Prices (A : AV ℚ) : Prop where
  sound {q : Nat.Primes} {n : ℕ} (χ : Character q n)
      (hg : A.GoodAt (ratPlace q)) : χ.Sound A.spec
  /-- Bottom layer rank. -/
  ne {q : Nat.Primes} (p : Nat.Primes) (χ : Character q p.val)
      (hg : A.GoodAt (ratPlace q)) :
    χ.V A.spec ≠ 0 ↔ (A.bc (algebraMap ℚ (K q p.val))).rank = A.rank
  /-- Valuation at bottom layer. -/
  layer {q : Nat.Primes} (p : Nat.Primes) (χ : Character q p.val) [Places (K q p.val)]
      (hg : A.GoodAt (ratPlace q)) (iso : A.toGS ≅ A.dual.toGS) (cu : A.ComponentUnit p.val)
      (nt : ∀ x : A.pts (K q p.val), p.val • x = 0 → x = 0)
      (hz : χ.V A.spec ≠ 0) :
    ∃ v : ℚ, χ.V A.spec = v ∧
      padicValRat p.val v + padicValNat p.val (Nat.card A.Sha) = (A.rank : ℤ) +
        padicValNat p.val (Nat.card (A.bc (algebraMap ℚ (K q p.val))).Sha)
  /-- Rank over consecutive layers. -/
  ne_over {q : Nat.Primes} (p : Nat.Primes) (a : ℕ)
      {m n : ℕ} (hm : m = p.val ^ a) (hn : n = p.val ^ (a+1))
      (χ : Character q n) (hg : A.GoodAt (ratPlace q)) :
    χ.V A.spec ≠ 0 ↔
      (A.bc (algebraMap ℚ (K q n))).rank = (A.bc (algebraMap ℚ (K q m))).rank
  clean {q : Nat.Primes} (p : Nat.Primes) (a : ℕ)
      {m n : ℕ} (hm : m = p.val ^ a) (hn : n = p.val ^ (a+1))
      (χ : Character q n) [Places (K q m)] [Places (K q n)]
      (hg : A.GoodAt (ratPlace q)) (iso : A.toGS ≅ A.dual.toGS) (cu : A.KillsComponents 1)
      (nt : IsAddTorsionFree (A.pts (K q n))) (hz : χ.V A.spec ≠ 0) :
    let B := A.bc (algebraMap ℚ (K q m))
    let C := A.bc (algebraMap ℚ (K q n))
    χ.V A.spec * Nat.card B.Sha = (p.val : ℂ) ^ B.rank * (Nat.card C.Sha : ℂ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
