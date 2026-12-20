module
public import OAI.NumberTheory.EllipticRank.FQ.ShelfSpace
public import OAI.NumberTheory.RankCircuits.WBase

import OAI.NumberTheory.RankCircuits.EC.Extend

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Space
open OAI.NumberTheory.RankCircuits Cardinal
set_option synthInstance.maxSize 4096

variable {n : ℕ}

theorem cp (p : Nat.Primes) : Space (n+1) (Cp p) := by
  unfold Space
  rw [EC.mk_Cp, ← mk_real]
  exact real

theorem ainf (p : Nat.Primes) : Space (n+2) (Ainf p) :=
  inj (fun x i => W.ghost i x) (.arrow .countable (cp p)) fun _ _ h => W.ext (congrFun h)
