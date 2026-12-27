module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Positive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SampleIVWind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI

/-!
# Positivity and local vanishing for samples
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open Common Common.Hodge P4

variable (Y : SampleSeed) (n : ℕ)

lemma positive_weights (h : Y.major (n+1)) : (Y.obj n).DRWeights 1 (n+1) := by
  cases Y with
  | tate =>
    exact (Coeff.DRWeights.tate.shift n).mono (by omega) (by omega)
  | ell E =>
    change 2 ≤ n+1 at h
    exact ((ell E).low.effective.drWeights.shift n).mono (by omega) (by omega)
  | rose =>
    exact (Coeff.DRWeights.tate.gauss.shift n).mono (by omega) (by omega)

lemma fixed (h : 0 < n) (p : Nat.Primes) :
    NoCrisFixed (base p) ((Y.obj n).localRep p).V :=
  (Y.windy n (Y.major_succ h) p).here (base p)

lemma h0 (h : 0 < n) (p q : Nat.Primes) :
    Subsingleton ((Y.obj n).atPrime q p).V.invariants :=
  let w := Y.windy n (Y.major_succ h) q
  ⟨fun x y => Subtype.ext (
    (w.fixed_zero (base q) _ x.property).trans
      (w.fixed_zero (base q) _ y.property).symm)⟩

theorem cleanProof (h : Y.major n) : (Y.obj n).Clean := by
  cases n with
  | zero => cases Y <;> simp [major] at h
  | succ n =>
    have z := Nat.zero_lt_succ n
    exact {
      positive p := ⟨_,(positive_weights Y (n+1) (Y.major_succ z)).localRep p⟩
      fixed := Y.fixed (n+1) z
      h0 := Y.h0 (n+1) z
      dual _ q := Y.dual_local n h (base q)
    }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
