module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tidy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.BoundImpl.BoundImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSplit

/-!
# Bounded denominators (local)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open GF
open scoped LaurentSeries

theorem tidy_q (q : Nat.Primes) {f : F} (h : f.Hol)
    {d : ℕ} {s : ℂ⸨X⸩} (hs : f.mer.HasQ d s) :
    Tidy q s := by
  exact BoundImpl.tidy q h hs

theorem fraction_q (q : Nat.Primes) {f : F}
    {d : ℕ} {s : ℂ⸨X⸩} (hs : f.mer.HasQ d s) :
    ∃ x : DiskFrac q, DiskFrac.complexLaur x = s := by
  exact BoundImpl.fraction q hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
