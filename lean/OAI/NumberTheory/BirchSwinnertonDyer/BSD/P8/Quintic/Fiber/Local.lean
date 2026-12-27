module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.LocalImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open BSD.Common

variable (p : Nat.Primes) (F : EC ℚ) (c : Chart (Ω ℚ_[p]))
  (ht : F.tamagawa (ratPlace p) = 1)
include ht

theorem trace_local
    (hc : p.val = 11 →
      Nat.card ((F.locAV (ratPlace p)).special.pts (LocalRes ℚ_[p])) = 8)
    (x : F.pts ℚ_[p]) :
    ∃ y : Tuple F (Ω ℚ_[p]), ∑ i, y i = F.extend ℚ_[p] (Ω ℚ_[p]) x ∧
      ∀ g : GalAbs ℚ_[p], c.act c (onQ g) y = y := by
  exact Local.local_trace p F c ht hc x

theorem quadratic_local
    (h2 : p.val ≠ 2) (s : Signed F) : Solves c (quadratic s c) := by
  exact Local.local_quadratic p F c ht h2 s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
