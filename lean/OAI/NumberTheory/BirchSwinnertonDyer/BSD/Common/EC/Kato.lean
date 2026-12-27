module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fare

/-!
# Zeta class on a branch

We work with relative cocycles on the absolute group, and permit
division by a nonzero integer of ℤp. This thus presents a class in
ordinary cohomology after inverting p. (Relative lifts after
inverting p are no extra condition: at c subtract a coboundary
using division by 2.) Our characterization and uniqueness of
the class use **only** the critical interpolation law.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

structure Kato (E : EC ℚ) (S : Finset Primes)
    (τ : Branch p) (y : E.cofShape → ℤ) (b : ℤ_[p]) (z : Γ → E.cofShape → Λ p) : Prop where
  eligible : E.Eligible p S
  vane : E.Vane (sign τ) y
  ne : b ≠ 0
  relative : Relative S (E.gear p (wind τ)) z
  crit : E.Crit y p (wind τ) {p} b z

variable {E : EC ℚ} {S T : Finset Primes} {τ : Branch p} {y : E.cofShape → ℤ} {a b : ℤ_[p]}
variable {z w : Γ → E.cofShape → Λ p}

lemma Kato.mono (h : E.Kato S τ y b z) (hs : S ⊆ T) :
    E.Kato T τ y b z where
  eligible := h.eligible.mono hs
  vane := h.vane
  ne := h.ne
  relative := h.relative.mono hs
  crit := h.crit

lemma Kato.scale (h : E.Kato S τ y b z) (ha : a ≠ 0) :
    E.Kato S τ y (a * b) (algebraMap _ (Λ p) a • z) where
  eligible := h.eligible
  vane := h.vane
  ne := mul_ne_zero ha h.ne
  relative := h.relative.smul _
  crit := h.crit.scale _

lemma Kato.coin (h : E.Kato S τ y b z) (hw : Relative S (E.gear p (wind τ)) w)
    (hc : Coin (E.gear p (wind τ)) z w) :
    E.Kato S τ y b w where
  eligible := h.eligible
  vane := h.vane
  ne := h.ne
  relative := hw
  crit := h.crit.coin (continuous_wind τ) hc

lemma Kato.imprimitive (h : E.Kato S τ y b z) :
    E.Crit y p (wind τ) S b (E.fare p (wind τ) S • z) :=
  h.crit.fare h.eligible.mem

lemma Kato.mast (h : E.Kato S τ y b z) :
    Relative S (E.gear p (wind τ)) (E.mast y τ) :=
  h.vane.mast h.eligible

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
