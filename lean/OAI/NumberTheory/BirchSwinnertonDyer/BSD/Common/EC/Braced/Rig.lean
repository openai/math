module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Braced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Portfolios
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Proportion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vigour
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Eligible.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.JacketAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Jacket.Stands

/-!
# Rigidity: standing by critical tests and Euler systems

See `Critical`. Once the relative module has generic rank two,
the normalized class interpolating zero must be zero: it would
have to span (after subtracting a coboundary and over the fraction
field) even the class with a nonzero critical evaluation.

Rank two follows from patching:
* Outside CM apply the cyclotomic theorem with latch, to the bonded
  system from the portfolio; pay over the generic point. (This part
  doesn't require the non-CM hypothesis.)
* For CM go to a reference isogeny representative, applying the
  corresponding theorem instead in two variables to the CM system:
  pay locally at the prime specializing to the cyclotomic line.
  The resulting relation has nonzero LHS by critical interpolation,
  **even specialized**.

This doesn't yet require the primitive-length divisibility.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand Prim
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {y : E.cofShape → ℤ} {h : Γ}

theorem Braced.eq_zero_proof {w : Γ → E.cofShape → Λ p}
    (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0) (hw : E.Braced τ y h 0 w) :
    w = 0 := by
  obtain ⟨d,z,hd,hz⟩ := substantial hy hh
  obtain ⟨A,he,ha⟩ : ∃ A : EC ℚ, E.Isogenous A.toGS ∧ A.Stands τ := by
    by_cases hcm : CM E
    · obtain ⟨A,he,hj,_⟩ := E.cm_jacket hcm
      exact ⟨_,he,(hj p τ).stands⟩
    obtain ⟨S,hs⟩ := E.exists_eligible p
    obtain ⟨D,hm⟩ := hs.model τ
    refine ⟨E,.refl _,S,D,hs,hm,?_⟩
    obtain ⟨u,hu⟩ := hz.verse.wedge_early hd hy hs.mem
    refine (D.volume_ne (L := Fin 2) ?_).mpr ⟨u, ?_⟩
    · simpa [E.card_shape] using hm.size
    obtain ⟨el⟩ := hz.fund hs
    obtain ⟨a,ha,b,hb⟩ := hs.euler_payment hy el hm ⊥ (.latch (E.patch_latch p)) (by
      intro hn
      exact False.elim (p.prop.ne_zero
        (by simpa using congrArg PowerSeries.constantCoeff (Ideal.mem_bot.mp hn))))
    intro hn
    exact mul_ne_zero (show a ≠ 0 from ha) hu (by rw [hb, hn, mul_zero])
  by_contra hn
  obtain ⟨a,b,ha,e⟩ := ha.proportion he hy hh
    (fun _ => hz.toBraced.relative hh) (fun _ => hw.relative hh)
    hz.axis hw.axis hn
  have hv : E.Verse y p (wind τ) {p} (a * d) 0 := by
    simpa [e] using (hz.verse.smul a).add (hw.verse.smul b).neg
  exact mul_ne_zero ha hd (hv.mult_zero (by simp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
