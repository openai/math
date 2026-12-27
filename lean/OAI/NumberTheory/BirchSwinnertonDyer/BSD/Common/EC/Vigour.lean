module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse.VigourProof

/-!
# Critical non-proportionality

For **any** Kato numerator on a branch (or even an interpolating
cochain with nonzero multiplier in Λ), the two columns
have nonzero wedge. Thus for any ledger in particular, credit really
is a determinant coordinate: full rank at the generic point.

Here it matters that the Kato numerator is singled out by the critical
law, *without* appealing to the positive-value samples. This is useful
in specialization: to test credit (e.g. after dropping from a deformation
to a cyclotomic branch) we can already use that there are surviving
maximal minors. It suffices that some critical value in this branch is
nonzero, with multiplier nonzero on that test,
given by the supply of Rohrlich tests.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {S : Finset Primes} {p : Primes} {τ : Branch p}
    {y : E.cofShape → ℤ} {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}

local notation "R" => Λ p

lemma Verse.mult_zero {d : R}
    (h : E.Verse y p (wind τ) S d 0) (hp : p ∈ S) : d = 0 := by
  exact h.mult_zero_proof hp

lemma Verse.wedge_early {d : R} (hz : E.Verse y p (wind τ) {p} d z) (hd : d ≠ 0)
    (hy : E.Vane (sign τ) y) (hp : p ∈ S) :
    ∃ u, wedge (E.columns S τ y z) u ≠ 0 := by
  by_contra! h
  obtain ⟨k,hk⟩ := E.exists_comm_det p
  obtain ⟨i,hi⟩ : ∃ i, E.mast y τ (axis k) i ≠ 0 := by
    by_contra! hi
    exact hy.mast_axis_ne hk (funext hi)
  let w := E.fare p (wind τ) S • z
  have hc : Coin (E.gear p (wind τ)) (E.mast y τ (axis k) i • w) 0 := by
    refine ⟨w (axis k) i • (fun j => (y j : R)), ?_⟩
    rw [zero_add, post_smul_ring, ← EC.mast]
    funext g j
    specialize h ![(axis k,i),(g,j)]
    rw [wedge_fin_two, sub_eq_zero] at h
    exact h
  have hw : E.Verse y p (wind τ) S d w := (verse_fare hp).mpr (hz.smul _)
  exact mul_ne_zero hi hd (((hw.smul _).coin (continuous_wind τ) hc).mult_zero hp)

lemma Kato.wedge_early (hk : E.Kato S τ y b z) :
    ∃ u, wedge (E.columns S τ y z) u ≠ 0 :=
  hk.crit.verse.wedge_early ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hk.ne)
    hk.vane hk.eligible.mem

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
