module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Systems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Parity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Norm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Crosslink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cleared
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Final

/-!
Both tests in tandem for P8. Uses P7 via Shuttle.Norm.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Comparator.Kato Shuttle

variable {E : EC ℚ} {p : Primes}

/-- In any choice of models on all branches of a parity,
produce primitive determinant coordinates for the system. -/
private lemma primitives {W : WeierstrassCurve ℤ} (c : Chart E W p) (Z : c.Systems)
    {S : Finset Primes} (hs : E.Eligible p S) {e : ℤ} (sign : e = 1 ∨ e = -1)
    {D : Lane p e → Screen (Λ p) (Γ × E.cofShape)}
    (hd : ∀ i : Lane p e, Model S (E.gear p (wind i.val)) (D i)) :
    ∃ d : ℤ_[p], d ≠ 0 ∧ ∀ i : Lane p e, ∃ h,
      E.Ledger S i.val (c.R.F.y e) (D i) (d*(2*Z.b)) (algebraMap _ (Λ p) d • entry c Z i) h ∧
      Associated (algebraMap _ (Λ p) (d*(2*Z.b))) h := by
  obtain ⟨d,ne,ledger⟩ := book _ _ D _ (entry_kato c Z hs) hd
  choose x g using ledger
  have n := norm_test c Z hs sign ne g
  refine ⟨d,ne,fun i => ⟨_,g i,?_⟩⟩
  let k := i.val.val + 2 * period p
  have high : 2 ≤ k := by have := period_pos p; omega
  have branch : (k : Branch p) = i.val := by simp [k]
  apply n.pinch i (weight p k)
  apply associated_of_norm.mp
  simpa using (E.parity p).power (g i).window k high branch

/-- Generation at every branch, in any model, using a given zeta system. -/
theorem generates_tandem {W : WeierstrassCurve ℤ} (c : Chart E W p) (Z : c.Systems) :
    E.Generating p := by
  intro S τ y a w hw M hM
  choose D hd using fun i : Lane p (sign τ) => hw.eligible.model i.val
  obtain ⟨_,_,paid⟩ := primitives c Z hw.eligible (sign_cases τ) hd
  obtain ⟨_,g,h⟩ := paid ⟨τ,rfl⟩
  exact g.widens h hw hM

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
