module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Systems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Vice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Balance


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open Common Brand Patch Comparator.Kato
open BSDSpec.Kato (lift)
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {E : EC ℚ} {S : Finset Primes}
variable {W : WeierstrassCurve ℤ} (c : Chart E W p) (Z : c.Systems)
variable {e : ℤ}

local notation "Y" => c.R.F.y e
local notation "X" => c.R.F.X e

/-- Branch projection of the zeta cocycle. -/
def entry (i : Lane p e) : Γ → E.cofShape → Λ p :=
  rinse (c.T.cut i.val) (Z.z (lift X))

lemma entry_kato (hs : E.Eligible p S) (i : Lane p e) :
    E.Kato S i.val Y (2*Z.b) (entry c Z i) := by
  rcases i with ⟨τ,rfl⟩
  exact c.kato hs τ Z

/-- Primitive norm formula, at arbitrarily high levels. -/
theorem norm_test (hs : E.Eligible p S) (sign : e = 1 ∨ e = -1)
    {d : ℤ_[p]} (ne : d ≠ 0)
    {x : Lane p e → Λ p} {D : Lane p e → Screen (Λ p) (Γ × E.cofShape)}
    (ledger : ∀ i : Lane p e, E.Ledger S i.val Y (D i) (d*(2*Z.b))
      (algebraMap _ (Λ p) d • entry c Z i) (x i)) :
    NormTest x (d*(2*Z.b)) := by
  have hz := ((c.base.mem_Z _).mp (Z.mem (lift X))).1
  apply Ferry.Plan.norm_test (R := c.R) (pin := c.pin) (D := c.T) (S := S) (z := Z.z (lift X))
  refine ⟨hs,sign,mul_ne_zero ne (mul_ne_zero two_ne_zero Z.ne),hz.2,hz.1,Z.rule X,fun i => ?_⟩
  have g := ledger i
  exact ⟨g.kato.vane.mast hs,g.kato.relative.smul _,_,g.model,g.credit⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
