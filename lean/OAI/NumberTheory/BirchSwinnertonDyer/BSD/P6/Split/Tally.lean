module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SouleDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Truss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Knob
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Bend.TallyProof

/-!
# Split-period weight determinant
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

open Nat (Primes)
open Common Brand

variable {p : Primes}
local notation "R" => ℤ_[p]

/-- Lift the specialized Soulé cocycle to relative cohomology. If nonzero,
it generates the determinant in the sense of the displayed index length. -/
public theorem sane (hp : p.val ≠ 2) (d : Bool) (t : ℕ)
    (ht : tint (-(t : Branch p)) = d)
    (M : CRep R (GalS ℚ (S p d))) [IsModuleTopology R M] [Module.Finite R M] (e : M ≃ₗ[R] R)
    (actM : ∀ g x, e (M.ρ (GalS.proj ℚ (S p d) g) x) =
      (cyc ℚ p g ^ (1 - (t : ℤ))).val * (χ d g : R) * e x) :
    ∃ w' : M.Pr, (∀ g, e (w'.val (GalS.proj ℚ (S p d) g)) = w p d t g) ∧
      (w' ≠ 0 → M.PrOK ∧ alog p (M.Pr ⧸ Submodule.span R {w'}) = M.shortfall) := by
  exact Bend.at_weight hp (fun i => Z (tint i) i) (fun i => (Z_euler _ _).some)
    (by simpa only [Z_constant hp] using primed hp) d t ht (by rw [← ht]; rfl) M e actM

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
