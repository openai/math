module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bergy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Bore.Bore

/-!
# Finite-place comparison
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

namespace Strict
open Basin

theorem iceberg (Y : Primary) (p : Nat.Primes) {ι : Type} [Finite ι]
    (b : Module.Basis ι ℚ_[p] (Y.tangent p)) :
    Nonempty (Iceberg Y p b) := by
  exact berg Y p b

theorem sound (B : Basin) {Ω : Finset Nat.Primes} (x : Guarded Ω)
    {p : Nat.Primes} (hp : p ∈ Ω) {Y : Primary} (y : Entry Ω Y)
    (flow : Y.obj.Flow) {ι : Type} [Finite ι]
    {b : Module.Basis ι ℚ_[p] (Y.tangent p)} (ice : Iceberg Y p b) :
    ∃ δ, Sprays B x hp y ice δ ∧ Promise B x hp y ice δ := by
  exact Bore.sound B x hp y flow ice

end Strict
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
