module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Statement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Proof

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
open Ad.RS

variable {X : Type} [TopologicalSpace X] [Surface X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type} [Fintype ι]
  {K M r F a : ℝ} {d : ι → ℕ}

theorem recover {H : Config X ι} (hc : ConnectedHarnack H K)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hr : 0 < r) (hr' : r ≤ 1)
    (hF : 1 ≤ F) (ha : 1 ≤ a)
    (hd : ∀ i, a ≤ d i) (hd' : ∀ i, (d i : ℝ) ≤ M * a)
    (o : ι) (k : ℕ) (hk : (k : ℝ) ≤ F * M * a) :
    ∃ s : ι → ℕ, ∑ i, s i = ∑ i, d i ∧
      (k ≤ s o ∨ s o = ∑ i, d i) ∧
      Recovers H r d s (fee K M r * F^2 * a) := by
  exact recover_proof hc hK hM hr hr' hF ha hd hd' o k hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
