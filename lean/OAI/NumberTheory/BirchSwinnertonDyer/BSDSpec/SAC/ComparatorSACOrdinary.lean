module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSensors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Matchbook
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint.Across

/-! Tickets with ordinary laws. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

theorem Ordinary.lawsAll {u} (J : P2.Joint u) (hf : J.Full) (r : Tickets)
    (v : Ultrafilter ℕ) (hv : v.toFilter ≤ Filter.atTop) :
    Ordinary.Laws v weights (jets J r) := by
  exact Ordinary.laws r (J.across hf ⟨v,hv⟩) (hf.across _)

theorem ordinary {u} (J : P2.Joint u) (hf : J.Full) :
    ∃ r : Tickets, ∀ v : Ultrafilter ℕ, v.toFilter ≤ Filter.atTop →
      Ordinary.Laws v weights (jets J r) := by
    obtain ⟨r⟩ := tickets_exist
    exact ⟨_, Ordinary.lawsAll J hf r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
