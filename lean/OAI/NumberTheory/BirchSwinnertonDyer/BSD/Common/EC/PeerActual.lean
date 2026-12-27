module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Peer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import Mathlib.Analysis.Analytic.Order
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PeerTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Corner


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

theorem twin_orders (E : EC ℚ) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    ∃ T, E.Twin T ∧ analyticOrderAt T.entireL 1 = j := by
  exact (E.twin_except E j hj).imp fun _ h => ⟨h.1,h.2.1⟩

theorem peer_except (E F : EC ℚ) :
    ∃ T, E.Twin T ∧ T.rank = 0 ∧ ¬ T.Isogenous F.toGS := by
    obtain ⟨T,i,h,n⟩ := E.twin_except F 0 (.inl rfl)
    rw [Nat.cast_zero, (T.entireL_differentiable.analyticAt _).analyticOrderAt_eq_zero] at h
    exact ⟨T,i,T.rank_zero_corner h,n⟩

theorem peer (E : EC ℚ) : E.HasPeer := by
  obtain ⟨T,i,h,_⟩ := E.peer_except E
  exact ⟨T,i,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
