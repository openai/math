module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CarrierImpl

/-!
# Carrier projector

Arithmetic sections of the scalar system at the docked reference twist.
The inclusion into the ordinary reference box exhibits these as a
summand; a carrier projector is a choice of corresponding idempotent.
Though not unique it is possible to arrange product compatibility
and a tame bound. Here we give its real realization at each parameter
and the elementary fusion rules.

The actual placement action on the carrier will be characterized by
equivariance of the inclusion; we don't claim equivariance for this
projector itself.
-/

-- intentionally not exposing
public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

open _root_.CategoryTheory CategoryTheory P6.Motion P3.Vol

/-- Carrier projector. Use on zones only. -/
noncomputable def p (C : Context) (s : Finset ℝ) (k : ℝ → Dock) : End C.R.W.arch := by
  exact CarrierImpl.project C s k

theorem p_empty (C : Context) (k : ℝ → Dock) : C.p ∅ k = 1 := by
  exact CarrierImpl.empty C k

namespace Zone

variable {C : Context} {s z : Finset ℝ} (h : C.Zone s)
include h

theorem p_mem (k : ℝ → Dock) : C.p s k ∈ C.RS s := by
  exact CarrierImpl.mem h k

-- Zone hypotheses intentionally retained (projector API only on zones),
-- even when not needed with the particular choice made.
omit h in
theorem p_congr : (h : C.Zone s) → ∀ {k k' : ℝ → Dock},
    (hk : Set.EqOn k k' (s : Set ℝ)) → C.p s k = C.p s k' :=
  fun _ {_ _} hk => CarrierImpl.congr C hk

theorem p_mul : (hz : C.Zone z) → (k : ℝ → Dock) →
    C.p s k * C.p z k = C.p (s ∪ z) k :=
  fun _ k => CarrierImpl.mul h k

theorem p_idem (k : ℝ → Dock) : C.p s k * C.p s k = C.p s k := by
  simpa using h.p_mul h k

theorem p_full : C.p s (fun _ => Dock.full) = 1 := by
  exact CarrierImpl.full h

theorem p_ne_zero (k : ℝ → Dock) : C.p s k ≠ 0 := by
  exact CarrierImpl.ne_zero h k

theorem p_weight {I : Type} (u : I → ℝ) (k : I → ℝ → Dock) :
    Weight u (fun _ => 0) (fun i => C.p s (k i)) := by
  exact CarrierImpl.weight h u k

end Zone
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
