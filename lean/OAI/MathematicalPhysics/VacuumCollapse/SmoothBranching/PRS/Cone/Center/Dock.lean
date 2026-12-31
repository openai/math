module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.CenterBerth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Weight.CenterRamp

/-!
# Vacuum station with core

See `Berth` for the gas side and `Engine` for the tests of solvability.
Here `Dock` declares a core asymptotic to a given station at infinity; in
particular, in place of extending the station self-similarly one can fit it
to a regular interior. At zero, the other end of the punctured cylinder, the
metric tends to a flat constant, with remainder controlled in a weighted norm.

This regularity at zero is paid for **in advance**: one can reserve high
order in the power independently of how many derivatives are currently
available. This is useful for later upgrades. And one reserves the necessary
high-frequency rate on the left (flat) end with that power. The rate on the
station is not part of the definition.

An essential feature for using the core amid other splices is the density
test at a weight with pure power left behavior, constant at infinity; it
corresponds to density of PRS I.G, here formulated on the spacetime
gauge-fixed operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Engine Render Cyl Ultra Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Weighted pattern in canonical gauge. -/
def clean (Ω : Weight) (g : Tensor) : Pattern :=
  Pattern.vac g (WDZ.block g Ω.omega) Ω

structure Tenant (budget k : ℕ) (A : Tensor) (Ω : Weight) (σ : ℝ)
    (g gL : Tensor) : Prop where
  final : Ω.Final σ
  tariff : budget < σ
  flat : IsFlat gL
  left : Good gL
  slant : Slant budget (Weight.ofPerm σ) gL
  twist (p : ℕ) : 0 < p → TwistDense (vacMode 2) p (clean (Weight.ofPerm σ) gL)
  mem : (cdGauge k).mem g
  join : (cdGauge k).mem (Ω.val⁻¹ • (g - gL))
  right : Tendsto (g - A) (comap rad atTop) (𝓝 0)
  good : Good g
  vac : grav g = 0
  dense : CompactDense (vacMode 2) (clean Ω g)

/-- The station has an attached core. -/
def Dock (budget k : ℕ) (A : Tensor) : Prop :=
  ∃ Ω σ g gL, Tenant budget k A Ω σ g gL

variable {budget budget' k k' : ℕ} {A : Tensor}

theorem Tenant.mono {Ω : Weight} {σ : ℝ} {g gL : Tensor}
    (h : Tenant budget k A Ω σ g gL) (hb : budget' ≤ budget) (hk : k' ≤ k) :
    Tenant budget' k' A Ω σ g gL :=
  { h with
    tariff := (Nat.cast_le.mpr hb).trans_lt h.tariff
    slant := h.slant.of_le hb
    mem := h.mem.imp fun _ h => CdBall.lower h hk
    join := h.join.imp fun _ h => CdBall.lower h hk }

theorem Dock.mono (h : Dock budget k A) (hb : budget' ≤ budget) (hk : k' ≤ k) :
    Dock budget' k' A :=
  let ⟨_,_,_,_,h⟩ := h
  ⟨_,_,_,_,h.mono hb hk⟩

/-- A persistence lemma for retaining compact-source density at the stage
of upgrading a dock. Such "memory" of density is also used internally on
the gas side of the core argument. -/
class MemoryAPI : Prop where
  remember {p k : ℕ} {i : Hy ℤ} {P : Hy Pattern} :
    Stock (vacMode 2) p k i P → Ev (WDZ.Robust P.g) → Ev (∀ e, P.gas e = 0) →
    Ev (CompactDense (vacMode 2) P)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center
