module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCanals

/-!
# Screen basin

Special case of the canal construction: a basin covering the inside
of a screen, not leaking beyond a narrow collar. Useful in opening
the exterior vacuum region (ADS rattach).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Ultra ZoomCalc Ell AxK

section
variable [Zoom]

/-- Zone below a screen. -/
def zone (H : KV 3 → K) (l δ : K) : Set (KV 4) :=
  {x | l ≤ srad x ∧ srad x ≤ 3 + H (sdir x) + δ}

/-- Symmetry and control on a fine scale suffice. -/
structure Screen (θ : K) (H : KV 3 → K) (gap : K) : Prop where
  gap_lead : 1000 * K.sqrt θ ≤ gap
  bound (n) : n ⬝ᵥ n = 1 → |H n| ≤ 0.01
  axial (n z) : n ⬝ᵥ n = 1 → H (ksp (rot z (ktx 0 n))) = H n
  even (n) : n ⬝ᵥ n = 1 → H (-n) = H n
  lifts : LiftsOn H {n | n ⬝ᵥ n = 1}
  osc (x y : KV 4) : |srad x - 3| ≤ 0.5 → y ∈ cube x (K.sqrt θ) →
    |H (sdir y) - H (sdir x)| ≤ gap / 10

end

class ScreenTheory : Prop where
  behind [Zoom] {h θ : K} {hr θr : Hy ℝ} {H : KV 3 → K}
      {l₁ l₂ δ₁ δ₂ gap : K} :
    Scales h θ hr θr → (∀ r : ℝ, 0 < r → h < K.real r) → Screen θ H gap →
    2.61 ≤ l₁ → gap ≤ l₂ - l₁ → l₂ ≤ 2.8 →
    -0.01 ≤ δ₁ → gap ≤ δ₂ - δ₁ → δ₂ ≤ 0.01 →
    ∃ W : Hy (Set (V 4)), Ev (Basin hr θr W (terminus W)) ∧
      zone H l₂ δ₁ ⊆ kernel W ∧ hull W ⊆ zone H l₁ δ₂

  ev_subset [Zoom] {W W' : Hy (Set (V 4))} :
    Ev (Region W) → Ev (∀ t, Set.MapsTo (Ax.shiftT t) W' W') →
    hull W ⊆ kernel W' → Ev (W ⊆ W')

export ScreenTheory (behind ev_subset)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
