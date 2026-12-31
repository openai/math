module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# Rehearsing a source passage

The approximate-solution hypothesis for negligible final state
results in `Kernel.Terminal` ([V] I2.2 / M3.5). For the WKB
criterion to attain this hypothesis see `Kernel.Through`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Aug Focus ER Set
variable {c : Source.Config}

/-- Pull back the acceleration (as complex tensor) by the fixed aligning map. -/
def pull (p : Play c) (f : Field) : Field := fun x i =>
  ⟨pullTen p.phi (fun y j => (f y j).re) x i, pullTen p.phi (fun y j => (f y j).im) x i⟩

/-- For testing at the axis, approach strictly from below. -/
def under (D : Drum) (δ t : ℝ) : X 4 := X.cons t (D.o + X.cons (-δ) 0)

/-- We rehearse with a complex approximate wave `u` in aligned coordinates,
moderate through order W with negligible residual. `f` is the prescribed
lab-frame force; it enters via tensor pullback. We take `u` zero near both
ends, and require axial tapes to be negligible when paired against
compactly supported interior time tests with subpower symbol estimates.
Here all conditions can be verified without computing on the wedge
boundary itself: we test from below, at positive negligible offset. -/
structure Rehearsal (D : Drum) (K : Scale) (a b : ℝ) (p : ℋ (Play c))
    (f u : ℋ Field) : Prop where
  smooth (x : ℋ (X 4)) : Ev (x ∈ interior D.wedge ∧ x 0 ∈ Icc a b) → UCAt c.W u x
  size (x : ℋ (X 4)) : Ev (x ∈ interior D.wedge ∧ x 0 ∈ Icc a b) →
    ∀ w : List (Fin 4), w.length ≤ c.W → K.Modt (pds w u x)
  residual (x : ℋ (X 4)) : Ev (x ∈ interior D.wedge ∧ x 0 ∈ Icc a b) →
    K.Negl (forward (eqn p) u x - pull p f x)
  endpoints : ∃ ε > 0, Ev (∀ x ∈ interior D.wedge, x 0 ∈ Icc a b →
    (x 0 ≤ a + ε ∨ b - ε ≤ x 0) → u x = 0)
  quiet (δ : ℋ ℝ) : Ev (0 < δ) → K.Negl δ →
    ∀ w : List (Fin 4), w.length < c.W → ∀ z : ℋ (ℝ → ℂ),
    Ev (tsupport z ⊆ Ioo a b) → (∀ t : ℋ ℝ, K.g.Sym ⊤ z t 1 1) →
    K.Negl (∫ t : ℝ, z t • pds w u (under D δ t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
