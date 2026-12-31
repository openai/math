module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.OAverageSync

/-!
# Single-axis symmetry for general clock relations

As in `Sync`, but the clock relation is allowed to be a general one
that preserves the mean. It can be useful to include multiple lifts
in the relation, in which case any matched pair of profiles already
has some periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

@[expose] public section

open ZoomCalc Avg

section

variable [Zoom] {i : Type} [Finite i]

def PhaseMean (R : Clock i → Clock i → Prop) : Prop :=
  ∀ (L : KC →ₗ[K] KC) {f g : Clock i → KC}, Lifts f →
    (∀ ⦃θ θ'⦄, R θ θ' → g θ' = L (f θ)) →
    integralZ unitZ g = L (integralZ unitZ f)

structure DeviceLink (φ : Map) (Y : Port) (c : K) (R : Clock i → Clock i → Prop)
    (Ω Ω' : Port) (B B' : Guard i) (D D' : Device i) : Prop where
  χ ⦃z⦄ : z ∈ Y → D'.χ (φ.lift c z) = φ.scalar (D.χ z)
  M ⦃z⦄ : z ∈ Y →
    Matrix.of (fun j k => D'.M j k (φ.lift c z)) = φ.mat (Matrix.of (fun j k => D.M j k z))
  J {f f'} : Suitable Ω B f → Suitable Ω' B' f' →
    WaveMatch φ Y c R 2 f f' →
    WaveMatch φ Y c R 1 (D.J f) (D'.J f')

variable {σ : Type} [Finite σ]

structure AxisLink (φ : Map) (Y : Port) (c : K) (R : Clock i → Clock i → Prop)
    (π : Equiv.Perm σ) (D : Set (MI σ)) (U U' : Device i) (H H' : Series σ (OP i)) : Prop where
  gen (ℓ) : InSync π D (WaveMatch φ Y c R 1) (U.gen H ℓ) (U'.gen H' ℓ)
  flux (ℓ) : InSync π D (PhaseMatch φ Y c 2) (flux H (U.gen H) ℓ) (flux H' (U'.gen H') ℓ)
  gain : InSync π D (PhaseMatch φ Y c 2) (gain H (U.gen H)) (gain H' (U'.gen H'))

end

class LinkTheory : Prop where
  sync [Zoom] {σ i : Type} [Finite σ] [Finite i]
    {U U' : Device i} {H H' : Series σ (OP i)}
    {S Ω w ε B Q} {S' Ω' w' ε' B' Q'} {φ Y c R π D} :
    PhaseMean R →
    U.Session S Ω w ε B Q H →
    U'.Session S' Ω' w' ε' B' Q' H' →
    Coverage π D S S' →
    PhaseDomain φ Y c Ω Ω' →
    DeviceLink φ Y c R Ω Ω' B B' U U' →
    InSync π D (WaveMatch φ Y c R 2) H H' →
    AxisLink φ Y c R π D U U' H H' ∧
      InSync π D (PhaseMatch φ Y c 2) (U.turn H) (U'.turn H')

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
