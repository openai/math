module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM

/-!
# Initial data completion for the Einstein wave reduction

Prescribe on a slice the lapse, shift and spatial metric of the rescaled metric.
Also prescribe a second fundamental form in rescaled units (that is,
the physical second fundamental form divided by exp(ℓ)).
The wave gauge constraint then determines all ten coordinate velocities.

Thus we use:
* `pack (Mat.adm N β h)` for the value, temporal if `N>0`, h positive definite;
* `velocity` for the velocity.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

/-- Second fundamental form in rescaled units. -/
def sliceK (g : Ten ℝ) (p : Four (Ten ℝ)) (a : Aux ℝ) : Mat 3 :=
  Mat.lapse (unpack g) • Mat.slice (unpack
    (Raw.gamma (invTen g) (Raw.physD g p (Raw.z a)) 0))

/-- Velocity from slice data; a pointwise function of g, spatial derivatives dg,
desired k (rescaled units), and auxiliary fields a.
First the spatial-spatial components are set by k; the remaining four
are fixed using the symbol of C. -/
def velocity (g : Ten ℝ) (dg : Fin 3 → Ten ℝ) (k : Mat 3) (a : Aux ℝ) : Ten ℝ :=
  let v := pack (Mat.adm 0 0
    ((2 * Mat.lapse (unpack g)) • (k - sliceK g (Fin.cons 0 dg) a)))
  v - (2 * normalizer g) • Raw.symMul dtCov (Raw.C g (invTen g) (Fin.cons v dg) a)

def sliceVelocity (g : X 3 → Ten ℝ) (k : X 3 → Mat 3) (a : X 3 → Aux ℝ)
    (x : X 3) : Ten ℝ :=
  velocity (g x) (fun i => pd i g x) (k x) (a x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
