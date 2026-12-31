module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.System.Propagation
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Diagram
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Decoded
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Entropy
import OAI.MathematicalPhysics.NewtonianGravity.Volumes
import OAI.MathematicalPhysics.NewtonianGravity.One
import OAI.MathematicalPhysics.NewtonianGravity.Four

/-!
# Paper V: Newtonian explosions and superlinear escape in the semiclassical limit

* `Propagation`: semiclassical theorems independent of the results of Papers I–IV.
* Here: applications (thresholds, entanglement, computability).
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open Filter Topology MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Both Newtonian threshold theorems at once. -/
theorem newtonianThresholds : Gravity.Thresholds :=
  Gravity.thresholds One.thresholds fun S => ⟨S.finiteTheory, S.longTheory⟩

/-- Collision nullity (Newtonian, ambient). -/
theorem collisionNullity : Gravity.CollisionNullity :=
  fun hm => hm.volume_collision_eq_zero

/-- Introductory limits diagram (Newtonian). -/
theorem limitsDiagram {n d : ℕ} (P : Gravity (Fin n) d E) {μ : ProbabilityMeasure (E × E)}
    {ψ : ℝ → State E} (hac : μ.toMeasure ≪ volume)
    (hi : Tendsto (fun h => husimi h (ψ h)) (𝓝[>] 0) (𝓝 μ)) :
    P.Diagram μ ψ :=
  Gravity.diagram collisionNullity newtonianThresholds P.system.finiteTheory hac hi

variable (E)

/-- Decoded measurements and simultaneous limits. -/
theorem decodedMeasurements : Decoded.Theory E :=
  Decoded.theory Four.Results.laws
    newtonianThresholds.physicalFinite System.historyTheory

/-- Shared information and particle entanglement, including pure product launch
example and the lower bound for approximation by sums of products. -/
theorem entanglementTheorem : Entropy.Theory :=
  Entropy.theory Four.Results.signed newtonianThresholds.physicalFinite

/-- Theorem 13.1: mass at infinity and detector errors. -/
theorem detectors : Detectors.DetectorTheory E :=
  Detectors.detectorTheory System.historyTheory Four.Results.detector
    newtonianThresholds.physicalFinite

/-! ## Six equal masses: Gaussian initial law -/

namespace Example

/-- Detection at time one. -/
theorem detection : DetectionExample :=
  detectionExample (detectors _)

/-- In particular `entanglement.product` gives pure tensor states with
the required classical launch law (`launch` definitionally `gaussianLaw 6 3`),
zero entanglement initially, and divergence at nonzero times. -/
theorem entanglement : Entropy.Results gravity :=
  entanglementTheorem ⟨le_rfl, setup.dim, rfl⟩

/-- Entropy divergence and detection for every pure family with this classical limit. -/
theorem gaussianPure (v : ℝ → Wave Space) (hv : ∀ h, ‖v h‖ = 1)
    (hi : Tendsto (fun h => husimi h (Ensemble.pure (v h) (hv h))) (𝓝[>] 0)
      (𝓝 (gravity.embedLaw launch))) :
    Entropy.EntropyDiverges gravity v ∧
    Detected (fun h => gravity.system.evolve h 1 (Ensemble.pure (v h) (hv h))) := by
  refine ⟨entanglement.entanglement hv ⟨⟨.lab, rfl, ?_⟩, hi⟩, detection _ hi⟩
  rw [Gravity.normalized, show gravity.mass.total = 1 from setup.total, inv_one, one_smul]
  exact experiment.density

end Example
end OAI.MathematicalPhysics.NewtonianGravity.Five
