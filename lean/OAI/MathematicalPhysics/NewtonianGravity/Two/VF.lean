module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Scattering
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.BVPData
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Stable
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Sound
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Certificate
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.BVP
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Far
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Extend
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Scattering

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF
open Geo Euler Filter

/-- The finite verification: the validation tests (including
for strict inclusion) succeed, on the closed rectangle. -/
public theorem verified {m y : ℝ} (hm : m ∈ Set.Icc 0 (1 / 2)) (hy : y ∈ Set.Icc 0 1) :
    ∃ b : BVP, b.Valid (model m y).lift :=
  Checker.verified Checker.certificate hm hy

/-- Result of the finite verification and its analysis: Euler sweep
with density sign change, on the closed rectangle. -/
public theorem sweep : ValSpec := by
  intro m hm y hy
  obtain ⟨b, hb⟩ := verified hm hy
  exact hb.solves (model_stationary hm hy)

/-- From the verified crossing and §J and §R inputs, get genuine
fold seeds at small spin. -/
public theorem spec (f : FrameSpec) : Spec := by
  intro S σ hg hm hσ l r
  have g := f.frame hm.pos
  have c := crosses sweep hm f
  have sm := persists c g hg hσ l
  filter_upwards [attach hg hσ r sm] with R h
  filter_upwards [h] with n w
  exact extend (hσ.pos n).ne' w

/-- The verified-fold lemma. -/
public theorem scatteringFold (e : Euler.Spec) : ScatteringFold :=
  scattering_of_crossing e.frame (stableSpec e) (fun hm =>
    crosses sweep hm e.frame)

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
