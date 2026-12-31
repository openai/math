module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoHomothetyBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLCalc

-- internal

/-!
# Scaling initial data on a manifold

Covariance of local regularity and constraints, at finite Sobolev or smooth
level. Used for the closed Cauchy surface construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

variable {P : Type} {n : ℕ}

theorem Chart.metric_smul (e : Chart n P) (a : ℝ) (g : P → Mat n) :
    e.metric (a • g) = a • e.metric g := by
  funext x
  exact Mat.smul_pull _ _ _

namespace CData

variable {M : Atlas 3} {Λ : ℝ} {J : ℕ∞} {d : CData M} {c : ℝ}

theorem Valid.scale (h : Valid M Λ J d) (hc : 0 < c) :
    Valid M (Λ / c ^ 2) J (d.scale c) := /-impl-/ by
  refine ⟨fun p hp => (h.pos p hp).smul (pow_pos hc 2),
    fun p hp => (h.symm p hp).smul c, ?_, ?_, ?_⟩ <;>
    intro e he x hx <;>
    simp only [fst_scale, snd_scale, Chart.metric_smul]
  · exact (h.hreg e he x hx).const_smul _
  · exact (h.kreg e he x hx).const_smul _
  · exact (h.constraints e he x hx).scale hc.ne'

theorem Valid.scale_inv (h : Valid M Λ J d) (hc : 0 < c) :
    Valid M (c ^ 2 * Λ) J (d.scale c⁻¹) := by
  rw [mul_comm, ← div_inv_eq_mul, ← inv_pow]
  exact h.scale (inv_pos.mpr hc)

end CData

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
