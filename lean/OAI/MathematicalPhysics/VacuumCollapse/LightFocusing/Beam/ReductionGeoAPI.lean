module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.FirstOrder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs

/-!
# Background differential geometry interface

* `Aux.dLeg`, `Aux.dSpin`: covariant exterior derivative against the
  background spin connection (in the defining and adjoint representation
  respectively), omitting time derivatives of the input.
* `GeoAPI`: their coordinate formula after restoring the time derivative,
  regularity, principal symbol and preservation of coherence; background
  torsion and Einstein equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

open SmoothBranching.Micro Reduction

namespace Auxiliary
variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

section
variable {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W]

/-- Covariant derivative followed by exterior alternation, in auxiliary
components and omitting input time-derivative. Here `alt` determines
the principal part (in coordinates), `w` is connection action including
wedge, and `p`, `q` are pullbacks in the domain and codomain. -/
def auxDeriv (alt : Frm U → W) (w : Spin → U → W)
    (p : Mat 4 4 → U → U) (q : Mat 4 4 → W → W) : FirstOrder U W where
  K t x u := q (a.P x)⁻¹ (
    alt (parts (fun z => p (a.P (sp z)) u) (tx t x)) +
    w (a.γ (tx t x)) (p (a.P x) u))
  L _ x du := q (a.P x)⁻¹ (alt (fun i => p (a.P x) (join 0 du i)))

end

def dLeg : FirstOrder Leg (Two (V 4)) :=
  a.auxDeriv d₁ (w11 LorAlg.act) pull₁ pull₂

def dSpin : FirstOrder Spin (Two LorAlg) :=
  a.auxDeriv d₁ (w11 LorAlg.br) pull₁ pull₂

structure DSpec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]
    (act : LorAlg → E → E) (d : FirstOrder (Frm E) (Two E)) : Prop where
  good : d.Good a
  top (t x η u) : d.top t x η u = wedgeK (join 0 (a.ξ x η)) u
  eval_dt (t x) {u} (hu : DifferentiableAt ℝ u (tx t x)) :
    pull₂ (a.P x) (d.eval t (fun x => u (tx t x)) x + (tail (pd 0 u (tx t x)), 0)) =
      let v z := pull₁ (a.P (sp z)) (u z)
      d₁ (parts v (tx t x)) + w11 act (a.γ (tx t x)) (v (tx t x))

structure BackgroundFacts : Prop where
  torsion (z) :
    d₁ (parts (fun z => colegs (a.e z)) z) +
      w11 LorAlg.act (a.γ z) (colegs (a.e z)) = 0
  source {i z} : z ∈ box (Y := Y) i →
    pull₃ (a.P (sp z)) (hWedge (colegs (a.m z)) (a.r z)) =
      hTarget 1 (current (a.e z) (Beam.stress (a.G z) (a.f z)))
  r_cd : ContDiff ℝ ∞ a.r
  r_per (t) : TPer (fun x => a.r (tx t x))
  r_tail {t} : 2 < |t| → ∀ x, a.r (tx t x) = a.r (tx 3 x)
  r_coh (t) : a.Coh 1 (fun x => a.r (tx t x))
  dLeg_spec : a.DSpec LorAlg.act a.dLeg
  dSpin_spec : a.DSpec LorAlg.br a.dSpin

end Auxiliary

class Reduction.GeoAPI : Prop where
  facts {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) : a.BackgroundFacts

namespace Auxiliary
export Reduction.GeoAPI (facts)
end Auxiliary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
