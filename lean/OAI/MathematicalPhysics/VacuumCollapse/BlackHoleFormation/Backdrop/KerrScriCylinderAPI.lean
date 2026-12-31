module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.TransferTime

/-!
# The optical cylinder of a Kerr backdrop

Extend to and across null infinity by first order reflection. In addition
to C¹ regularity in the ambient cylinder, we recover high regularity
of metric first jets pulled back by a power of the boundary defining
function. The conclusions here are expressed in the optical cylinder
vocabulary. All convergence is local, including corners; the bounds on
a larger open cylinder are important.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter Kerr Optics
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Conclusions with one fixed sufficient-smallness regime. -/
structure ScriRegime (D : Set Backdrop) : Prop where
  /-- Limit as perturbation size and target parameters go to zero. -/
  schwarz {ι : Type} {l : Filter ι} {d : ι → Backdrop} :
    (∀ᶠ i in l, d i ∈ D) →
    Tendsto (fun i => (d i).p) l (𝓝 0) →
    Tendsto (fun i => (d i).ε) l (𝓝 0) →
    Cyl.Tends 6 100 l (fun i => (d i).cyl) (stage (Model.g 0))
  /-- Stability within the perturbative regime. -/
  stable {ι : Type} {l : Filter ι} {d : ι → Backdrop} {e : Backdrop} {η : ι → ℝ} :
    (∀ᶠ i in l, d i ∈ D) → e ∈ D →
    Tendsto η l (𝓝 0) →
    (∀ᶠ i in l, OutClose 6 (d i).g e.g (η i)) →
    Cyl.Tends 6 100 l (fun i => (d i).cyl) e.cyl
  /-- Late translates approach stationary models. -/
  late {ι : Type} {l : Filter ι} [l.NeBot] {d : ι → Backdrop} {S : ι → ℝ} {p : V 4} :
    (∀ᶠ i in l, d i ∈ D) →
    Tendsto S l atTop →
    Tendsto (fun i => (d i).m.final) l (𝓝 p) →
    Cyl.Tends 6 100 l (fun i => (d i).cyl.shift (S i)) ⟨Model.g p, wallX, univ⟩

/-- Interface to the null-infinity regularity results. -/
class ScriAPI : Prop where
  regular : ∀ᶠ d in general, d.cyl.Good 6 100 ∧ d.cyl.Outflow
  near {η : ℝ} : 0 < η → ∀ᶠ d in general, ∀ z ∈ d.cyl.dom,
    ‖d.cyl.g z - Model.g 0 z‖ ≤ η
  model : ∀ᶠ p in 𝓝 (0 : V 4),
    ((stage (Model.g p)).Good 6 100 ∧ (stage (Model.g p)).Outflow) ∧
    (Cyl.Good ⟨Model.g p, wallX, univ⟩ 6 100 ∧ Cyl.Outflow ⟨Model.g p, wallX, univ⟩)
  regime : ∃ D ∈ general, ScriRegime D

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop
