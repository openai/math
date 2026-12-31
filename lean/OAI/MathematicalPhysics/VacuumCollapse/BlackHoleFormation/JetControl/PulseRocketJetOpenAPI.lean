module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-! # Stability of control of jet pairs -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open Filter Topology

/-- Stability of jet control under sufficiently regular convergence.
When pairs of points merge, we use control of higher single jets. -/
class JetOpenAPI : Prop where
  attainable {ι P Q : Type} {l : Filter ι} [AddCommGroup Q] [Module ℝ Q]
    {f : P → V 3 → ℝ} {g : ι → Q → V 3 → ℝ}
    (h : OnSphere 7 3 f)
    (lin : ∀ᶠ i in l, ∀ n, rad n = 1 → IsLinearMap ℝ (fun q => g i q n))
    (ht : ∀ p, ∃ q : ι → Q, TendsCOn 7 l (fun i => g i (q i)) (f p) {n | rad n = 1}) :
    ∀ᶠ i in l, OnSphere 7 3 (g i)

theorem OnSphere.persist [JetOpenAPI] {ι P : Type} {l : Filter ι} [AddCommGroup P] [Module ℝ P]
    {f : P → V 3 → ℝ} {g : ι → P → V 3 → ℝ}
    (h : OnSphere 7 3 f)
    (lin : ∀ᶠ i in l, ∀ n, rad n = 1 → IsLinearMap ℝ (fun p => g i p n))
    (ht : ∀ p, TendsCOn 7 l (fun i => g i p) (f p) {n | rad n = 1}) :
    ∀ᶠ i in l, OnSphere 7 3 (g i) :=
  JetOpenAPI.attainable h lin (fun p => ⟨fun _ => p, ht p⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl
