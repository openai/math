module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.OpticTests
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase.RigMPotentialPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreBench
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic

/-!
# Optical estimates of placed arrays

Contract. See Ms, Mt, Mu, Xl.
`G` denotes the vacuum output metric, `F` the fake (from appropriate
reference and masked increment). The hypotheses are on one member
of a family. Through the working cap one can, in particular, compare
high-frequency ray flows. Our conclusions are the finite-order tests
`Power` and `LensOps`. We state robustness under very small same-period
perturbations of both metrics; perturbations need not preserve vacuum.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open Set SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig.Zoom

section
variable [Zoom] [Depth]

structure Placed (d : Hy Kit) (G : Hy Fabric) : Prop where
  echo : Ev (Echo d.period G)
  vacuum : Ev (RicFlat d.cap G)

/-- Mask in strong case. `τ` is a floor inside holes. -/
structure Carve (d : Hy Kit) (Ph : ℕ) (τ : Hy ℝ) (χ : Hy (V 4 → ℝ)) : Prop where
  echo : Ev (Echo d.period χ)
  outside : Ev (∀ z ∈ unpunctured Ph b d, χ z = 1)
  ord : τ ≐[poly] 1
  range : Ev (0 < τ ∧ τ ≤ b)
  inside : Ev (∀ z ∈ X, d.rel r z < τ → χ z = 0)
  jet (z : Hy (V 4)) : Ev (z ∈ X) → RawJet subp 1 (d.rel r z) χ z

/-- Setup after assembly, strong case.
`g'` the sharp background; `h` shells; `w` corrective remainder;
`k` designated flat model at slots (actual amplitude). -/
structure StrongSetup (d : Hy Kit) (Ph : ℕ) (τ : Hy ℝ) (χ : Hy (V 4 → ℝ))
    (g' h w G F : Hy Fabric) (k : Hy (ℕ → Fabric)) (H : Hy Phases) : Prop
    extends StrongBase d where
  carve : Carve d Ph τ χ
  sharp : Sharp d g'
  shell : StrongShell d h k
  graze : StrongGraze d h
  remainder : Remainder far r (r ^ (1.5:ℝ)) w
  placed : Placed d G
  actual : Ev (EqOn G (g' + h + w) X)
  fake : Ev (EqOn F (g' + χ • (G - g')) X)
  phase (i : Hy Lift) : Ev (d.big i) →
    Phase.Strong (d.profile i.1) (d.strongAmp b i.1) (k i.1) (H i.1)

/-- Setup after assembly, weak case. `h` consists of shells of big sites. -/
structure WeakSetup (d : Hy Kit) (h w G F : Hy Fabric) (k : Hy (ℕ → Fabric))
    (H : Hy Phases) : Prop extends WeakBase d where
  shell : WeakShell d h k
  remainder : Remainder poly (r ^ (1.46:ℝ)) (r ^ (1.96:ℝ)) w
  placed : Placed d G
  actual : Ev (EqOn G (d.g + h + w) X)
  fake : Ev (EqOn F (d.f + d.mask • (G - d.g)) X)
  phase (i : Hy Lift) : Ev (d.big i) →
    Phase.Weak (d.profile i.1) (d.weakAmp r i.1) (k i.1) (H i.1)

structure Perturb (d : Hy Kit) (p : Hy Fabric) : Prop where
  echo : Ev (Echo d.period p)
  jet (z : Hy (V 4)) : Ev (z ∈ X) → RawJet mac (r^4) 1 p z

end

class Theory : Prop where
  power [Zoom] [Depth] [Early] [Slow] [Deep] {d : Hy Kit} {Ph : ℕ} {τ : Hy ℝ}
    {χ : Hy (V 4 → ℝ)} {g' h w G F p : Hy Fabric} {k : Hy (ℕ → Fabric)} {H : Hy Phases}
    (setup : StrongSetup d Ph τ χ g' h w G F k H)
    (perturb : Perturb d p) (J : ℕ) (B : Hy ℝ) (pos : Ev (1 ≤ B)) (bound : B ≲[mac] 1) :
    Ev (Power J Ph B b r d (G + p) (F + p) H)
  lens [Zoom] [Depth] [Early] [Slow] [Deep] {d : Hy Kit} {h w G F p : Hy Fabric}
    {k : Hy (ℕ → Fabric)} {H : Hy Phases}
    (setup : WeakSetup d h w G F k H)
    (perturb : Perturb d p) (J : ℕ) (B : Hy ℝ) (pos : Ev (1 ≤ B)) (bound : B ≲[mac] 1) :
    Ev (LensOps J B b r d (G + p) (F + p) (fun i => Profile.phi (d.profile i)))
  /-- Auxiliary choice of strong masks on a family. -/
  carve [Zoom] [Depth] [Early] [Slow] [Deep] (a : Hy Lot) (Ph : ℕ)
    (steady : Ev (a.Steady 0)) (samePeriod : Ev (∃ p, ∀ t ∈ a.K, (a.d t).period = p))
    (base : ∀ t : Hy Param, Ev (t ∈ a.K) → StrongBase (a.d t)) :
    ∃ (τ : Hy ℝ) (χ : Hy (Param → V 4 → ℝ)),
      Ev (∀ n : ℕ, Tracks n a.K χ) ∧
      ∀ t : Hy Param, Ev (t ∈ a.K) → Carve (a.d t) Ph τ (χ t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic
