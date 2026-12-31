module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Exit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase.RigMPotentialPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreBench
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Foundation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Supplying escape for the correction

Contract `Supply` (Mq): from old placement data, the shell and its
phases, supply escape for the combined field (including trials).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Cyl Optic SmoothBranching.Rig.Zoom
open scoped Matrix SmoothBranching.FastInstances

section
variable [Zoom]

/-- Shadow of the old metric, at a macro level. -/
structure Mirror (k : ℕ) (d : Hy Kit) (p : Hy ℕ) (g : Hy Fabric) : Prop where
  stem : Std k p
  std : Std k g
  period : Ev (0 < p ∧ p ∣ d.period)
  ma : Ev (Damping.Ma rate g)
  echo : Ev (Echo p g)
  cd (j : ℕ) : Ev (∀ x ∈ X, ContDiffAt ℝ j g x)
  old_echo : Ev (Echo p d.g)
  near (j : ℕ) {x : Hy (V 4)} (hx : rad x ≐[Budget.level k] 1) :
    jnorm j (d.g - g) x ≺[Budget.level k] 1

/-- In the strong case, include the clock. -/
structure ClockMirror (d : Hy Kit) (p : Hy ℕ) (g : Hy Fabric)
    (Y : Hy (V 4 → V 4)) : Prop extends Mirror 1 d p g where
  Ystd : Std 1 Y
  clock : Ev (Clock 1 p (met g) Y)
  short : Ev (∀ ε > 0, ∃ δ > 0, Rig.Short ε δ (met g))
  Ycd (j : ℕ) : Ev (∀ x ∈ X, ContDiffAt ℝ j Y x)
  old_Ycd (j : ℕ) : Ev (∀ x ∈ X, ContDiffAt ℝ j d.Y x)
  old_Yecho : Ev (∀ x ∈ X, d.Y (dy p x) = dy p (d.Y x))
  Ynear (j : ℕ) {x : Hy (V 4)} (hx : rad x ≐[spare] 1) :
    jnorm j (d.Y - Y) x ≺[spare] 1

namespace Input

structure Strong [Bench] (d : Hy Kit) : Prop extends StrongBase d where
  mirror : ∃ p g Y, ClockMirror d p g Y
  cavity : Ev (∀ i ∈ d.slots, (d.v i).x ∈ Rig.cavity Bench.cabin)
  clock : Ev (∀ i ∈ d.slots, d.Y (d.v i).x = (d.v i).L • ((d.v i).E *ᵥ tx 1 0))
  amp {i : Hy ℕ} (hi : Ev (i ∈ d.slots)) : d.amp i ≲[subp] 1
  sparse_charge : ∃ B : Hy ℝ, B ≲[subp] 1 ∧
    Ev (1 ≤ B ∧ d.Sparse B b ∧ ∀ i ∈ d.slots, ∀ n, rad n = 1 → ∀ z,
      d.amp i ^ 2 * |pd 0 (Profile.phi (d.profile i) n) z| ≤ Bench.charge / B)

structure Weak (d : Hy Kit) : Prop extends WeakBase d where
  mirror : ∃ p g, Mirror 2 d p g

end Input

/-- Outer shell hypothesis, strong placement. -/
def Refracts [Depth] (d : Hy Kit) (h : Hy Fabric) : Prop :=
  ∀ (j : Hy ℤ) (x : Hy (V 4)), Ev (x ∈ ann) → r ≺[poly] d.rel r (dy j x) →
    Outer (recenter j d.g) (recenter j h) x (d.rel r (dy j x))

end

class Supply : Prop where
  strong [Zoom] [Depth] [Early] [Slow] [Deep] [Bench] [Bench.Brief]
    {d : Hy Kit} (hd : Input.Strong d)
    {g h : Hy Fabric} (base : Sharp d g) (echo : Ev (Echo d.period h))
    {k : Hy (ℕ → Fabric)} (shell : StrongShell d h k)
    (outer : Refracts d h)
    {H : Hy (ℕ → HalfPhase)}
    (phases : ∀ i : Hy ℕ, Ev (i ∈ d.slots) →
      Phase.Strong (d.profile i) (d.strongAmp b i) (k i) (H i)) :
    Safe d.period g (g + h)
  weak [Zoom] [Depth] [Early] [Slow] [Deep]
    {d : Hy Kit} (hd : Input.Weak d)
    {h : Hy Fabric} (echo : Ev (Echo d.period h))
    (size : ∀ z : Hy (V 4), Ev (z ∈ X) →
      RawJet poly (r ^ (1.2 : ℝ) / d.rel r z) r h z) :
    Safe d.period d.g (d.g + h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
