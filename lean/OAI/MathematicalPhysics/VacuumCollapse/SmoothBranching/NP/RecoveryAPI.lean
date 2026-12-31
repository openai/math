module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Rig

/-!
# Geometry and estimates for recovery

Last step of incoming realization (CLK NF5, NU3). After producing
solutions on the cap, prove:

* there really is a physical metric (conformal factor positive);
* its data on the marked slice are close in the Wide topology;
* the corresponding maximal globally hyperbolic development, with the
  same past collar, gives a universal smooth retarded solution.

Input estimates are on perturbations of the connection. Away from the
corner we need closeness on compacta; in the late end we transform to a
scaled chamber in `y` coordinates and require decay with scale d.
These estimates will also apply to the parallel section.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Cartan Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise
sb_fix_matrix
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

def Rig.tailA (r : Rig) (A : Conn) (d : ℝ) : Conn :=
  fun y => boostA d (pullback A r.YZ (d • y))

structure CapPoint (r : Rig) (z : Hy (V 4)) (z₀ : V 4) : Prop where
  mem : Ev (z ∈ r.K)
  shadow : z₀ ∈ r.K
  near : Near (𝓝 z₀) z

structure TailPoint (r : Rig) (d : Hy ℝ) (y : Hy (V 4)) (y₀ : V 4) : Prop where
  pos : Ev (0 < d)
  tiny : d ≺ 1
  mem : Ev (y ∈ zone r.wall)
  shadow : y₀ ∈ zone r.wall
  near : Near (𝓝 y₀) y

structure RecoveryIn (r : Rig) (A : Hy Conn) (ε : Hy ℝ) :
    Prop extends r.Good where
  fields : Ev (∀ z ∈ r.K, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ A y ∧ ∀ i, skew (A y i))
  pos : Ev (0 < ε)
  tiny : ε ≺ 1
  bulkA {z : Hy (V 4)} {z₀ : V 4} : CapPoint r z z₀ →
    ‖A z - r.A0 z‖ ≲ ε ∧
    (z₀ ∈ interior r.K → AllJetAt .base ε (A - r.A0) z)
  lateA {d : Hy ℝ} {y : Hy (V 4)} {y₀ : V 4} : TailPoint r d y y₀ →
    ‖r.tailA A d y - r.tailA r.A0 d y‖ ≲ ε * d ^ (0.62 : ℝ) ∧
    (-rad (sp y₀) < y₀ 0 → y₀ 0 < r.wall * rad (sp y₀) →
      AllJetAt .base (ε * d ^ (0.62 : ℝ)) (r.tailA A d - r.tailA r.A0 d) y)

/-- Preliminary cap geometry; follows by stability. -/
structure Guard (r : Rig) (A : Conn) : Prop where
  rig : r.Good
  regular : ∀ z ∈ r.K, ∀ᶠ x in 𝓝 z, Cartan.Regular A ∞ x ∧ Sliced (metric (A x))
  temporal : ∀ z ∈ r.K, r.F z ≤ 0 → (Cone.ofSlice (metric (A z))).temporal (-grad r.F z)

/-- Geometry after propagation of the subsidiary system. -/
structure CapSolution (r : Rig) (A : Conn) (I : V 4 → V 6) : Prop extends Guard r A where
  cd : ∀ z ∈ r.K, ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ I x
  normal : ∀ z ∈ r.K, Normal A z
  parallel : ∀ z ∈ r.K, D A I z = 0
  null : ∀ z ∈ r.K, pair (I z) (I z) = 0
  trace : EqOn I r.I0 scri
  e_eq : ∀ z ∈ scri, e (A z) = e (r.A0 z)

structure Perturb (r : Rig) (A : Hy Conn) (ε : Hy ℝ)
    (I : Hy (V 4 → V 6)) : Prop extends RecoveryIn r A ε where
  sol : Ev (CapSolution r A I)

/-- Decay at tail, for a single solution through all orders interior. -/
def Lasts (r : Rig) (A : Conn) : Prop :=
  ∀ (d : Hy ℝ) (y : Hy (V 4)) (y₀ : V 4), TailPoint r d y y₀ →
    JetAt .base 1 (d ^ (0.62 : ℝ)) (r.tailA A d - r.tailA r.A0 d) y ∧
      (-rad (sp y₀) < y₀ 0 → y₀ 0 < r.wall * rad (sp y₀) →
        AllJetAt .base (d ^ (0.62 : ℝ)) (r.tailA A d - r.tailA r.A0 d) y)

def EndTest (A : Conn) (B : V 4 → ℝ) (z : V 4) : Prop :=
  0 < B z ∧ B z < 100 * (topTime - z 0) ∧
  ContDiffAt ℝ ∞ B z ∧ (Cone.ofSlice (metric (A z))).temporal (grad B z)

/-- Controlled cap solution through both ends. -/
structure CapFields (r : Rig) (A : Conn) (I : V 4 → V 6) :
    Prop extends CapSolution r A I where
  positive : ∀ z ∈ r.K ∩ inside, 0 < I z 0
  barrier : ∃ B u, u < topTime ∧ ∀ z ∈ r.K, z ∈ inside → u < z 0 → EndTest A B z
  lasts : Lasts r A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
