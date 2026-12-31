module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Giant
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar

/-!
# Patch criteria in the Laser campaign

For metrics approaching a fixed studio; cf Hm and Ho. First derivatives
converge well except near packet nodes (`FreshI`, `ClearE`), where there
can be controlled concentration around a timelike axis. For linear solution
estimates in I on the reduced equation we use in addition a local parametrix
criterion (`SunnyI`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Ha SmoothBranching.Ultra SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

variable (W : Scale)

/-- Power convergence in first derivatives. -/
def Clear (p : V 4) (D : Hy (Set (V 4))) (u₀ : U) (u : Hy U) : Prop :=
  ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) →
    ‖j1 u.uncurry x - j1 u₀.uncurry x‖ ≺[W.sub] 1

/-- Power convergence with a possible derivative concentration. -/
def Burst (p : V 4) (D : Hy (Set (V 4))) (u₀ : U) (u : Hy U) : Prop :=
  ∃ z, ShockData.Normal (fun x => Reduced.psym (u₀.uncurry x)) p z ∧
    ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) →
      ‖u.uncurry x - u₀.uncurry x‖ ≺[W.sub] 1 ∧
      ShockData.r W.K z x * ‖grad u.uncurry x - grad u₀.uncurry x‖ ≺[W.sub] 1

def westZone : Set (V 4) := {x | rad (sp x) < 0.133}
def eastZone (r : ℝ) : Set (V 4) := {x | radF (sp x) ∈ Ioo 0.123 r}

/-- Clear in I outside allowed burst locations. -/
def FreshI (P : ℝ) (west : Setup) (nodes : Set (V 4))
    (u₀ : U) (u : Hy U) : Prop :=
  ∀ p ∈ txProd (Icc 0 P) ki,
    Clear W p westZone u₀ u ∨ (
      p ∈ nodes ∧ p ∉ west.locus ∧ rad (sp p) < 0.123 ∧ Burst W p westZone u₀ u)

/-- Plus potential bounded or model parametrix on each halo. -/
structure SunnyI (P : ℝ) (west : Setup) (nodes : Set (V 4))
    (u₀ : U) (u : Hy U) : Prop where
  fresh : FreshI W P west nodes u₀ u
  local_at : ∀ p ∈ txProd (Icc 0 P) ki, Giant.Local W p westZone
    (Reduced.psym (u₀.uncurry p)) (west.shrink.lc u).uncurry

def ClearE (P r : ℝ) (v₀ : U) (v : Hy U) : Prop :=
  ∀ p ∈ txProd (Icc 0 P) (ke r), Clear W p (eastZone r) v₀ v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar
