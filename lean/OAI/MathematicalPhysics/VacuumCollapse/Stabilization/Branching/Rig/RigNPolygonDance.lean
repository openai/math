module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreKit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Chamber background for a scaffold

Here we also give an API for constructing a cavity clock at a family
of backgrounds. When normalizing leg wavelengths we will use frequency
evaluated on this vector field. We only need very local conservation
of frequency (across individual short steps).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig

open Set Filter SmoothBranching.Cyl SmoothBranching.Bichar
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

/-- Frequency-setting field equals a specified multiple of the vertical
vector at each central point. (In the chamber with conformal metric, the
field on the line then has norm one.) -/
def Centered (g : Met) (Y : V 4 → V 4) : Prop :=
  ∀ t : ℝ, t < 0 →
    Y (tx t 0) = tx (-t / Real.sqrt (-g (tx t 0) 0 0)) 0

/-- We can always supply a clock given a compact family of backgrounds. -/
class ClockAPI : Prop where
  build {A : Type} [TopologicalSpace A] {K : Set A} (hK : IsCompact K)
    {g : A → Fabric} {n p : ℕ} (hn : 2 ≤ n) (hp : 0 < p)
    (tracks : Tracks (n+1) K g)
    (base : ∀ a ∈ K, Echo p (g a) ∧ Cyl.Good (g a))
    (center : ∀ a ∈ K, ∀ t : ℝ, t < 0 → met (g a) (tx t 0) 0 0 < 0) :
    ∃ Y : A → V 4 → V 4, Tracks n K Y ∧
      ∀ a ∈ K, Clock n p (met (g a)) (Y a) ∧ Centered (met (g a)) (Y a)

namespace Dance

/-- Geometric tests for emitters near the center (in either time direction;
in the future direction, only for some sky directions). `mid` is the
flight latitude cut. -/
def Start (R : ℝ) (h : Half) (x : V 4) (p : V 3) : Prop :=
  x ∈ cavity R ∧ rad p * rad x = 1 ∧
    (h = .future → |dir p 2| ≤ 0.9)

structure Clear (S : ℕ) (mid C R : ℝ) (g : Fabric) : Prop where
  cone {h x p} : Start R h x p → Flight.Cone mid C (Flight.rate S) (met g) h x p
  unique {h x p y q} : Start R h x p → Start R h y q →
    Flight.Unique mid C (met g) h x p y q

/-- The metric family goes via a smooth evaluation map (e.g., from
a Banach space of echoes). Only first order parameter dependence at 0. -/
def SmoothDisk (g : ℝ → Fabric) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : CompleteSpace E) (z : ℝ → E) (f : E → Fabric),
    ContDiffAt ℝ 1 z 0 ∧ g =ᶠ[𝓝 0] f ∘ z ∧
      ∀ x ∈ X, ContDiffAt ℝ 6 (Function.uncurry f) (z 0,x)

/-- Tests in addition to the placement basis hypotheses, near the disk center. -/
structure Extra (S : ℕ) (mid : ℝ) (g : ℝ → Fabric)
    (Y : ℝ → V 4 → V 4) : Prop where
  disk : SmoothDisk g
  round (t) : IsRound (gi (g 0) (tx t 0)) (tx 1 0) 0.0001
  centered : Centered (met (g 0)) (Y 0)
  clear : ∃ C ≥ 1, ∃ R > 0, ∀ᶠ x in 𝓝 0, Clear S mid C R (g x)

end Dance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
