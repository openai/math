module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField

/-!
# Cusp engine

Signatures of the slot transport and playback. See Hc4, V.F2–3. Slot
trajectories have an ordinary transport law even for nonperiodic fields;
the vector field uses finitely many jets. Playback produces a ground field,
linearly in the tape. Include tangent maps (here at fixed cutoff and period).
Outside regular/application domains these may be noncanonical linear
extensions.

`Engine` abstracts over the implementation so that estimates and identities
for the engine can be interfaced separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Frame EAlg PDE.Ein
open scoped FastInstances

abbrev Input (θ : Turf) :=
  Rates × Ground Settings × Ground (Ten ℝ) × (ℝ → Slots θ)

variable {θ : Turf}

namespace Input

abbrev r (i : Input θ) : Rates := i.1
abbrev s (i : Input θ) : Ground Settings := i.2.1
abbrev u (i : Input θ) : Ground (Ten ℝ) := i.2.2.1
abbrev q (i : Input θ) : ℝ → Slots θ := i.2.2.2

end Input

class Engine where
  field {θ : Turf} (i : Input θ) : ℝ → Slots θ
  dfield {θ : Turf} (i : Input θ) : Input θ →ₗ[ℝ] (ℝ → Slots θ)
  play {θ : Turf} (i : Input θ) (cut P : ℝ) : (ℤ → Page) →ₗ[ℝ] Ground (Ten ℝ)
  dplay {θ : Turf} (i : Input θ) (cut P : ℝ) :
    Input θ →ₗ[ℝ] (ℤ → Page) →ₗ[ℝ] Ground (Ten ℝ)

namespace Input
variable [Engine] (i : Input θ)

def field : ℝ → Slots θ := Engine.field i
def dfield : Input θ →ₗ[ℝ] (ℝ → Slots θ) := Engine.dfield i

def Law (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt i.q (i.field t) t

def DLaw (v : Input θ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivAt v.q (i.dfield v t) t

def play (cut P : ℝ) : (ℤ → Page) →ₗ[ℝ] Ground (Ten ℝ) := Engine.play i cut P

/-- Partial variation in the input alone. -/
def dplay₁ (cut P : ℝ) : Input θ →ₗ[ℝ] (ℤ → Page) →ₗ[ℝ] Ground (Ten ℝ) :=
  Engine.dplay i cut P

def dplay (v : Input θ) (cut P : ℝ) (p dp : ℤ → Page) : Ground (Ten ℝ) :=
  i.dplay₁ cut P v p + i.play cut P dp

end Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp
