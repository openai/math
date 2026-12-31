module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysAction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift

/-!
# Exact flag transport

Endpoint formulas for Wave.transport on a single ray. On constraint-kernel
tensors the screen coefficients follow exactly the rotation of parallel
transport and an explicit scalar gain. The gain includes both physical scale
and the action half-density, with no frequency normalization.

Used both for the aperture results of ERays.5 and for [V]'s long-time
estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

set_option autoImplicit false

open Fourth ER ER.Raw
open scoped Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Endpoint identities in displacement normalization.
`E C X` are transports for the reduced, constraint and gauge systems
and `P` is ordinary parallel transport on the ray. -/
structure Flag (g₁ g₂ : Ten ℝ) (ξ₁ ξ₂ : X 4) (P : Mat 4)
    (gain : ℝ) (E : Matrix IdS IdS ℝ) (C X : M4) : Prop where
  cone₁ : Cone g₁ ξ₁
  cone₂ : Cone g₂ ξ₂
  intertwine_C (h) :
    symC (invTen g₂) ξ₂ (E *ᵥ h) = C *ᵥ symC (invTen g₁) ξ₁ h
  intertwine_J (v) :
    E *ᵥ symJ g₁ ξ₁ v = symJ g₂ ξ₂ (X *ᵥ v)
  screen {e} : Screen g₁ ξ₁ e → Screen g₂ ξ₂ (fun i => P.mv (e i))
  read {e h} :
    Screen g₁ ξ₁ e → symC (invTen g₁) ξ₁ h = 0 →
    readTT (fun i => P.mv (e i)) (E *ᵥ h) = gain • readTT e h
  conserved {h k} :
    symC (invTen g₁) ξ₁ h = 0 → symC (invTen g₁) ξ₁ k = 0 →
    deWitt (invTen g₂) (E *ᵥ h) (E *ᵥ k) = gain ^ 2 * deWitt (invTen g₁) h k

structure Drops (n₁ n₂ : Norms) (factor : ℝ) (C X : M4) : Prop where
  le_c (w) : quad n₂.2 (C *ᵥ w) ≤ factor ^ 2 * quad n₁.2 w
  le_x (w) : quad n₂.1 (X *ᵥ w) ≤ factor ^ 2 * quad n₁.1 w

def flux (g : Ten ℝ) (ξ : X 4) : ℝ :=
  Real.sqrt |Mat.det (unpack g)| * |mv (invTen g) ξ 0|

abbrev momentum (g : TenF) : ℝ → Ray.Phase 3 → X 4 :=
  Ray.momentum (tensor g) 0

def rayFlux (g : TenF) (t : ℝ) (z : Ray.Phase 3) : ℝ :=
  flux (g (Ray.event t z)) (momentum g t z)

/-- The scalar gain, with `L` the log physical scale along the ray. -/
def gain (g : TenF) (L : ℝ → ℝ) (s t : ℝ) (z : Ray.Phase 3) : ℝ :=
  let w := Ray.flow (tensor g) 0 s t z
  Real.exp (L s - L t) * Real.sqrt (rayFlux g s z / rayFlux g t w)

/-- Scale along a ray has prescribed logarithmic derivative. -/
def ScaleLaw (f : Frozen) (g : TenF) (L : ℝ → ℝ) (s t : ℝ) (z : Ray.Phase 3) : Prop :=
  ∀ u ∈ Set.uIcc s t,
    let w := Ray.flow (tensor g) 0 s u z
    HasDerivWithinAt L (-scaleRate f g (Ray.event u w) (momentum g u w)) (Set.uIcc s t) u

abbrev R (k : Shape) (f : Frozen) (g : TenF) :
    ℝ → ℝ → Ray.Phase 3 → Matrix k.Idx k.Idx ℝ :=
  Wave.transport (k.wave f g) true

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action
