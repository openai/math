module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# Null and characteristic estimates for incidence

Local estimates used in sending defects along gliding arcs. See
ADS breact. We want to use the plate flow on actual nominal rays;
we estimate the linearized field with spatial and momentum units
scaled independently. We also give an angular coercivity estimate
(gap): tested velocity essentially ray velocity, with a small
component transverse to the ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix

section
variable [Zoom]

/-- Spatial direction of a momentum. -/
def direction (p : K4) : KV 3 :=
  (K.sqrt (ksp p ⬝ᵥ ksp p))⁻¹ • ksp p

/-- Frame with independent spatial and momentum scalings. -/
def units (X P : K) : Plate.Pt K →ₗ[K] Plate.Pt K :=
  (X • LinearMap.id).prodMap (P • LinearMap.id)

def energy (g : Background K) (z : Plate.Pt K) : K :=
  OpticK.root (g z.1) z.2

/-- Change of momentum normalization (or sign) followed by dropping
the temporal component. -/
def rescale (c : K) (z : Phase K) : Plate.Pt K :=
  (z.1, c • ksp z.2)

/-- Local metric criteria. -/
structure Here (g : Background K) (x : K4) : Prop where
  wholesome (y) : Wholesome 1e-7 (g y)
  hol : HolAt g x

end

class Bridle : Prop where
  flow [Zoom] {g : Background K} {z : Phase K} {c : K} :
    Here g z.1 → quadForm (g z.1) z.2 = 0 → c * Geod.vel g z 0 < 0 →
    rescale c (ham g z) = Geod.vel g z 0 • Plate.charVec (energy g) (rescale c z)

  soft [Zoom] (C : ℝ) : ∃ D : ℝ, ∀ (g : Background K) (z : Plate.Pt K) (X P t : K),
    Here g z.1 → 0 < X → 0 < P → |t| ≤ K.real C * X →
    (∀ n : ℕ, n ≤ 2 → ∀ v : Fin n → K4, size v ≤ 1 →
      X ^ n * size (iterZ n g z.1 v) ≤ K.real C) →
    size z.2 ≤ K.real C * P → P ≤ K.real C * size z.2 →
    ∀ u, size u ≤ 1 →
      size (units X⁻¹ P⁻¹ (t • difZ (Plate.charVec (energy g)) z (units X P u))) ≤ K.real D

  gap [Zoom] {g : KMat 4 4} {q e : K4} {γ : K} {ξ : KV 3} {r δ : ℝ} :
    Wholesome 1e-7 g → quadForm g q = 0 → q 0 < 0 →
    0 ≤ δ → Price (-δ) q → Low δ (q 0) → Low δ γ →
    ξ ⬝ᵥ ξ = 1 →
    q ⬝ᵥ e = 0 → Price r e →
    Price (2 * r) (ktx (-OpticK.root g ξ) ξ ⬝ᵥ (γ • (g⁻¹ *ᵥ q) + e)) →
    Price (r - 10 * δ) (direction q - ξ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
