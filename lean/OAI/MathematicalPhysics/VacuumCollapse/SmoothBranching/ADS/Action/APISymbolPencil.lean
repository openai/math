module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraPencil

/-!
# Pencil and polarizations

Instantiating the principal action pencil with the gauge vector.
Also differential compression identities of the characteristic
bundle, in particular the normalization connecting wave action
and the screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- The pencil symbol uses the gauge vector at the same base point. -/
def pencilK [Primitive] : ASym Ix.State Ix.State :=
  fun q e ζ => Pencil.K q e ζ (primitiveSym q ζ)

def pencilMain : ASym Ix.State Ix.Phase := fun q _ _ => Pencil.main q
def pencilConn [Primitive] : ASym Ix.State Ix.a :=
  fun q _ ζ => Pencil.conn q (primitiveSym q ζ)

class PencilCompact [Primitive] : Prop where
  k : CompactSym 0 pencilK
  phase : CompactSym 0 pencilMain
  conn : CompactSym (-1) pencilConn
  dot {q ζ} (hne : ζ ≠ 0) :
    Pencil.column ζ ⬝ᵥ primitiveSym q ζ = 1
  real_null : ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 → ζ ⬝ᵥ raised e ζ = 0 →
    star (primitiveSym q ζ) = primitiveSym q ζ

class KitPencil [Primitive] [KitSym] : Prop where
  k (q e ζ) : symK q e ζ = Pencil.K q e ζ (primitiveSym q ζ)
  phase (q e ζ) : symPhase q e ζ = Pencil.extract q (primitiveSym q ζ)
  phase0 (q e ζ) : symPhase0 q e ζ = Pencil.main q
  conn (q e ζ) : symConn q e ζ = Pencil.conn q (primitiveSym q ζ)

/-- Fiber compression formulas at a nonzero root. -/
structure Flux [KitSym] (q : S3) (e : Mat 4 4) (ζ : V 4) (s : Sense) : Prop where
  root : ζ = rootCov (solderMetric e) s (space ζ)
  polar : symK q e ζ * symU q e ζ = 0
  dK (d : Mat 4 4) :
    (symU q e ζ)ᴴ * Pencil.dK q e d * symU q e ζ =
      (s.val * (raised e ζ ⬝ᵥ (solderVar e d *ᵥ raised e ζ)) / (2 * raised e ζ 0)) •
        singleTT s (space ζ)
  time :
    (symU q e ζ)ᴴ * fderiv ℝ (symK q e) ζ (vecT 1 0) * symU q e ζ =
      (-s.val) • singleTT s (space ζ)
  screen (θ : V 3) (a : ℝ) (h : ζ = a • Screen.cov θ) :
    (symU q e ζ)ᴴ * (Screen.matrix e θ)ᴴ * Screen.matrix e θ * symU q e ζ =
      (Screen.weight q e θ * |a|) • singleTT s (space ζ)

class KitFlux [KitSym] : Prop where
  flux : ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 → ∀ s,
    ζ = rootCov (solderMetric e) s (space ζ) → Flux q e ζ s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
