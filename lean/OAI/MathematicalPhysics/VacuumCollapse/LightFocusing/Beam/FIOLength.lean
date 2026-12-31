module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIODefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs

/-!
# An elliptic order shift

For any compatible homogeneous frequency length on the packed atlas,
a *standard* (not ultrafamily) order shift operator:

* exact inverse and exact commutation with the packing projection,
  on every Sobolev level;
* the given length and its reciprocal as principal symbols;
* when tested between packed states: vanishing Weyl subprincipal
  (for both the operator and its inverse).

Interface only. `LengthLift.API` gives existence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped ContDiff

structure LengthOK (Y : Mfd 3) [Pack Y] (ℓ : PS 3 → ℝ) : Prop where
  pos (z) : z.2 ≠ 0 → 0 < ℓ z
  even (x ξ) : ξ ≠ 0 → ℓ (x, -ξ) = ℓ (x, ξ)
  per (ξ) : ξ ≠ 0 → TPer (fun x => ℓ (x, ξ))
  hom (x ξ) : ξ ≠ 0 → ∀ t : ℝ, 0 < t → ℓ (x, t • ξ) = t * ℓ (x, ξ)
  smooth (z) : z.2 ≠ 0 → ContDiffAt ℝ ∞ ℓ z
  sync (i j : Disk Y) (z) : Overlap i j Rad.core z.1 → z.2 ≠ 0 → ℓ (jumpP i j z) = ℓ z

variable {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]

set_option genSizeOf false in
set_option genInjectivity false in
structure LengthLift (ℓ : PS 3 → ℝ) (F : PBun Y I) where
  up : FOp 3 I I
  down : FOp 3 I I
  up_real : RealOp up
  down_real : RealOp down
  up_down {s : ℝ} {u} : Fits (vsob s) u → up (down u) = u
  down_up {s : ℝ} {u} : Fits (vsob s) u → down (up u) = u
  up_proj {s : ℝ} {u} : Fits (vsob s) u → up (F.proj u) = F.proj (up u)
  down_proj {s : ℝ} {u} : Fits (vsob s) u → down (F.proj u) = F.proj (down u)
  up_top [DecidableEq I] :
    FTop Y .core sharp 1 up (homCut (fun z => ℓ z • 1))
  down_top [DecidableEq I] :
    FTop Y .core sharp (-1) down (homCut (fun z => (ℓ z)⁻¹ • 1))
  up_second [DecidableEq I] :
    FIO Y .core sharp (-1)
      (F.proj ∘ₗ (up - weyl (homCut (fun z => ℓ z • 1))) ∘ₗ F.proj)
  down_second [DecidableEq I] :
    FIO Y .core sharp (-3)
      (F.proj ∘ₗ (down - weyl (homCut (fun z => (ℓ z)⁻¹ • 1))) ∘ₗ F.proj)

class LengthLift.API : Prop where
  nonempty {Y : Mfd 3} [Pack Y] {I : Type} [Fintype I]
      {ℓ : PS 3 → ℝ} (hl : LengthOK Y ℓ) (F : PBun Y I) :
    Nonempty (LengthLift ℓ F)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
