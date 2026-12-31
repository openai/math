module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKSpace

/-!
# Variation spaces

For nonlinear IFT we use variations in a fixed normed space. The space for
the profile component, smooth, needn't be Banach. Its finite
differentiability norm suffices, provided support stays controlled:
it must avoid the origin, and individually must avoid the axis.

The acceleration component is an ordinary Banach space, or its
periodic subspace (for periodic corrections). For rates we either allow
all variations or turn them off.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open Source (Config)

/-- Allowed compact set for profile support. -/
structure Box (B : Set (X 3)) : Prop where
  compact : IsCompact B
  off : ∀ x ∈ B, x ≠ 0

theorem Box.of_axis {B : Set (X 3)} (hc : IsCompact B)
    (ho : ∀ x ∈ B, X.tail x ≠ 0) : Box B :=
  ⟨hc, fun x hx he => ho x hx (he.symm ▸ rfl)⟩

def profileReg (c : Config) := 4 * c.r

/-- Supported smooth profiles as a submodule of bounded C^k. -/
def psy (c : Config) (B : Set (X 3)) :
    Submodule ℝ (CKSpace (profileReg c) (univ : Set (X 3)) (X 2)) :=
  Submodule.span ℝ {φ | Source.Valid φ.val ∧ tsupport φ.val ⊆ B}

/-- Smooth primitive profile perturbations. -/
abbrev Psy (c : Config) (B : Set (X 3)) : Type := ↥(psy c B)

/-- Force perturbations. -/
abbrev Force (h : ℕ) : Type := CKSpace h (univ : Set (X 4)) (ER.Ten ℝ)

def perForce (c : Config) (L : ℝ) : Submodule ℝ (Force (forceReg c)) :=
  Submodule.span ℝ {f | Cyl.Periodic f.val L}

abbrev PerForce (c : Config) (L : ℝ) : Type := ↥(perForce c L)

/-- Perturbations for periodic corrections (unused rate slot if forbidden). -/
abbrev Dose (c : Config) (B : Set (X 3)) (L : ℝ) : Type :=
  Speed ℝ × Psy c B × PerForce c L

variable {c : Config} {B : Set (X 3)} {L : ℝ}

abbrev Psy.funOf (φ : Psy c B) : Source.Profile := φ.val.val

def Dose.send (move : Bool) (d : Dose c B L) : Feed ℝ :=
  (if move then d.1 else 0, d.2.1.funOf, d.2.2.val.val)

/-- Packing real profiles and variations. -/
def Psy.pack (c : Config) (B : Set (X 3)) (φ : Source.Profile) : Psy c B :=
  Classical.epsilon fun p => p.funOf = φ

def Force.pack (h : ℕ) (f : Tensor ℝ) : Force h :=
  Classical.epsilon fun p => p.val = f

def PerForce.pack (c : Config) (L : ℝ) (f : Tensor ℝ) : PerForce c L :=
  Classical.epsilon fun p => p.val.val = f

def Feed.dose (u : Feed ℝ) (c : Config) (B : Set (X 3)) (L : ℝ) : Dose c B L :=
  (u.speed, Psy.pack c B u.profile, PerForce.pack c L u.force)

/-- Size condition for raw inputs. -/
structure Feed.Bound (c : Config) (B : Set (X 3)) (h : ℕ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (u : Feed E) : Prop where
  speed : ‖u.speed‖ ≤ r
  support : tsupport u.profile ⊆ B
  profile : CBd (profileReg c) u.profile r
  force : CBd h u.force r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
