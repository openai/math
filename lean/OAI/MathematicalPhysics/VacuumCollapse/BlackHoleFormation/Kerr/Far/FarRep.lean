module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Conormal

/-!
# Rotation commutators (definitions)

For tensor quantities we accompany rotation derivatives by infinitesimal
rotations of the components, using a fixed representation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open scoped Matrix

def eps (i j k : Fin 3) : ℝ :=
  ((Pi.single i 1 : V 3) ⨯₃ Pi.single j 1) k

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev End := E →L[ℝ] E

/-- Action of infinitesimal rotations. -/
structure Rep where
  rot : Fin 3 → End E

namespace Rep

variable {E}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : Zero (Rep E) := ⟨⟨0⟩⟩

def Valid (σ : Rep E) : Prop :=
  ∀ (i j : Fin 3) (u : E),
    σ.rot i (σ.rot j u) - σ.rot j (σ.rot i u) =
      ∑ k, eps i j k • σ.rot k u

def op (σ : Rep E) : Axis → End E
  | .time | .radial => 0
  | .ang i => σ.rot i

def D (σ : Rep E) (a : Axis) (f : V 4 → E) (z : V 4) : E :=
  Z a f z - σ.op a (f z)

def hom (σ : Rep E) (τ : Rep F) : Rep (E →L[ℝ] F) where
  rot i :=
    ContinuousLinearMap.compL ℝ E F F (τ.rot i) -
    (ContinuousLinearMap.compL ℝ E E F).flip (σ.rot i)

variable (σ : Rep E) (τ : Rep F) (a : Axis) (i : Fin 3) (f : E →L[ℝ] F) (u : E)

@[simp] theorem rot_zero : (0 : Rep E).rot = 0 := rfl

theorem valid_zero : (0 : Rep E).Valid := by intro i j u; simp

@[simp] theorem op_zero : (0 : Rep E).op a = 0 := by cases a <;> rfl

@[simp] theorem op_time : σ.op .time = 0 := rfl

@[simp] theorem op_radial : σ.op .radial = 0 := rfl

@[simp] theorem op_ang : σ.op (.ang i) = σ.rot i := rfl

theorem hom_rot :
    (σ.hom τ).rot i f = (τ.rot i).comp f - f.comp (σ.rot i) :=
  rfl

theorem hom_op :
    (σ.hom τ).op a f = (τ.op a).comp f - f.comp (σ.op a) := by
  cases a
  · simp
  · simp
  · exact hom_rot ..

@[simp] theorem hom_op_apply :
    (σ.hom τ).op a f u = τ.op a (f u) - f (σ.op a u) := by rw [hom_op]; rfl

@[simp] theorem hom_rot_apply :
    (σ.hom τ).rot i f u = τ.rot i (f u) - f (σ.rot i u) := rfl

end Rep
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
