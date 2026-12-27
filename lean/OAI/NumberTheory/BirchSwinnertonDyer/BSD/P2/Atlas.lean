module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl

/-!
# Chosen atlas and its controlled families

Fixing one atlas reduces the number of explicit parameters
in applications of the matrix-sheaf API. Like the mass class, it is
treated as typeclass data (a choice; no uniqueness assertion).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

class AtlasOf (P : Type*) {W : Type*} [AddCommGroup P] [PartialOrder P] [Apart P]
    [AddCommGroup W] [PartialOrder W] [Mass P W] where
  atlas : Atlas P


variable (P : Type*) [AddCommGroup P] [PartialOrder P] [Apart P]

abbrev atlas {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass P W] [AtlasOf P] :
    Atlas P := AtlasOf.atlas

variable [Controls P] [Mass P ℝ] [AtlasOf P]

class ControlsAtlas : Prop where
  controlled_ray : ∀ {ι : Type} {u : ι → ℝ} (b : Bool) (w : Ctrl u ℝ),
    Controlled u (fun i => (atlas P).ray b (w i))

variable [ControlsAtlas P] [ControlsMass P] {ι : Type}

noncomputable instance (u : ι → ℝ) : AtlasOf (Ctrl u P) where
  atlas := {
    ray := fun b => {
      toFun := fun w => ⟨_, ControlsAtlas.controlled_ray (P := P) b w⟩
      map_zero' := Ctrl.ext <| funext fun _ => map_zero ((atlas P).ray b)
      map_add' := fun _ _ => Ctrl.ext <| funext fun _ => map_add ((atlas P).ray b) _ _
      monotone' := fun _ _ h i => ((atlas P).ray b).monotone' (h i) }
    mass_ray := fun _ _ => Ctrl.ext <| funext fun _ => (atlas P).mass_ray _ _
    apart_ray := fun hx hy i => (atlas P).apart_ray (hx i) (hy i) }

@[simp] theorem atlas_ctrl_ray {u : ι → ℝ} (b : Bool) (w : Ctrl u ℝ) (i : ι) :
    ((atlas (Ctrl u P)).ray b w) i = (atlas P).ray b (w i) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
