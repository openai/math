module

public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Reading the direction identification on actual rays
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.Belt

open NumberTheory.Langlands

open scoped Ac
open EBT Finish

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}


variable {L : LForm P}
open _root_.Filter

attribute [local instance] BT.cat

theorem from_ray {f : ℝ → L.Cell} (h : IsGeoRay f) :
    ∃! F : Score2 (Sb P), ∀ t, 0 ≤ t → (L.velocity F).ray (f 0) t = f t := by
  refine ⟨L.velocity.symm (titsEnd f), ?_, ?_⟩
  · intro t ht
    rw [IsometryEquiv.apply_symm_apply, h.titsEnd_ray ht]
  · intro F hF
    apply L.velocity.injective
    rw [IsometryEquiv.apply_symm_apply]
    exact Tits.unique (f 0) (fun _ ht ↦ (hF _ ht).trans (h.titsEnd_ray ht).symm)

theorem parallel (x y : L.Cell) (F G : Score2 (Sb P)) :
    (∃ M, ∀ t, 0 ≤ t → dist ((L.velocity F).ray x t) ((L.velocity G).ray y t) ≤ M)
      ↔ F = G := by
  constructor
  · rintro ⟨M,hM⟩
    apply L.velocity.injective
    refine Tits.unique x (fun t ht ↦ ?_)
    simpa using ((L.velocity F).isGeoRay x).asymptotic_bounded (L.velocity G) y M
      ((eventually_ge_atTop 0).mono hM) ht
  · rintro rfl
    exact ⟨dist x y, fun _ _ ↦ (L.velocity F).ray_dist_le ..⟩

end OAI.Geometry.Langlands.Belt
