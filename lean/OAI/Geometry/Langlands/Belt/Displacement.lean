module

public import OAI.NumberTheory.Langlands.LForm.Chart.BoundedRays
public import OAI.NumberTheory.Langlands.VelocityTensor
import OAI.NumberTheory.Langlands.LForm.CellConv
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.VelocityLaws

/-!
# Displacement ledger and tensor velocities for bounded lattice rays
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.Belt

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open EBT Finish

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}


variable {L : LForm P} {M : LForm Q} {A B : FB C}
variable {a : L.Chart A} {b : M.Chart B}
variable {f : ℝ → BL A} {g : ℝ → BL B} {F : Score2 (Sb P)} {G : Score2 (Sb Q)}

theorem lattice_displacement (h : a.HasVelocity f F) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    displacement (f s) (f (s+t)) = (F.scale t).law := by
  have := BT.cat L.Cell
  rw [← a.displacement_embed, h _ hs, h _ (add_nonneg hs ht), ← Tits.ray_ray _ _ hs ht,
    L.velocity_displacement]

variable [LocalCore C] [SemTensor C] [TailTensor C]

theorem lattice_tensor (h : a.HasVelocity f F) (k : b.HasVelocity g G) :
    (a.tensor b).HasVelocity (fun t ↦ (f t).tensor (g t)) (FG.tensorFlag F G) := by
  intro t ht
  simp only [a.embed_tensor, LForm.velocity_ray_tensor, h _ ht, k _ ht]

end OAI.Geometry.Langlands.Belt
