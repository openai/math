module

public import OAI.Geometry.Langlands.Belt.Affine.Joint
public import OAI.Geometry.Langlands.Belt.Tracks
public import OAI.NumberTheory.Langlands.LForm.Chart.BoundedRays

/-!
# Joint velocities in bounded lattices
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


namespace Tracks

open CategoryTheory.Langlands

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {L : LForm P} {M : LForm Q}
variable {A B : FB C} (l : L.Chart A) (m : M.Chart B)
variable {f : E → BL A} {g : E → BL B} (hf : Tracks d₂ f) (hg : Tracks d₂ g)
variable {ι : Type*} (b : Module.Basis ι ℝ E)

include hf

omit [VelocityKit] in
theorem embedded : Affine (fun x ↦ l.embed (f x)) :=
  letI := cell_cat L
  hf.affine_map l.embed l.dist_embed

theorem velocity (v x : E) :
    l.HasVelocity (fun t ↦ f (x + t • v)) ((hf.embedded l).vector v) := by
  intro t ht
  simp only [zero_smul, add_zero]
  exact ((hf.embedded l).ray v x ht).symm

theorem bounded (v : E) : ((hf.embedded l).vector v).Bounded :=
  (hf.velocity l v 0).spec.2

variable [RealizationKit.{u}] [LocalCore C] [SemTensor C] [TailTensor C]

theorem integral (v x : E) :
    (l.put (f x)).IntegralMeter ((hf.embedded l).meter v) :=
  CForm.integralMeter_mk.mp ((hf.embedded l).integral v x)

theorem joint_integral (x : E) :
    (l.put (f x)).IntegralMeter ((hf.embedded l).joint b) :=
  CForm.integralMeter_mk.mp ((hf.embedded l).joint_integral b x)

theorem intertwine (j : Mor P Q)
    (h : ∀ x, (l.put (f x)).Integral (m.put (g x)) j) (s : Set (ι → ℝ)) :
    ((hf.embedded l).joint b).proj s ≫ₐ j =
      j ≫ₐ ((hg.embedded m).joint b).proj s :=
  (hf.embedded l).intertwine (hg.embedded m) b j
    (fun x ↦ (CForm.integral_mk ..).mpr (h x)) s

end Tracks

end OAI.Geometry.Langlands.Belt
