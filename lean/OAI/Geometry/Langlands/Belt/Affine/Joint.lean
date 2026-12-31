module

public import OAI.Geometry.Langlands.Belt.Affine.Cross
public import OAI.Geometry.Langlands.Belt.Spectra.Colors
public import OAI.Geometry.Langlands.Belt.Directional

/-!
# Joint velocity meter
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


variable [RealizationKit.{u}] [LocalCore C] [SemTensor C] [TailTensor C]

namespace Affine
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {L : LForm P} {M : LForm Q}
variable {f : E → L.Cell} {g : E → M.Cell} (hf : Affine f) (hg : Affine g)

variable {ι : Type*} (b : Module.Basis ι ℝ E)

theorem commute (v w : E) : (hf.meter v).Commute (hf.meter w) :=
  hf.dir_commute v w (hf.integral v)

/-- Joint meter. Weight coordinates on a basis. -/
def joint (hf : Affine f) (b : Module.Basis ι ℝ E) : Meter (Sb P) (ι → ℝ) :=
  Spectra.colors (s := hf.spectra) hf.commute b

theorem marginal (i : ι) : (hf.joint b).marginal i = hf.meter (b i) :=
  Spectra.marginal (s := hf.spectra) hf.commute b i

theorem read (v : E) :
    (hf.joint b).Read (hf.meter v) (fun x ↦ b.constr ℝ x v) :=
  Spectra.read_colors (s := hf.spectra) hf.commute b v

theorem joint_integral (x : E) :
    CForm.IntegralMeter (f x).val (hf.joint b) := by
  apply via_coords
  intro i
  rw [hf.marginal]
  exact hf.integral _ x

theorem intertwine (j : Mor P Q) (h : ∀ x, CForm.Integral (f x).val (g x).val j)
    (s : Set (ι → ℝ)) :
    (hf.joint b).proj s ≫ₐ j = j ≫ₐ (hg.joint b).proj s := by
  apply Wire.proj
  apply Wire.of_marginals
  intro i
  rw [hf.marginal, hg.marginal]
  exact hf.wire_dir hg _ h

end Affine

end OAI.Geometry.Langlands.Belt
