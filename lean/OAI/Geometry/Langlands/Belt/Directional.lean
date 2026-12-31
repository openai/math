module

public import OAI.Geometry.Langlands.Belt.Via
public import OAI.Geometry.Langlands.Belt.Station
import OAI.Geometry.Langlands.Belt.Transfer
import OAI.NumberTheory.Langlands.LocalMarks
import OAI.NumberTheory.Langlands.MeterScoreGrid
import Mathlib.Tactic.Module

/-!
# Directional meters integral throughout the affine family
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

attribute [local instance] cell_cat

theorem of_half {L : LForm P} (x : L.Cell) (m : Meter (Sb P) ℝ)
    {v w : Score2 (Sb P)} (hv : m.score = v.toScore) (hw : m.negScore = w.toScore)
    (line : ∀ t : ℝ, 0 < t →
      interp ((L.velocity v).ray x t) ((L.velocity w).ray x t) (1/2) = x) :
    CForm.IntegralMeter x.val m := by
  let r := RealizationKit.get C
  obtain ⟨Y, hy⟩ := r.realizes x.val
  let h := r.h.toLocalExact
  let k := r.k
  let φ := (h.fg_scales k).rankHom P
  apply (via h k hy m).mp
  apply LForm.integralMeter_of_midpoint (x := h.cell k x)
    (F := φ.mapScore2 v) (G := φ.mapScore2 w) hy.symm
  · rw [Meter.score_push, hv]; rfl
  · rw [Meter.negScore_push, hw]; rfl
  · intro t ht
    rw [← map_velocity_ray, ← map_velocity_ray,
      ← (h.cell_isometry k).interp, line t ht]

namespace Affine
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {L : LForm P} {M : LForm Q}
variable {f : E → L.Cell} {g : E → M.Cell} (hf : Affine f) (hg : Affine g)

theorem integral (v x : E) :
    CForm.IntegralMeter (f x).val (hf.meter v) := by
  apply of_half _ _ (hf.score_meter v) (hf.negScore_meter v)
  intro t ht
  rw [hf.ray _ _ ht.le, hf.ray _ _ ht.le, ← hf _ _ (by norm_num) (by norm_num)]
  congr 1
  module

end Affine

end OAI.Geometry.Langlands.Belt
