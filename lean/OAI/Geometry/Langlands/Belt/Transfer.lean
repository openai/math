module

public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.AF.LocalExact.LocalExactCForm
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Velocity under extension of local models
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


open CForm

omit [VelocityKit] in
private theorem res {x y : CForm P} {i : Mor Q P} (hi : i.Monic)
    (hi' : restrict hi x ≤ restrict hi y)
    {S : Sb P} (h : S ≤ i.range) :
    restrict S.incl_monic x ≤ restrict S.incl_monic y := by
  rw [le_restrict]
  have g := integral_restrict_self S.incl_monic x
  generalize restrict S.incl_monic x = z at g ⊢
  rw [← hi.lift_seq S.incl (by rwa [Sb.range_incl]), ← integral_restrict hi] at g ⊢
  exact g.mono le_rfl hi'

omit [VelocityKit] in
private theorem prj {x y : CForm P} {p : Mor P Q} (hp : p.Epic)
    (hp' : project hp x ≤ project hp y)
    {S : Sb P} (h : p.ker ≤ S) :
    project S.proj_epic x ≤ project S.proj_epic y := by
  rw [project_le]
  have g := integral_project_self S.proj_epic y
  generalize project S.proj_epic y = z at g ⊢
  rw [← hp.seq_desc S.proj (by rwa [Sb.ker_proj]), ← integral_project hp] at g ⊢
  exact g.mono hp' le_rfl

variable {D : Ac.{u}} [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
variable {F : AF C D} (h : F.LocalExact) (k : F.Scales 1)

theorem map_advance (x : CForm P) (s : Score2 (Sb P)) :
    h.cform k (advance x s) = advance (h.cform k x) (((h.fg_scales k).rankHom P).mapScore2 s) := by
  apply le_antisymm
  · refine le_advance.mpr fun t ↦ ?_
    apply prj ((h.fg_exact k).map_epic (s.gt t).proj_epic)
    · rw [← h.cform_shift, ← h.cform_project, ← h.cform_project, h.cform_le]
      exact le_advance.mp le_rfl t
    · rw [← (h.fg_exact k).sub_ker, Sb.ker_proj, RankHom.toScore_mapScore2,
        RankHom.gt_mapScore]
      exact le_rfl
  · refine advance_le.mpr fun t ↦ ?_
    apply res ((h.fg_exact k).map_monic (s.ge t).incl_monic)
    · rw [← h.cform_shift, ← h.cform_restrict, ← h.cform_restrict, h.cform_le]
      exact advance_le.mp le_rfl t
    · rw [← (h.fg_exact k).sub_range, Sb.range_incl]
      exact le_rfl

theorem map_velocity_ray {L : LForm P} (x : L.Cell) (s : Score2 (Sb P)) (t : ℝ) :
    h.cell k ((L.velocity s).ray x t) =
      ((h.form k L).velocity (((h.fg_scales k).rankHom P).mapScore2 s)).ray (h.cell k x) t := by
  apply Cell.ext
  rw [LForm.velocity_ray_val]
  change h.cform k ((L.velocity s).ray x t).val = advance (h.cform k x.val) _
  rw [L.velocity_ray_val, map_advance]
  exact congrArg _ (Score2.toScore_injective (RankHom.mapScore_scale ..))

end OAI.Geometry.Langlands.Belt
