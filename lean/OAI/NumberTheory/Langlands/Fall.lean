module

public import OAI.NumberTheory.Langlands.Internal
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.NumberTheory.Langlands.ConeSumMap
import Mathlib.Tactic.LinearCombination

/-!
Fall: grade, then project onto repeated flags.
A homogeneous contraction keeping a pairing lower bound, useful for
crossing tests over many widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable {I : Type} {U : UFrame I}

namespace CutSeq

open Langlands

variable (X : CutSeq.{0,0} U) (B : Batch.{0,0} U)

def unrepeat (z : (X.power B).Flags) : X.Flags :=
  haveI : Nonempty X.Flags := ⟨0⟩
  Classical.epsilon (fun y => X.repeatFlag B y = geoProj (Set.range (X.repeatFlag B)) z)

theorem radius_repeatFlag (y : X.Flags) : dist (X.repeatFlag B y) 0 = dist y 0 := by
  rw [← X.repeatFlag_zero B, (X.isometry_repeatFlag B).dist_eq]

private theorem cone : IsGeoCone (Set.range (X.repeatFlag B)) where
  zero_mem := ⟨0, X.repeatFlag_zero B⟩
  add_mem := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_, (X.isometry_repeatFlag B).coneAdd (X.repeatFlag_zero B) x y⟩
  dilate_mem := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨_, (X.isometry_repeatFlag B).dilate (X.repeatFlag_zero B) a x⟩

variable [CutRepAPI]

private theorem complete : IsComplete (Set.range (X.repeatFlag B)) :=
  haveI := CutRepAPI.complete X
  (X.isometry_repeatFlag B).isUniformInducing.isComplete_range


theorem unrepeat_proj (z : (X.power B).Flags) :
    IsGeoProj (Set.range (X.repeatFlag B)) z (X.repeatFlag B (X.unrepeat B z)) := by
  have hp := (X.cone B).geoConvex.isGeoProj (X.complete B) ⟨_,(X.cone B).zero_mem⟩ z
  have he : X.repeatFlag B (X.unrepeat B z) = geoProj _ z :=
    Classical.epsilon_spec hp.mem
  rwa [he]

@[simp] theorem unrepeat_repeatFlag (y : X.Flags) : X.unrepeat B (X.repeatFlag B y) = y :=
  (X.isometry_repeatFlag B).injective
    ((X.unrepeat_proj B _).unique (isGeoProj_self ⟨_,rfl⟩))

theorem contraction_unrepeat : ConeContraction (X.unrepeat B) where
  dist_le z z' := by
    rw [← (X.isometry_repeatFlag B).dist_eq]
    exact (X.unrepeat_proj B z).dist_le (X.unrepeat_proj B z')
  map_dilate a z := by
    apply (X.isometry_repeatFlag B).injective
    rw [(X.isometry_repeatFlag B).dilate (X.repeatFlag_zero B), (X.unrepeat_proj B _).eq,
      (X.unrepeat_proj B z).eq, ((X.cone B).projection (X.complete B)).map_dilate]

theorem le_pairing_unrepeat (z : (X.power B).Flags) (y : X.Flags) :
    pairing z (X.repeatFlag B y) ≤ pairing (X.unrepeat B z) y := by
  have he : dist (X.unrepeat B (X.repeatFlag B y)) 0 = dist (X.repeatFlag B y) 0 := by
    rw [unrepeat_repeatFlag, radius_repeatFlag]
  simpa only [unrepeat_repeatFlag] using (X.contraction_unrepeat B).pairing_le he z

end CutSeq


namespace GradeSeq

variable (X : GradeSeq.{0,0} U) {w v : I → PosReal} (D : WidthDiv U w v)

def fall (z : (X.win w).Flags) : (X.win v).Flags :=
  (X.win v).unrepeat D.batch (X.grade D z)

variable [CutRepAPI]

theorem contraction_fall : ConeContraction (X.fall D) :=
  ((X.win v).contraction_unrepeat D.batch).comp (X.contraction_grade D)

theorem test_le_pairing_fall (z : (X.win w).Flags) (y : (X.win v).Flags) :
    X.test D z y ≤ pairing (X.fall D z) y :=
  (X.win v).le_pairing_unrepeat D.batch _ _

theorem Grades.fall_eq {X : GradeSeq.{0,0} U} {D} {z : (X.win w).Flags} {y : (X.win v).Flags}
    (h : X.Grades D z y) : X.fall D z = y := by
  rw [fall, h.eq, CutSeq.unrepeat_repeatFlag]

theorem fall_min (z : (X.win w).Flags) (y : (X.win v).Flags) :
    dist (X.fall D z) y ^ 2 + (dist (X.fall D z) 0 ^ 2 - 2 * X.test D z (X.fall D z)) ≤
      dist y 0 ^ 2 - 2 * X.test D z y := by
  have h := ((X.win v).unrepeat_proj D.batch (X.grade D z)).obtuse _ ⟨y,rfl⟩
  rw [((X.win v).isometry_repeatFlag D.batch).dist_eq, dist_sq_eq,
    dist_sq_eq (X.grade D z) ((X.win v).repeatFlag D.batch y),
    CutSeq.radius_repeatFlag, CutSeq.radius_repeatFlag] at h
  unfold test fall
  linear_combination h


theorem fall_change (D' : WidthDiv U w v) (z : (X.win w).Flags) : X.fall D z = X.fall D' z := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  have h := X.fall_min D' z (X.fall D z)
  rw [dist_comm, X.test_change D' D, X.test_change D' D] at h
  refine le_antisymm ?_ (sq_nonneg _)
  linear_combination (h + X.fall_min D z (X.fall D' z)) / 2

end OAI.NumberTheory.Langlands.GradeSeq
