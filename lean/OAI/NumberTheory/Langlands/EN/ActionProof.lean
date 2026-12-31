module

public import OAI.NumberTheory.Langlands.EN.Adapted
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
public import OAI.NumberTheory.Langlands.Rack.RayLift
import OAI.NumberTheory.Langlands.Rack.Maximal
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# The adapted Jensen action

From prescribed joint generators, take **all marked families** (common
to maximal joint extensions). Pull this structure back along the lift.
Closure under factor deletion uses centeredness of lifted factors **and**
the product metric downstairs, to ensure boundedness of a factor follows
from boundedness of the product. Ray closure uses isometric lifting of rays.
-/

namespace OAI.NumberTheory.Langlands.EN
namespace ByMark
open Rack

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {K : LabelKit} {G : Geo K} {F : SGFun K.groupoid (Row.core C)}
  (L : LiftGeo G S F) (hL : L.Isometric)
  {Ω : Type} {J : JensenTest Ω} {g : Gens S Ω} (hg : Joint J S g)
  {A B : Lab K} {x : Ω → State G A} {y : Ω → State G B}

include hL

lemma map_bounded : HasBound (fun s ↦ L.map (x s)) ↔ HasBound x := by
  rw [HasBound.iff_dist_le (L.map (0 : State G A)), HasBound.iff_dist_le (0 : State G A)]
  unfold LiftGeo.Isometric at hL
  simp_rw [hL]

include hg

lemma bounded (hx : Mark J S g (fun s ↦ L.map (x s))) : HasBound x :=
  (map_bounded L hL).mp (hx.bounded hg)

lemma left [DeleteAPI.{0, 0}]
    (hxy : Mark J S g (fun s ↦ L.map (x s ⊗ₑ y s))) :
    Mark J S g (fun s ↦ L.map (x s)) := by
  have by' : HasBound y := by
    obtain ⟨c, d⟩ := (bounded L hL hg hxy).dist_le
      ((0 : State G A) ⊗ₑ (0 : State G B))
    refine HasBound.of_dist_le (b := 0) fun s ↦ le_trans ?_ (d s)
    apply le_of_sq_le_sq _ dist_nonneg
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq
      (G.dist_prod (x s) (0 : State G A) (y s) (0 : State G B)).symm
  have h := hxy.act (F.mulIso A B).symm
  simp_rw [L.map_tens, S.act_symm_act] at h
  exact fun _ le fm ↦ DeleteAPI.left fm (h le fm)
    ((map_bounded L hL).mpr by') (fun _ ↦ L.centered _)

variable [DeleteAPI.{0, 0}] [MarkGeoAPI.{0, 0}] [RayLift.{0}]

def action (hg : Joint J S g) (hL : L.Isometric) : JAction G J.h where
  good x := Mark J S g (fun s ↦ L.map (x s))
  bounded := bounded L hL hg
  const_mem := J.const_mem
  bounded_mem := J.bounded
  const _ := Mark.const _
  push e _ hx := by
    simp_rw [L.map_push]
    exact Mark.act hx _
  tens hx hy := by
    simp_rw [L.map_tens]
    exact Mark.act (Mark.mul hx hy) _
  left := left L hL hg
  approx h := MarkGeoAPI.result.approx fun ε he ↦ by
    obtain ⟨y, m, d⟩ := h ε he
    exact ⟨_, m, fun s ↦ (hL ..).trans_le (d s)⟩
  segment hx hy d a b := by
    unfold LiftGeo.Isometric at hL
    apply MarkGeoAPI.result.segment hx hy
    · simp_rw [hL]; exact d
    · simp_rw [hL]; exact a
    · simp_rw [hL]; exact b
  ray ξ _ hx hb t _ := by
    obtain ⟨η, _, r, b⟩ := RayLift.carry _ hL ξ
    simp_rw [r]
    apply MarkGeoAPI.result.ray (o := fun _ ↦ L.map 0) (fun _ ↦ η) (fun _ ↦ rfl)
      (fun _ _ ↦ Mark.const _) hx
    simp_rw [b]
    exact J.harmonic hb

end ByMark

open Rack ByMark in
public theorem liftAction_of [DeleteAPI.{0, 0}] [MarkGeoAPI.{0, 0}] [RayLift.{0}] :
    LiftActionAPI where
  result L hL _ _ _ hg := by
    refine ⟨action L hg hL, ⟨_, hg.marked, fun _ _ h ↦ h⟩, ⟨?_⟩, fun _ _ ↦ Mark.of_mem⟩
    intro _ _ _ hx by' hc he
    exact MarkGeoAPI.result.patch hx ((map_bounded L hL).mpr by')
      (congrArg _ hc) (he.mono fun _ ↦ congrArg _)

end OAI.NumberTheory.Langlands.EN
