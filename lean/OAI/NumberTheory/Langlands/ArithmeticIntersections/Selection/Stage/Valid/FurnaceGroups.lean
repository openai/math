module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Furnace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Circle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Export
import OAI.NumberTheory.Langlands.LMS.Embedding

/-! # Kiln group law -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid

open Geometry.Langlands
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)
open ProbabilityTheory
variable {ι : Type} {u v : B.R.Place} {f : ι → B.R.Place} {A : Lab o.proto.kit}

private theorem groups_clean (a : u.Groups f) (x : State (h.loc u).geo A) :
    (h.tile u).tint.clean x ↔ ∀ i, (h.tile (f i)).tint.clean (h.kiln.res (f i) x) := by
  simp_rw [h.clean_iff,h.stamp_res (a.sector _)]
  apply a.ae_rep_iff _ (fun _ y =>
    displacement 0 y = gaussianReal 0 (dist y 0 ^ 2).toNNReal)
  intro i e y
  let F := (a.sector i).port e
  have z : displacement 0 (F y) = displacement 0 y := by
    rw [← F.map_zero]
    apply displacement_eq _ _ (integrable_displacement ..)
    intro s
    rw [callPayoff_displacement, ← F.map_shift, F.gap_map]
  rw [z,F.dist_zero]

private theorem groups_reg (a : u.Groups f) (x : State (h.loc u).geo A) :
    h.kiln.ambient.reg x ↔ ∀ i, h.kiln.ambient.reg (h.kiln.res (f i) x) := by
  change _ ∧ _ ↔ ∀ i, _ ∧ _
  rw [h.groups_clean a,forall_and]
  refine and_congr .rfl ?_
  change (h.guard u).pixels.Reg x ↔ ∀ i, (h.guard (f i)).pixels.Reg (h.kiln.res (f i) x)
  simp_rw [h.pixels_reg,h.stamp_res (a.sector _)]
  exact a.ae_norm_bounded _

private theorem res_reg (a : v.SectorOf u) (x : State (h.loc u).geo A)
    (hx : h.kiln.ambient.reg x) : h.kiln.ambient.reg (h.kiln.res v x) := by
  obtain ⟨_,_,g,i,rfl⟩ := a
  exact (h.groups_reg g x).mp hx i

open _root_.MeasureTheory

theorem smooth (x : State (h.loc u).geo A)
    (hx : h.kiln.ambient.reg x) : (h.guard u).Smooth x :=
  ((h.tile u).polish hx.1 hx.2).1

private theorem port_stamp (a : v.SectorOf u) (x : State (h.loc u).geo A)
    (hx : h.kiln.ambient.reg x) (e : v.Eval) :
    (h.fiber e).stamp ((h.guard v).image (h.kiln.res v x) e) =
      a.port e ((h.fiber (e.expand u)).stamp ((h.guard u).image x (e.expand u))) := by
  rw [(h.guard v).stamp_image (h.smooth _ (h.res_reg a x hx)),
    h.stamp_res a, (h.guard u).stamp_image (h.smooth x hx),
    a.port_rep (h.smooth x hx)]

private theorem restricts (a : v.SectorOf u) : h.kiln.ambient.Restricts u v where
  sun x := by
    rw [← (h.loc v).stamp.inj, h.stamp_res a]
    exact SolarGrouping.res_canSun a (h.rail.stamp x)
  zero A := by
    rw [← (h.loc v).stamp.inj, h.stamp_res a, Print.map_zero, a.system.res_zero,
      Print.map_zero]
  push _ _ := by
    rw [← (h.loc v).stamp.inj, h.stamp_res a, Print.map_push,
      a.system.res_act, Print.map_push, h.stamp_res a]
  tens _ _ := by
    rw [← (h.loc v).stamp.inj, h.stamp_res a, Print.map_tens, a.system.res_act,
      a.system.res_mul, Print.map_tens, h.stamp_res a, h.stamp_res a]
  warm _ _ := by
    rw [← (h.loc v).stamp.inj, h.stamp_res a, LMS.Rail.stamp_warm, h.res_slide a,
      LMS.Rail.stamp_warm, h.stamp_res a]
  reg hx := h.res_reg a _ hx
  eval e _ x y hx hy := by
    change dist ((h.guard v).image (h.kiln.res v x) e) ((h.guard v).image (h.kiln.res v y) e) = _
    rw [← (h.fiber e).dist_stamp, h.port_stamp a _ hx, h.port_stamp a _ hy,
      LMS.Embedding.dist_map]
    rfl

theorem grouped : h.kiln.ambient.Grouped where
  restricts := h.restricts
  res_self {v _} x := by
    change (h.loc v).extract _ = _
    rw [SystemGrouping.res_self, LMS.Rail.extract_stamp]
  res_res {u v w} a b _ x := by
    change (h.loc w).extract _ = _
    rw [h.stamp_res a, SystemGrouping.res_res a b]
  dist_sq {_ _ f u} a _ x y := by
    rw [← (h.loc u).dist_stamp, a.system.dist_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (h.loc (f i)).dist_stamp (h.kiln.ambient.res _ x),
      h.stamp_res (a.sector i), h.stamp_res (a.sector i)]
  exists_state a _ x := h.res_onto a x
  reg_of_parts a _ x := (h.groups_reg a x).mpr

theorem groups : h.kiln.Groups where
  toGrouped := h.grouped
  clean_iff a _ x := h.groups_clean a x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
