module

public import OAI.NumberTheory.Langlands.LMS.Stage.Cylinders
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.Geometry.Langlands.DilationRecognition
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.RecognitionLevel
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Rectangle laws for stage cylinders

The mixed (local and specialization) length formulas use solar charges
of transverse cylinders.
-/

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

open Arrows

section
variable {C : Ac.{0}} {S T : Scene C} {X : C}

private theorem j_of_isZero (R : S.Solar T) (hx : IsZeroA X) (x : S.P X) (y : T.P X) :
    R.J x y = 0 := by
  unfold Scene.Solar.J
  have e (t) : R (dilate t x) = y := T.eq_of_isZero hx ..
  simp_rw [e]
  rw [S.eq_of_isZero hx x 0]
  simp
  exact tendsto_const_nhds.limUnder_eq

private theorem lamp [S.IsCone] [RecognitionAPI.{0}] (i : S.Indicators) (u v : Sb (i.gen X)) :
    (len _).sb (u ⊓ v) = pairing (i.lens.read u) (i.lens.read v) := by
  rw [← i.lamp_val, ← i.lamp_val, pairing_lamp, ← map_inf, i.rk_lamp]

end

namespace LMS.Stage
open Rows
variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
variable [AtlasTheory] (U : Stage C n)
variable {g h : Grade C} {X : block g} {Y : block h}

public theorem pairing_rect (x : (U.table g).gen.P X) (y : (U.table h).gen.P Y) :
    pairing ((U.leftCyl g Y).gen x) ((U.rightCyl X h).gen y) = rk x * rk y := by
  by_cases hx : IsZeroA X
  · rw [Scene.eq_of_isZero _ (isZero_tensor_left hx)
      ((U.leftCyl g Y).gen x) 0, Scene.rk_of_isZero _ hx]
    simp [pairing, dist_comm]
  by_cases hy : IsZeroA Y
  · rw [Scene.eq_of_isZero _ (isZero_tensor_right hy)
      ((U.leftCyl g Y).gen x) 0, Scene.rk_of_isZero _ hy]
    simp [pairing, dist_comm]
  obtain ⟨A, ⟨j⟩⟩ := frame hx
  obtain ⟨B, ⟨k⟩⟩ := frame hy
  obtain ⟨x, rfl⟩ := ((U.link g).gen.pack j).surjective x
  obtain ⟨y, rfl⟩ := ((U.link h).gen.pack k).surjective y
  rw [U.leftCyl_pack_gen j k, U.rightCyl_pack_gen j k,
    SceneBridge.pairing_pack, ← cross_eq_pairing, cross_eq_of_pure, Row.dim_mul,
    SceneBridge.rk_pack, SceneBridge.rk_pack]
  ac_rfl

public theorem j_rect_left [JTheory.{0}] (i)
    (x : (U.table g).gen.P X) (y : ((U.table h).loc i).P Y) :
    ((U.table (g*h)).sun i).J ((U.leftCyl g Y).gen x) ((U.rightCyl X h).loc i y) =
      rk x * rk y := by
  by_cases hx : IsZeroA X
  · rw [j_of_isZero _ (isZero_tensor_left hx), Scene.rk_of_isZero _ hx, zero_mul]
  by_cases hy : IsZeroA Y
  · rw [j_of_isZero _ (isZero_tensor_right hy), Scene.rk_of_isZero _ hy, mul_zero]
  obtain ⟨A, ⟨j⟩⟩ := frame hx
  obtain ⟨B, ⟨k⟩⟩ := frame hy
  obtain ⟨x, rfl⟩ := ((U.link g).gen.pack j).surjective x
  obtain ⟨y, rfl⟩ := (((U.link h).loc i).pack k).surjective y
  rw [U.leftCyl_pack_gen j k, U.rightCyl_pack_loc i j k,
    (U.link _).j_pack, (U.R i).laws.J_mul, Row.dim_mul,
    (U.R i).laws.J_zero_right, (U.R i).laws.J_zero_left,
    rk_zero, zero_mul, add_zero, zero_add, add_zero,
    SceneBridge.rk_pack, SceneBridge.rk_pack]
  ac_rfl

public theorem j_rect_right [JTheory.{0}] (i)
    (x : ((U.table g).loc i).P X) (y : (U.table h).gen.P Y) :
    ((U.table (g*h)).sun i).J ((U.rightCyl X h).gen y) ((U.leftCyl g Y).loc i x) =
      rk x * rk y := by
  by_cases hx : IsZeroA X
  · rw [j_of_isZero _ (isZero_tensor_left hx), Scene.rk_of_isZero _ hx, zero_mul]
  by_cases hy : IsZeroA Y
  · rw [j_of_isZero _ (isZero_tensor_right hy), Scene.rk_of_isZero _ hy, mul_zero]
  obtain ⟨A, ⟨j⟩⟩ := frame hx
  obtain ⟨B, ⟨k⟩⟩ := frame hy
  obtain ⟨x, rfl⟩ := (((U.link g).loc i).pack j).surjective x
  obtain ⟨y, rfl⟩ := ((U.link h).gen.pack k).surjective y
  rw [U.leftCyl_pack_loc i j k, U.rightCyl_pack_gen j k,
    (U.link _).j_pack, (U.R i).laws.J_mul, Row.dim_mul,
    (U.R i).laws.J_zero_right, (U.R i).laws.J_zero_left,
    rk_zero, zero_mul, add_zero, zero_add, zero_add,
    SceneBridge.rk_pack, SceneBridge.rk_pack]
  ac_rfl

variable [AtlasTheorem]

private theorem meet_loss (i)
    (u : Sb ((U.table g).ar.gen X)) {a b} (z : Sb ((U.table g).ar.win i X a b)) :
    (len _).sb ((U.table g).ar.sp i u a b ⊓ z) =
      ((U.table g).sun i).J ((U.table g).gen.indicators.lens.read u)
        ((((U.table g).loc i).windows.lens a b).read (X := X) z) - a * (len _).sb u := by
  exact eq_sub_of_add_eq
    ((((U.table g).sun i).laws (U.table g).gen.indicators
      ((U.table g).loc i).windows).loss u z).symm

private theorem win_len (i) {a b} (z : Sb ((U.table g).ar.win i X a b)) :
    (len _).sb z =
      rk ((((U.table g).loc i).windows.lens a b).read (X := X) z) - a * blockDim X := by
  rw [← (U.place i).mass]
  exact (((U.table g).loc i).windows.lens a b).len_sb z

variable [Scene.LiftTheorem]

public theorem leftCyl_scales (g) (Y : block h) : (U.leftCyl g Y).ar.Scales (blockDim Y) :=
  (U.leftCyl g Y).tracks_ar.scales (U.leftCyl_valid g Y)

public theorem rightCyl_scales (X : block g) (h) : (U.rightCyl X h).ar.Scales (blockDim X) :=
  (U.rightCyl X h).tracks_ar.scales (U.rightCyl_valid X h)

public theorem len_rect [RecognitionAPI.{0}]
    (u : Sb ((U.table g).ar.gen X)) (v : Sb ((U.table h).ar.gen Y)) :
    (len _).sb ((U.leftCyl g Y).ar.genSub u ⊓ (U.rightCyl X h).ar.genSub v) =
      (len _).sb u * (len _).sb v := by
  refine (lamp (U.table (g*h)).gen.indicators _ _).trans ?_
  rw [(U.leftCyl g Y).tracks_ar.read_genSub, (U.rightCyl X h).tracks_ar.read_genSub,
    pairing_rect, Scene.Indicators.rk_read, Scene.Indicators.rk_read]
  rfl

public theorem len_rect_left [JTheory.{0}] (i)
    (u : Sb ((U.table g).ar.gen X)) {a b} (v : Sb ((U.table h).ar.win i Y a b)) :
    (len _).sb ((U.leftCyl g Y).ar.winSub i ((U.table g).ar.sp i u a b) ⊓
      (U.rightCyl X h).ar.winSub i v) = (len _).sb u * (len _).sb v := by
  rw [(U.leftCyl_scales g Y).sp, meet_loss,
    (U.leftCyl g Y).tracks_ar.read_genSub, (U.rightCyl X h).tracks_ar.read_winSub,
    (U.leftCyl_scales g Y).genSub_sb, j_rect_left, Scene.Indicators.rk_read, win_len]
  ring!

public theorem len_rect_right [JTheory.{0}] (i)
    {a b} (u : Sb ((U.table g).ar.win i X a b)) (v : Sb ((U.table h).ar.gen Y)) :
    (len _).sb ((U.leftCyl g Y).ar.winSub i u ⊓
      (U.rightCyl X h).ar.winSub i ((U.table h).ar.sp i v a b)) =
      (len _).sb u * (len _).sb v := by
  rw [inf_comm, (U.rightCyl_scales X h).sp, meet_loss,
    (U.rightCyl X h).tracks_ar.read_genSub, (U.leftCyl g Y).tracks_ar.read_winSub,
    (U.rightCyl_scales X h).genSub_sb, j_rect_right, Scene.Indicators.rk_read, win_len]
  ring!

public theorem d_rect_ar (hr : U.ht.Rect)
    (u : Sb ((U.table g).ar.gen X)) (v : Sb ((U.table h).ar.gen Y)) :
    (len _).sb v * (U.table g).ar.d X u + (len _).sb u * (U.table h).ar.d Y v ≤
      (U.table (g*h)).ar.d _
        ((U.leftCyl g Y).ar.genSub u ⊓ (U.rightCyl X h).ar.genSub v) := by
  change _ ≤ (U.table (g*h)).d _ ((U.table (g*h)).gen.indicators.lens.read (_ ⊓ _))
  rw [Scene.Lens.read_inf, (U.leftCyl g Y).tracks_ar.read_genSub,
    (U.rightCyl X h).tracks_ar.read_genSub]
  have t := U.d_rect _ _ hr ((U.table g).gen.indicators.isLamp u)
    ((U.table h).gen.indicators.isLamp v)
  rw [Scene.Indicators.rk_read, Scene.Indicators.rk_read] at t
  exact t

end LMS.Stage
end OAI.NumberTheory.Langlands
