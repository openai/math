module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Hall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.FrameCoords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-!
Archimedean band system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat


open Wide Ribbon
variable {C : Context}

abbrev hereInf : Place ℚ := .infinite ()

structure Ware (C : Context) where
  val : Ribbon
  valid : val.Valid C

instance : Preorder (Ware C) where
  le x y := Restrict x.val y.val
  le_refl _ := Restrict.refl _
  le_trans _ _ _ := Restrict.trans

theorem Ware.short {x y : Ware C} (f : x ⟶ y) : Restrict x.val y.val := leOfHom f

abbrev Ware.T (C : Context) := C.R.W.tameA

@[instance_reducible] def warehouse (C : Context) : Hall (Ware C) (Ware.T C) where
  band := {
    obj X := (X.val.wide C).band hereInf
    map {X Y} _ := (res C X.val Y.val).localMap hereInf
    map_id X := by rw [res_self X.valid, Wide.Hom.localMap_id]
    map_comp {X Y Z} f g := by
      rw [← Wide.Hom.localMap_comp, ((Ware.short f).link X.valid Y.valid).comp
        ((Ware.short g).link Y.valid Z.valid)] }
  co X := ((X.val.frame C).band hereInf).coords
  fits {X Y} f := (Ware.short f).fits X.valid Y.valid hereInf
  tame X := by
    exact ((Ctrl.const _ X.valid).frame_tame.band (.const ..)).coords
  stable {X Y} f := by
    exact ((Ctrl.const _ X.valid).switch_tame (.const _ Y.valid)
      (fun _ => (Ware.short f).switch)).localMap (.const ..)

abbrev casesTri (C : Context) := (warehouse C).rotate

instance {R : Type*} [Ring R] (P : Log.Plot R) : Sums (Log.Raw.tameSys P) where
  exists_pack := ⟨Log.Raw.pack R,inferInstance⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
