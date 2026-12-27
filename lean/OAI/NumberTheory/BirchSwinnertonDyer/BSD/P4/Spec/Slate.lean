module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Sand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Ports P3 P3.Vol

open P3.Spec Probe RAb Stone.Privacy
variable (C : Context)

theorem stone_displays (d : C.R.Rect) :
    ((stone C d).grain C.R.q.up).Displays (signal (C.R.field d)) (C.R.embed d EW.Z) where
  mono := inferInstanceAs (Mono (C.R.embed d EW.Z))
  image := Subobject.image_arrow _
  ball r hr _ x := by
    have e : Set.Icc (0:ℤ) (⌊r⌋₊:ℤ) = {z : ℤ | (z:ℝ) ∈ Set.Icc 0 r} := by
      ext
      rw [Int.natCast_floor_eq_floor hr, Set.mem_Icc, Int.le_floor,
        _root_.Set.mem_ofPred, Set.mem_Icc, Int.cast_nonneg_iff]
    change (((C.R.V d).arch.ball r).preimage (C.R.V d).incl) x ↔ _
    rw [C.R.V_ibox_preimage, Part.preimage_apply, ibox, e,
      box_apply (by exact ⟨0, by simpa⟩)]
    refine ⟨loc_sieve _, ?_⟩
    rintro ⟨s,hs,h⟩
    exact ((mem_top _).mp hs).mono (fun a ha => h _ a ha)
  rounds x := loc_sieve _ ((stone C d).rounds C.R.q.up (C.R.V_round d (Part.top_apply x)))

theorem sandstone_interprets :
    (sandstone C).Interprets (signal (C.R.field .base)) := by
  refine ⟨C.R.W.finite.ofReal_dim.symm.trans ?_, _, stone_displays C .base⟩
  exact (congrArg ENNReal.ofReal C.R.W_dim).trans ENNReal.ofReal_one

open P2

section Rectangle
variable (d : C.R.Rect)

def archSpan :
    (C.R.evalLat.obj (C.R.rectW.obj d)).arch ≅ (C.R.V d).arch :=
  (Lat.archFunctor _).mapIso
    (C.R.rep.native.compare (Lat.rawFrame C.R.W.actA) d)

private theorem archSpan_incl (i : d.Index) :
    (Lat.evalIncl C.R.W.actA (C.R.rectW.obj d) i).arch ≫ (archSpan C d).hom =
      (Box.d C.R.VDiagram d i).arch :=
  congrArg Lat.Hom.arch (C.R.rep.native.incl_compare (Lat.rawFrame C.R.W.actA) d i)

theorem span_square :
    (C.R.evalRect EW.Z d).hom ≫ (C.R.V d).incl =
      (sand C (C.R.rectW.obj d)).incl ≫ (archSpan C d).hom.hom := by
  let X := C.R.rectW.obj d
  rw [← cancel_epi (C.R.discIso X).hom]
  change _ = _ ≫ ((C.R.discIso X).inv ≫ (C.R.evalLat.obj X).incl) ≫ _
  rw [Category.assoc (C.R.discIso X).inv, Iso.hom_inv_id_assoc]
  apply (C.R.discFrame X).incl_ext
  intro i
  rw [C.R.incl_discIso_assoc, C.R.incl_evalRect_assoc]
  change _ = (Lat.evalIncl C.R.W.actA X i).disc _ ≫ _ ≫ _
  rw [Lat.Hom.disc_incl_assoc, ← Ban.comp_hom, archSpan_incl]
  exact C.R.disc_eval (Box.valid_d d i)
end Rectangle

variable {C} (D : Raw.Sheet C)

/-- Labels for the sheet rectangle. -/
abbrev slate : Grain (board C ℝ) :=
  (stone C D.rect).grain C.R.q.up

abbrev slateIso : D.W.obj EW.Z ≅ (slate D).disc :=
  D.labelIso.app EW.Z

theorem slate_displays : (slate D).Displays (signal (C.R.field D.rect))
    ((slateIso D).inv ≫ D.labelIso.hom.app EW.Z ≫ C.R.embed D.rect EW.Z) := by
  change (slate D).Displays _ ((slateIso D).inv ≫ (slateIso D).hom ≫ _)
  rw [Iso.inv_hom_id_assoc]
  exact stone_displays C _

open CoeffMod

def castSlate : (sand C D.lamp).Map (slate D) where
  arch := (archSpan C D.rect).hom
  disc := (C.R.wireIso D.rect).hom.app EW.Z
  red _ _ := (C.R.wireIso D.rect).hom.app _
  square := span_square C _
  natural _ _ := ((C.R.wireIso D.rect).hom.naturality _).symm

theorem reverse_slate_square {A : Type*} [Category A] {X Y U V : A}
    (e : X ≅ Y) (f : U ≅ V) {a : X ⟶ U} {b : Y ⟶ V} (h : e.hom ≫ b = a ≫ f.hom) :
    e.inv ≫ a = b ≫ f.inv := by
  rw [← cancel_epi e.hom, e.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
    f.hom_inv_id, Category.comp_id]

def fromSlate : (slate D).Map (sand C D.lamp) where
  arch := (archSpan C D.rect).inv
  disc := (C.R.wireIso D.rect).inv.app EW.Z
  red _ _ := (C.R.wireIso D.rect).inv.app _
  square := reverse_slate_square (C.R.evalRect EW.Z D.rect)
    ((Ban.forget _ _).mapIso (archSpan C D.rect)) (span_square C _)
  natural _ _ := ((C.R.wireIso D.rect).inv.naturality _).symm

def alongSlate {A B E : Grain (board C ℝ)} (f : A.Map B) (g : B.Map E) : A.Map E where
  arch := f.arch ≫ g.arch
  disc := f.disc ≫ g.disc
  red p n := f.red p n ≫ g.red p n
  square := by rw [Category.assoc, g.square, ← Category.assoc, f.square,
    Category.assoc, Functor.map_comp]
  natural p n := by rw [Category.assoc, g.natural, ← Category.assoc, f.natural, Category.assoc]

variable {X : Log.Raw C.R.A}

def stroke (f : D.lamp ⟶ X) : (slate D).Map (sand C X) := alongSlate (fromSlate D) (dust C f)

def back (f : X ⟶ D.lamp) : (sand C X).Map (slate D) := alongSlate (dust C f) (castSlate D)

@[reassoc]
theorem stroke_disc (f : D.lamp ⟶ X) :
    (slateIso D).hom ≫ (stroke D f).disc =
      (D.litAt EW.Z).hom ≫ (C.R.eval.obj EW.Z).map f := by
  let e := C.R.evalRect EW.Z D.rect
  change ((D.litAt EW.Z).hom ≫ e.hom) ≫ e.inv ≫ (C.R.eval.obj EW.Z).map f = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]

@[reassoc]
theorem back_disc (f : X ⟶ D.lamp) :
    (back D f).disc ≫ (slateIso D).inv = (C.R.eval.obj EW.Z).map f ≫ (D.litAt EW.Z).inv := by
  let e := C.R.evalRect EW.Z D.rect
  change ((C.R.eval.obj EW.Z).map f ≫ e.hom) ≫ e.inv ≫ (D.litAt EW.Z).inv = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
