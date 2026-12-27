module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Driven
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Yardarm.Rise

/-! # Compatibility with bearing on the arithmetic stages -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Basin
open P3.Paired Rec Shore Rect

variable (B : Basin) {Y Z : Primary} (f : Y ⟶ Z)

lemma bearingBand_seam (n i) :
    B.bearingBand f n i = seam (B.legal_hubCoeff D₀ f n) i := by
  rcases le_total i.lo i.hi with h|h
  · rw [bearingBand_eq _ _ _ h,seam_eq _ h]; rfl
  · exact ((sheet _).empty h).eq_of_tgt ..

lemma raise_bearing (s t n) :
    (B.refrain Y).raise s t n ≫ B.bearingMap f t n =
      B.bearingBand f n ⟨s,t⟩ ≫ (B.refrain Z).raise s t n := by
  rw [Loom.raise,Loom.raise,Cuff.enter,Cuff.enter,assoc,inr_bearing,bearingBand_move_assoc]
  rfl

def bearingJ : (B.refrain Y).stack.J ⟶ (B.refrain Z).stack.J :=
  (earth B.R).map (B.pool.mapJ f)

lemma plant_bearing (s) :
    (B.refrain Y).stack.plant s ≫ B.bearingDia f s 1 =
      B.bearingJ f ≫ (B.refrain Z).stack.plant s := by
  have e : ((B.refrain Y).stack.lie s).hom ≫ B.bearingMap f s 0 =
      B.bearingJ f ≫ ((B.refrain Z).stack.lie s).hom := B.lie_bearing f s
  erw [Stack.plant,Stack.plant,assoc,bearingDia, Slots.echo_dia (i:=0)]
  rw [← assoc (B.bearingJ f),← e,assoc]

lemma shade_bearing :
    B.shade Y ≫ B.bearingJ f =
      B.bearingBand f 1 iris ≫ B.shade Z := by
  erw [bearingBand_eq _ _ _ iris_lt.le,shade,shade,← Functor.map_comp _ _ (B.snuff Z),
    coeff_snuff,Functor.map_comp _ (B.snuff Y)]
  rfl

lemma torq_bearing (n) :
    B.torq Y n ≫ B.bearingDia f r₀.ν n =
      B.bearingBand f n iris ≫ B.torq Z n := by
  by_cases h : n=1
  · subst n
    change (_ ≫ (B.refrain Y).stack.plant _) ≫ _ = _
    rw [assoc,plant_bearing,← assoc,shade_bearing,assoc]
    rfl
  · rw [torq,dite_eq_right h,zero_comp,torq,dite_eq_right h,comp_zero]

end BSD.P4.Basin

namespace BSD.P4.Rec.Yardarm
open Rect Shore P3.Paired SharedCat

variable {C : Type*} [Category.{1} C] [Abelian C] (a : Yardarm C)

abbrev vane := a.E.visor

def line (s n) : (a.E.rig.slot s).lane n ⟶ (a.F.rig.slot s).lane n :=
  a.vane.map (a.B.bearingMap a.f s n)

def cell (s i) : (a.E.rig.slot s).term i ⟶ (a.F.rig.slot s).term i :=
  a.vane.map (a.B.bearingDia a.f s i)

def mast : a.E.mast ⟶ a.F.mast := a.vane.map (a.B.bearingJ a.f)

abbrev cap (i) : a.E.rig.head.val i ⟶ a.F.rig.head.val i := a.cell r₀.ν i

lemma cell_dia (s i) :
    a.cell s i = (a.E.rig.slot s).dia (a.F.rig.slot s) (a.line s) i :=
  Slots.map_dia ..

lemma slide (s t i) :
    a.E.rig.slide s t i ≫ a.cell t i = a.cell s i ≫ a.F.rig.slide s t i := by
  have e := congrArg a.vane.map (a.B.bearing_slide a.f s t i)
  rw [Functor.map_comp,Functor.map_comp,Stack.map_slide,Stack.map_slide] at e
  exact e.symm

@[reassoc] lemma root : a.E.rig.root.hom ≫ a.cap 1 = a.mast ≫ a.F.rig.root.hom := by
  have e := congrArg a.vane.map (a.B.plant_bearing a.f r₀.ν)
  rw [Functor.map_comp,Functor.map_comp,Stack.map_plant,Stack.map_plant] at e
  exact e

lemma sip (n I) :
    a.E.portSip n I ≫ a.vane.map (a.B.bearingBand a.f n I) =
      a.world.pair.f n ≫ a.F.portSip n I := by
  rw [a.B.bearingBand_seam]
  exact a.E.sip_seam (a.B.legal_hubCoeff D₀ a.f n)
    ((a.B.enterCoeff a.p.guard a.y.good a.z.good a.f).f n).mem _

lemma sip_post (n I) {Y Z : Hall a.B.R} {z : Y ⟶ Z}
    {y : (a.B.standSheet a.Y n).K I ⟶ Y}
    {w : (a.B.standSheet a.Z n).K I ⟶ Z}
    (h : y ≫ z = a.B.bearingBand a.f n I ≫ w) :
    (a.E.portSip n I ≫ a.vane.map y) ≫ a.vane.map z =
      a.world.pair.f n ≫ a.F.portSip n I ≫ a.vane.map w := by
  erw [assoc, ← a.vane.map_comp,h,a.vane.map_comp, ← assoc]
  exact ((a.sip n I) =≫ a.vane.map w).trans (assoc ..)

lemma sound (s t i) :
    a.E.sound s t i ≫ a.line t i =
      a.world.pair.f i ≫ a.F.sound s t i :=
  a.sip_post _ _ (a.B.raise_bearing a.f s t i)

private lemma p_view (E : Venue C) (s i) :
    (E.D.s i).p ≫ E.knife.view s i =
      E.drum.dia (E.rig.slot s) (E.sound r₀.ν s) i := by
  rw [← E.knife_tail le_rfl, ← E.knife.band_view,
    (E.D.s i).tail_band_assoc le_rfl (le_max_left ..)]

lemma view (s i) :
    a.E.knife.view s i ≫ a.cell s i =
      a.transport.rise i ≫ a.F.knife.view s i := by
  rw [← cancel_epi (a.E.D.s i).p,reassoc_of% (p_view a.E s i),cell_dia,
    a.transport.p_assoc,p_view]
  have e := dia_sq a.E.drum (a.E.rig.slot s) a.F.drum (a.F.rig.slot s) (a.sound r₀.ν s) i
  exact e

private lemma snd_post {D : Type*} [Category* D] [Preadditive D] (X Y : Slots D)
    (f : ∀ i, X.lane i ⟶ Y.lane i) (i) {A B : D}
    {u : X.lane i ⟶ A} {v : Y.lane i ⟶ B} {g : A ⟶ B} (h : u ≫ g = f i ≫ v) :
    ((X.sum i).snd ≫ u) ≫ g = X.dia Y f i ≫ (Y.sum i).snd ≫ v := by
  rw [assoc,h,Slots.dia_snd_assoc]

lemma voltage (i) :
    a.E.voltage i ≫ a.cap i =
      a.world.cx.f i ≫ a.F.voltage i := by
  have e := snd_post a.E.drum a.F.drum a.world.pair.f i
    (a.sip_post _ _ (a.B.torq_bearing a.f i))
  exact e

end BSD.P4.Rec.Yardarm

end OAI.NumberTheory.BirchSwinnertonDyer
