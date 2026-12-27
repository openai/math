module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Channel

/-! # Finite arithmetic formula for the Spot wire -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec
open Rect Shore Rope

abbrev sweep : Slab := ⟨r₀.z,r₀.ell⟩

lemma sweep_beam : sweep ≤ beam := ⟨base_le,le_rfl⟩
lemma sweep_base : sweep ≤ baseBand := ⟨le_rfl,beam_le⟩

variable {R : P2.Realization} {X : Shore R} (p : X.QPilot)

/-- Extend the beam by zero before lifting. -/
def pan : (sheet p).K beam ⟶ (fog R).obj (X.Γ r₀.ell 0) :=
  (sheet p).pad sweep_beam ≫ cup p sweep 0

lemma pan_glance {I} (l : sweep ≤ I) :
    pan p ≫ glance p I r₀.ell 0 = (sheet p).move beam I := by
  rw [pan,assoc, ← glance_proj p l, cup_glance_assoc]
  exact (sheet p).pad_proj_move ..

end BSD.P4.Rec
namespace BSD.P4.Basin
open Rec Rect Shore Rope

attribute [local instance_reducible] Lens.nominal P2.Box.base

variable (B : Basin) (Y : Primary)

abbrev rack := B.stand Y r₀.ell

abbrev test (a : Test P₀) := (B.rope Y).obj a

abbrev traveler (a : Test P₀) : (B.test Y a).QPilot :=
  B.buoyPilot Y (B.bay (B.inlet.star a))

abbrev water (a : Test P₀) (I) :=
  (cabinAQ _).obj (B.canopy.step Y (B.inlet.star a).val I)

abbrev meter (a : Test P₀) (I) :
    B.water Y a I ≅ (sheet (B.traveler Y a)).K I :=
  B.back.mic Y (B.rim_here (B.inlet.star a)) I

abbrev loud (n j) := P₀.cell 1 n j

abbrev echoPage (X : Shore B.R) := (fog B.R).obj (X.Γ r₀.ell 0)

/-- The reading component coming from one test. -/
def scanLine (b : Rest) (n) : B.pier Y 1 n ⟶ B.lane Y (b.idx n) :=
  match b with
  | .echo => B.readOld Y n
  | .new => B.readNew Y n

def lead (n j) (b : Rest) : B.test Y (loud n j) ⟶ B.lane Y (b.idx n) :=
  B.pierι Y 1 j ≫ B.scanLine Y b n

def score (n j) :
    B.echoPage (B.test Y (loud n j)) ⟶ (B.rack Y).term n :=
  (B.rack Y).output n fun b =>
    shot (B.lead Y n j b) (B.lanePilot Y _) beam r₀.ell 0 ≫
    (B.refrain Y).raise r₀.ν r₀.ell _

def highBeat (n j) :
    B.water Y (loud n j) beam ⟶ (B.rack Y).term n :=
  (B.meter Y _ _).hom ≫ pan (B.traveler Y (loud n j)) ≫ B.score Y n j

abbrev fathom := (B.prism Y lake_iris).map (cabinAQ _)

abbrev flame (n) := (cabinAQ _).obj ((B.kite Y lakeBed).obj (front n))

abbrev lamp (n) : B.flame Y n ⟶ (B.rack Y).term n :=
  (B.fathom Y).shade (Z:=(B.rack Y).term) ((B.refrain Y).stack.plant r₀.ell) n

abbrev eddy (n) := (B.prism Y lake_iris).twine (B.tuck Y sounder_lake) (front n)

abbrev beamCell (n) := (cabinAQ _).obj ((B.kite Y sounder).obj (front n))

def beamGram (n) : B.beamCell Y n ⟶ (B.rack Y).term n :=
  ∑ j, (cabinAQ _).map (B.chop Y n j beam_hot) ≫ B.highBeat Y n j

def flicker (n) : B.beamCell Y n ⟶ (B.rack Y).term n :=
  (cabinAQ _).map ((B.nip Y sounder_lake).app (front n)) ≫
    (B.lamp Y n - (cabinAQ _).map (B.eddy Y n) ≫ B.beamGram Y n) + B.beamGram Y n

def jet (n) (j : Center n) :=
  seam (B.legal_π D₀ Y (tier Y) j) sounder ≫
    (B.meter Y _ sounder).inv

/-- The entire low-stage readout entry of the delayed stencil. -/
def passageBeat : B.Pluck Y .spot := fun n =>
  ∑ j, B.jet Y n j ≫ B.leg Y n j ≫ B.flicker Y n

end BSD.P4.Basin

namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope Basin
variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

attribute [local instance_reducible] Lens.nominal P2.Box.base IP.const PIP.const Pro.const

abbrev test (a) := E.B.test E.Y a
abbrev pageFill (X : Shore E.B.R) : E.visor.obj (E.B.echoPage X) ⟶ E.tide X :=
  E.flood X r₀.ell 0

@[reassoc] lemma fill_spring
    {X Y : Shore E.B.R} (f : X.restrict E.S ⟶ Y.restrict E.S) (p : Y.QPilot) (I) :
    E.pageFill X ≫ E.spring.map f ≫ E.sip p I =
      E.visor.map (shot f.under p I r₀.ell 0) :=
  E.flood_shot Support.zero f.mem p I

abbrev rake (n) := E.drum.dia E.wharf (E.sound r₀.ν r₀.ell) n

def scanLine (n) (b : Rest) :
    (E.B.pier E.Y 1 n).restrict E.S ⟶ E.x.R (b.idx n) :=
  match b with
  | .echo => (E.B.readOld_in E.p.guard E.y.good n).restrict
  | .new => (E.B.readNew_in E.p.guard E.y.good n).restrict

def lead (n j) (b : Rest) :
    (E.test (loud n j)).restrict E.S ⟶ E.x.R (b.idx n) :=
  (E.B.pierι_in E.Y 1 j).restrict ≫ E.scanLine n b

lemma lead_under (n j b) : (E.lead n j b).under = E.B.lead E.Y n j b := by cases b <;> rfl

lemma read_rake (n j b) :
    E.blue.read n j ≫ E.rake n ≫ E.wharf.tap b n =
      E.spring.map (E.lead n j b) ≫ E.sound r₀.ν r₀.ell _ := by
  have w :
      E.blue.read n j =
        E.spring.map (E.B.pierι_in E.Y 1 j).restrict ≫
          E.drum.output n (fun b => E.spring.map (E.scanLine n b)) :=
    E.B.read_expand E.p.guard E.y.good E.spring E.blue.x n j
  rw [w,assoc,rake,Slots.dia_tap,Slots.output_tap_assoc,lead,E.spring.map_comp,assoc]

lemma rake_score (n j) :
    E.pageFill (E.test (loud n j)) ≫ E.blue.read n j ≫ E.rake n =
      E.visor.map (E.B.score E.Y n j) := by
  refine E.wharf.tap_ext n (fun b => ?_)
  rw [assoc,assoc,E.read_rake,sound]
  refine (E.fill_spring_assoc (Y:=E.X (b.idx n)) (E.lead n j b) (E.L.pilot _) beam _).trans ?_
  rw [E.lead_under]
  erw [← Slots.map_tap (E.B.rack E.Y),← E.visor.map_comp (E.B.score ..),
    Basin.score,Slots.output_tap]; exact (E.visor.map_comp _ _).symm


lemma gauge_rake (n j) {Z : PIP C} (x : Z ⟶ E.blue.cell 1 n j)
    (z : x ≫ E.sip (E.pilot (E.pole n j)) baseBand = 0) :
    x ≫ E.gauge (E.pole n j) beam ≫ E.echoGram n j =
      x ≫ E.blue.read n j ≫ E.rake n := by
  let s := E.scope.scan 1 n j
  have w : x ≫ s.p ≫ s.tail r₀.z = x ≫ s.p ≫ s.tail r₀.ν := by
    rw [← sub_eq_zero,← comp_sub,← comp_sub]
    exact (E.gauge_zero (s:=E.pole n j) (I:=baseBand) z_pos base_le x).mpr
      ((E.sip_zero (s:=E.pole n j) (I:=baseBand) x).mp z)
  rw [E.gauge_echoGram,swell,assoc,assoc,← assoc s.p,← assoc,← w,assoc,assoc,
    E.scope.start_assoc,E.scope.on_mer_assoc]
  exact congrArg (x ≫ E.blue.read n j ≫ ·) (E.here_sound r₀.ell n)

def recast (n j) :
    E.visor.obj ((sheet (E.B.traveler E.Y (loud n j))).K beam) ⟶ E.blue.cell 1 n j :=
  E.visor.map (pan _) ≫ E.pageFill (E.test (loud n j))

lemma recast_sip (n j) {I} (l : sweep ≤ I) :
    E.recast n j ≫ E.sip (E.B.traveler E.Y (loud n j)) I =
      E.visor.map ((sheet (E.B.traveler E.Y (loud n j))).move beam I) := by
  rw [recast,assoc,pageFill,E.flood_sip Support.zero,← E.visor.map_comp,
    pan_glance _ l]

abbrev pourBack (n j) :=
  E.visor.map (E.B.meter E.Y (loud n j) beam).hom ≫ E.recast n j

lemma pour_gauge (n j) :
    E.pourBack n j ≫ E.gauge (E.pole n j) beam = 𝟙 _ := by
  have h : E.recast n j ≫ E.sip (E.pilot (E.pole n j)) beam = 𝟙 _ :=
    (E.recast_sip n j sweep_beam).trans (by rw [Panel.move_self,E.visor.map_id])
  rw [← E.sip_meter,pourBack,assoc,← assoc (E.recast ..),h,id_comp]
  exact (E.visor.mapIso (E.B.meter E.Y (loud n j) beam)).hom_inv_id

lemma pour_zero (n j) :
    E.pourBack n j ≫ E.sip (E.pilot (E.pole n j)) baseBand = 0 := by
  have h : E.recast n j ≫ E.sip (E.pilot (E.pole n j)) baseBand = 0 :=
    (E.recast_sip n j sweep_base).trans (by rw [Panel.move_zero _ (.inr le_rfl),E.visor.map_zero])
  rw [pourBack,assoc,h,comp_zero]

lemma high_formula (n j) :
    E.echoGram n j = E.visor.map (E.B.highBeat E.Y n j) := by
  erw [← id_comp (E.echoGram n j), ← E.pour_gauge n j,assoc,E.gauge_rake _ _ _ (E.pour_zero n j)]
  rw [pourBack,recast,assoc,assoc,E.rake_score, ← E.visor.map_comp, ← E.visor.map_comp]
  rfl

lemma eddy (n) :
    E.swirl n = E.vqa.map (E.B.eddy E.Y n) :=
  (Prism.map_twine ..).symm

lemma lamp (n) :
    E.viewLie n = E.visor.map (E.B.lamp E.Y n) := by
  erw [Basin.lamp,Prism.map_shade,Stack.map_plant]
  rfl

lemma light_map (n) : E.lightCell n = E.visor.map (E.B.flicker E.Y n) := by
  have h : E.glare n = E.visor.map (E.B.beamGram E.Y n) := by
    rw [glare, beamGram, E.visor.map_sum]
    simp only [E.high_formula,E.visor.map_comp]
    rfl
  rw [E.light_formula,h,E.eddy,E.lamp, Basin.flicker,E.visor.map_add,
    E.visor.map_comp,E.visor.map_sub,E.visor.map_comp]
  rfl

lemma jet_sip (n j) :
    E.postSip n ≫ E.visor.map (E.B.jet E.Y n j) =
      E.postLeg n j ≫ E.gauge (E.B.pontoon E.Y n j) sounder := by
  have h :
      E.postSip n ≫ E.visor.map (seam (E.B.legal_π D₀ E.Y (tier E.Y) j) sounder) =
        E.postLeg n j ≫ E.sip (E.pilot (E.B.pontoon E.Y n j)) sounder :=
    E.sip_seam ..
  erw [jet,E.visor.map_comp,reassoc_of% h,← E.sip_meter]

lemma passage (n) :
    E.postSip n ≫ E.visor.map (E.B.passageBeat E.Y n) = E.post n := by
  rw [passageBeat,E.visor.map_sum, comp_sum,post]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E.visor.map_comp,reassoc_of% E.jet_sip,E.visor.map_comp,
      E.land_formula, E.light_map]
  rfl

end BSD.P4.Rec.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
