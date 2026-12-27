module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Charge

/-! # Direct readings at the singleton and above -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore Rect

variable {R : P2.Realization} {U : Type} {u : U → ℝ} {I J : Slab}
  {X : U → Shore R} {p : ∀ i, (X i).QPilot}

lemma charge_proj (h : Fair u p) (l : I ≤ J) :
    ChargeAt u 0 (fun i => (sheet (p i)).proj l) :=
  ((charge_cup h I (TightPole.const _ 0)).then0 (charge_glance h J I.hi (TightPole.const _ 0))).congr
    fun i => by rw [← glance_proj (p i) l, cup_glance_assoc]

lemma sounder_iris : sounder ≤ iris :=
  sounder_lake.trans lake_iris

end BSD.P4.Rec

namespace BSD.P4.Basin
open Rec Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore Rect

variable (B : Basin) (Y : Primary)
local notation "L" => (B.refrain Y)
local notation "R" => Loom.stack L

abbrev standSheet (i) := sheet ((L).pilot i)

def torq (n : ℤ) : (B.standSheet Y n).K iris ⟶ (B.stand Y r₀.ν).term n :=
  if h : n = 1 then h.symm.rec (B.shade Y ≫ (R).plant r₀.ν) else 0

lemma charge_torq : ChargedLo 0 (B.torq Y) := by
  have g := (L).easy_slot r₀.ν
  obtain ⟨_,h⟩ := ChargeAt.at_point (f := B.torq Y)
    (easy_sheet (B.chorus Y).fair iris) g.term 1
    ((B.potent_shade Y).comp (((L).whole_lie _).potent.comp (g.echo.potent 0)))
    (fun i hi => dite_eq_right hi)
  exact h.hurry_to_core 0

def now (n) : (B.standSheet Y n).K sounder ⟶ (B.stand Y r₀.ell).term n :=
  (B.standSheet Y n).proj sounder_iris ≫ B.torq Y n ≫ (R).slide r₀.ν r₀.ell n +
    (B.standSheet Y n).proj sounder_beam ≫ (L).raise r₀.ν r₀.ell n ≫
      ((B.stand Y r₀.ell).sum n).inr

lemma charge_now : ChargedLo 0 (B.now Y) :=
  let h := (B.chorus Y).fair
  ((charge_proj h sounder_iris).then0 ((B.charge_torq Y).then0 ((L).charge_slide ..))).add
    ((charge_proj h sounder_beam).then0
      (((L).charge_raise ..).then0 ((L).easy_slot _).sum.inr))

end BSD.P4.Basin

namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

def voltage (n) : E.drum.term n ⟶ E.rig.head.val n :=
  (E.drum.sum n).snd ≫ E.portSip n iris ≫ E.visor.map (E.B.torq E.Y n)

@[reassoc] lemma inr_voltage (n) :
    (E.blue.x n).inr ≫ E.voltage n = E.portSip n iris ≫ E.visor.map (E.B.torq E.Y n) :=
  (E.drum.sum n).inr_snd_assoc _

lemma voltage_one :
    (E.blue.x 1).inr ≫ E.voltage 1 =
      E.portSip 1 iris ≫ E.visor.map (E.B.shade E.Y) ≫ E.rig.root.hom := by
  erw [inr_voltage,Basin.torq,dite_eq_left rfl,E.visor.map_comp,Stack.map_plant]
  rfl

abbrev viewPort : (E.foil iris).obj (front 1) ⟶ E.mast := E.vqa.map (E.B.slice E.Y)

lemma eye_read :
    (E.prism lake_iris).eye =
      (E.Narrow lake_iris).app (front 1) ≫ E.viewPort := by
  erw [prism, ← Prism.map_eye,E.B.prism_eye,E.vqa.map_comp]
  rfl

lemma viewport :
    E.viewPort = E.tastings iris ≫ E.visor.map (E.B.shade E.Y) := by
  let r := thick_single (n:=E.Y.height) (E.B.axis 0) iris
  have := E.epi_disembark E.stem r
  apply (cancel_epi (E.disembark E.stem r)).mp
  refine ((E.vqa.map_comp ..).symm.trans (congrArg _ (E.B.slice_wick E.Y))).trans (Eq.symm ?_)
  refine (assoc ..).symm.trans (((E.disembark_tastings iris) =≫ E.visor.map (E.B.shade E.Y)).trans ?_)
  exact (E.visor.map_comp ..).symm.trans (congrArg _ (E.B.clasp_shade E.Y))

lemma mer_back :
    E.merIn.f 1 ≫ (E.hang lake_tall).f 1 ≫ (E.prism lake_iris).back =
      E.pulled ≫ E.portSip 1 iris ≫ E.visor.map (E.B.shade E.Y) := by
  erw [Prism.back_single, ← assoc ((E.hang lake_tall).f 1)]
  change _ ≫ E.peek lake_tall 1 ≫ _ = _
  rw [E.eye_read,E.peek_down_assoc,E.viewport]
  rw [← assoc E.pulled, ← E.peek_tastings (lake_tall.trans lake_iris.1),assoc,assoc]

abbrev zap := E.repair.tap E.voltage

lemma at_first :
    (E.merIn ≫ E.repair.patch).f 1 = E.blue.q.f 1 ≫ E.zap 1 := by
  apply E.oar.first
  change E.merIn.f 1 ≫ (E.hang lake_tall).f 1 ≫
    (E.prism lake_iris).back ≫ E.rig.root.hom = _
  rw [reassoc_of% E.mer_back,E.q_one,assoc,E.voltage_one]

lemma drum_empty : IsZero (E.blue.x 0).pt :=
  E.drum.term_zero 0
    (E.spring.map_isZero (E.B.enter_zero _ _ _ (by decide)))
    (E.spring.map_isZero (E.B.enter_zero _ _ _ (by decide)))

def sprig (s i) : E.drum.lane i ⟶ (E.rig.slot s).term i :=
  (E.blue.x i).inr ≫ E.zap i ≫ E.emit s i

private lemma gross {A : Type*} [Category* A] [Preadditive A]
    {r : Radii} {X K Cpt L : CochainComplex A ℤ} {D : Deck r X K} {P : D.Optic Cpt}
    {R : Stack A} (S : P.Repair L R.head) (T : D.Knife R)
    w s i :
    S.tap w i ≫ S.out T s i = w i ≫ R.slide R.base s i +
      (D.s i).p ≫ (D.s i).tail r.ν ≫ T.view s i := by
  rw [Deck.Optic.Repair.out,comp_add,S.tap_fst_assoc,S.tap_toA_assoc]


lemma sprig_eq (s i) :
    E.sprig s i = (E.blue.x i).inr ≫ E.voltage i ≫ E.rig.slide r₀.ν s i +
      E.sound r₀.ν s i ≫ ((E.rig.slot s).sum i).inr := by
  rw [sprig,emit,zap,gross,comp_add,E.knife_tail le_rfl]
  exact congrArg₂ (· + ·) rfl (E.drum.inr_dia ..)

lemma sprig_now (i) :
    E.sprig r₀.ell i = E.portSip i sounder ≫ E.visor.map (E.B.now E.Y i) := by
  erw [E.sprig_eq,Basin.now]
  simp only [Functor.map_add,Functor.map_comp,comp_add,sound,E.inr_voltage_assoc]
  rw [sip_proj_assoc,sip_proj_assoc,Stack.map_slide,assoc]
  rfl

lemma sprig_one (s) :
    E.sprig s 1 = E.portSip 1 iris ≫ E.visor.map (E.B.shade E.Y ≫ (E.L.stack).plant s) +
      E.portSip 1 (chink s) ≫ E.visor.map (E.B.vane E.Y s) := by
  rw [sprig_eq,Basin.vane,Functor.map_comp,Functor.map_comp,Stack.map_plant,sound,
    ← assoc _ (E.voltage _),E.voltage_one,assoc,assoc]
  change _ + (_ ≫ _) ≫ _ = _
  rw [assoc _ _ (((E.rig.slot s).sum 1).inr)]
  change (_ ≫ _ ≫ E.rig.plant r₀.ν ≫ _) + _ = _
  rw [Stack.plant_slide]
  rfl

lemma flood_one (t s) {a} (x : Support E.S a) :
    E.flood (E.X 1) t a ≫ E.sprig s 1 =
      E.visor.map (E.B.peep E.Y t a s) := by
  rw [E.sprig_one,comp_add,E.flood_sip_assoc x,E.flood_sip_assoc x]
  rw [← E.visor.map_comp,← E.visor.map_comp,← E.visor.map_add]
  rfl

end BSD.P4.Rec.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
