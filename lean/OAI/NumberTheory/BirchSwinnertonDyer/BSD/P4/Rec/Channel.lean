module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RecPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spool

/-! # Routing meromorphic observations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec
open SharedCat SplitCube
variable {C : Type*} [Category C] [Preadditive C]
namespace Deck.Optic
variable {r : Radii} {X K : CochainComplex C ℤ} {D : Deck r X K}
    {R : Stack C} {Cpt : CochainComplex C ℤ} {P : D.Optic Cpt}

namespace Repair
variable {L : CochainComplex C ℤ} (S : P.Repair L R.head) (T : D.Knife R)

/-- Insert a high signal. -/
def floatOn (i) : D.A i ⟶ S.cx.X i :=
  (D.high i).π ≫ (S.sum i).inr

lemma float_out (s i) : S.floatOn i ≫ S.out T s i = T.view s i := by
  have v : (D.s i).tail r.ν ≫ T.view s i = T.view s i := by
    rw [← T.band_view, Trim.tail_band_assoc _ le_rfl (le_max_left ..)]
  simp [floatOn,out,toA,IdemSplit.π_ι_assoc,v]

lemma plant_out (s) : R.plant R.base ≫ (S.sum 1).inl ≫ S.out T s 1 = R.plant s := by
  simp [out,toA,R.plant_slide]

end Repair
namespace Window
variable [box.HasCochain C] {L B : Face ⥤ C}
  {l : Cpt ⟶ co L} {b : Cpt ⟶ co B}
  (W : P.Window l b)
  (h : P.Clear) (S : Prism L R.J)
  (u : ∀ i, BinSum (R.head.val i) (D.Y.X i))
  (T : D.Knife R)

local notation "F" => W.fix h S R.root u

lemma patched (i) :
    (F).patch.f i =
      (l.f i ≫ peek L i) ≫ W.glint S R.root u i + P.ray r.ν i ≫ (F).floatOn i := by
  rw [W.patch_eq,aim,assoc,assoc]; rfl

/-- Glint at the sounder cutoff. -/
lemma glint_out (i) :
    W.glint S R.root u i ≫ (F).out T r.ell i =
      S.shade (Z := (R.slot r.ell).term) (R.plant r.ell) i -
      S.twine W.inset (front i) ≫ W.write i ≫ T.view r.ell i := by
  have z :
      (D.high i).π ≫ (u i).inr ≫ (F).out T r.ell i = T.view r.ell i :=
    (assoc ..).symm.trans ((F).float_out ..)
  have p :
      (R.root.hom ≫ (u 1).inl) ≫ (F).out T r.ell 1 = R.plant r.ell :=
    (assoc ..).trans ((F).plant_out ..)
  erw [glint,sub_comp,S.shade_comp _ ((F).out T r.ell), p]
  simp only [close,assoc,z]

end Window
end Deck.Optic
end BSD.P4.Rec

namespace BSD.P4.Rec.Venue
open Rect SharedCat Shore Rope

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)
attribute [local instance_reducible] IP.const PIP.const Pro.const

abbrev current (n j) :=
  E.blue.sys.arr (P₀.cellShrink (deep E.Y).one n j).le

lemma zone_current (n j) :
    E.blue.zone (tier E.Y) n j ≫ E.current n j =
      E.current n j ≫ E.blue.zone 1 n j :=
  (E.blue.law.arr_cut _ (P₀.sector_zone ..)).symm

lemma eye_current (n j) :
    E.blue.eye (tier E.Y) n j ≫ E.current n j = E.blue.eye 1 n j :=
  (assoc ..).trans (congrArg (_ ≫ ·) (E.blue.F.eval_arr _ _))

def swell (x : ℝ) (n j) : E.blue.cell 1 n j ⟶ E.D.A n :=
  (E.scope.scan 1 n j).p ≫ (E.scope.scan 1 n j).tail x ≫ E.scope.run n j

def waveEntry (n j) := E.current n j ≫ E.swell r₀.ell n j

lemma mer_ray (n) :
    E.merIn.f n ≫ E.optic.ray r₀.ell n =
      ∑ j, E.blue.eye (tier E.Y) n j ≫ E.blue.zone (tier E.Y) n j ≫ E.waveEntry n j := by
  refine (E.oar.f_ray (by radii₀) n).trans (Finset.sum_congr rfl fun j _ => ?_)
  have w : E.blue.zone 1 n j ≫ E.swell r₀.ell n j = E.swell r₀.ell n j := E.wave_zone ..
  rw [waveEntry,reassoc_of% E.zone_current,w,
    ← assoc (E.blue.eye (tier E.Y) n j) (E.current n j) (E.swell r₀.ell n j),E.eye_current]
  rfl

abbrev glint (n) : E.shallows n ⟶ E.repair.cx.X n :=
  E.pane.glint (E.prism lake_iris) E.rig.root E.repair.sum n

/-- Low-plus-beam contribution to the compact-to-paired reading. -/
def freight (n) : E.sounding n ⟶ E.repair.cx.X n :=
  E.tender n ≫ E.glint n + E.script beam_hot n ≫ E.repair.floatOn n

lemma rally_freight (n) :
    E.rally n ≫ E.freight n = E.freight n := by
  rw [freight,comp_add,E.rally_tender_assoc,← assoc,E.rally_script]

def sectionBoat (n j) : E.blue.cell (tier E.Y) n j ⟶ E.repair.cx.X n :=
  E.creel n j ≫ E.freight n + E.waveEntry n j ≫ E.repair.floatOn n

lemma peek_tender (n) :
    E.peek sounder_tall n ≫ E.tender n = E.peek lake_tall n := by
  rw [E.peek_haul,E.peek_haul]
  exact E.haul_act _ _ (E.B.sail_narrow sounder_lake _)

lemma launch (n) :
    E.repair.patch.f n =
      E.peek sounder_tall n ≫ E.rally n ≫ E.freight n +
        E.optic.ray r₀.ell n ≫ E.repair.floatOn n := by
  rw [E.rally_freight,freight,comp_add,reassoc_of% E.peek_tender,
    reassoc_of% (E.peek_script beam_hot beam_le n),
    Deck.Optic.part, sub_comp, add_assoc, sub_add_cancel]
  exact E.pane.patched E.clearOptic (E.prism lake_iris) E.repair.sum n

/-- The localized stencil, for Spot descent. -/
@[instance_reducible] def glass : E.PaneGlass where
  layer n := ⟨E.sectionBoat n⟩
  loc n := by
    rw [HomologicalComplex.comp_f,E.launch,comp_add,reassoc_of% E.mer_rally,
      reassoc_of% E.mer_ray,sum_comp,sum_comp,← Finset.sum_add_distrib,E.blue.face]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sectionBoat,creel,World.eye,assoc,← comp_add]


/-! ## Finite formula -/

abbrev wharf := E.rig.slot r₀.ell
abbrev sailOut := E.emit r₀.ell
abbrev land (n j) := E.sectionBoat n j ≫ E.sailOut n

abbrev signal := E.knife.view r₀.ell

def echoGram (n j) : E.vessel (E.pole n j) beam ⟶ E.wharf.term n :=
  E.bearing beam n j ≫ E.signal n

lemma gauge_bearing (n j) :
    E.gauge (E.pole n j) beam ≫ E.bearing beam n j =
      (E.scope.scan 1 n j).p ≫ (E.scope.scan 1 n j).band beam.lo beam.hi ≫ E.scope.run n j := by
  rw [gauge,bearing,assoc,Iso.hom_inv_id_assoc]
  exact ((E.porthole n j).p_band_assoc (z_pos.trans beam_hot) beam_le _).symm

lemma top_dead (n j) :
    ((E.scope.scan 1 n j).tail beam.hi ≫ E.scope.run n j) ≫ E.signal n = 0 :=
  E.knife.view_high _ (((E.scope.flight ..).high
    ((E.scope.scan 1 n j).tail_from _)).mono
      (by change max r₀.ν r₀.ell ≤ r₀.ell + 0; rw [max_le_iff];constructor <;> radii₀))

lemma gauge_echoGram (n j) :
    E.gauge (E.pole n j) beam ≫ E.echoGram n j = E.swell r₀.ν n j ≫ E.signal n := by
  rw [echoGram, ← assoc,E.gauge_bearing,assoc,Trim.band,sub_comp,sub_comp,
    E.top_dead,sub_zero,← assoc (h := E.signal n)]
  rfl

abbrev lakePrism := E.prism lake_iris
abbrev viewLie (n) := E.lakePrism.shade (Z:=E.wharf.term) (E.rig.plant r₀.ell) n
abbrev swirl (n) := E.lakePrism.twine (E.tuck sounder_lake) (front n)
abbrev glare (n) : (E.foil sounder).obj (front n) ⟶ E.wharf.term n :=
  ∑ j, E.vqa.map (E.B.chop E.Y n j beam_hot) ≫ E.echoGram n j
abbrev lightCell (n) := E.freight n ≫ E.sailOut n

lemma buoyant (n) :
    E.repair.floatOn n ≫ E.sailOut n = E.signal n :=
  E.repair.float_out ..

lemma light_formula (n) :
    E.lightCell n =
      E.tender n ≫ (E.viewLie n - E.swirl n ≫ E.glare n) + E.glare n := by
  have v : E.glint n ≫ E.sailOut n =
      E.viewLie n - E.swirl n ≫ E.script beam_hot n ≫ E.signal n :=
    E.pane.glint_out E.clearOptic E.lakePrism E.repair.sum E.knife n
  rw [lightCell,freight,add_comp,assoc,v,assoc _ (E.repair.floatOn ..),
    E.buoyant,script,sum_comp]
  simp only [assoc]
  rfl

lemma land_formula (n j) :
    E.land n j =
      E.gauge (E.B.pontoon E.Y n j) sounder ≫ E.leg n j ≫ E.lightCell n := by
  have d : E.swell r₀.ell n j ≫ E.signal n = 0 := by
    rw [swell,assoc]
    exact (congrArg (_ ≫ ·) (E.top_dead n j)).trans comp_zero
  rw [land,sectionBoat,add_comp,assoc,assoc _ (E.repair.floatOn ..),
      E.buoyant,waveEntry,assoc,assoc,d,comp_zero,add_zero]

variable {I : Slab} {s : E.B.Rim} {Z : PIP C}
attribute [local instance_reducible] Lens.nominal P2.Box.base

@[reassoc]
lemma sip_meter (s I) :
    E.sip (E.pilot s) I ≫ E.visor.map (E.B.back.mic E.Y (E.B.rim_here s) I).inv =
      E.gauge s I := by
  rw [← E.gauge_mic,assoc,← E.visor.map_comp,Iso.hom_inv_id,E.visor.map_id]; exact comp_id _

lemma sip_zero (x : Z ⟶ Pro.const.obj (E.vod.obj s)) :
    x ≫ E.sip (E.pilot s) I = 0 ↔ x ≫ E.gauge s I = 0 :=
  ⟨fun h => by rw [← E.sip_meter, ← assoc,h,zero_comp],
    fun h => by rw [← E.gauge_mic, ← assoc,h,zero_comp]⟩

lemma gauge_zero (hs : 0 ≤ I.lo) (h : I.lo ≤ I.hi)
    (x : Z ⟶ Pro.const.obj (E.vod.obj s)) :
    x ≫ (E.wakeScan s).p ≫ (E.wakeScan s).band I.lo I.hi = 0 ↔ x ≫ E.gauge s I = 0 := by
  refine ((E.horn s).scan_band_iff x hs h).trans ?_
  rw [gauge,← assoc]
  exact (cancel_mono (E.dial s I).hom).symm.trans (by rw [zero_comp])

abbrev spotPier (n) := E.B.pier E.Y (tier E.Y) n
abbrev spotPilot (n) := E.B.pierPilot E.Y (tier E.Y) n

def postLeg (n j) : E.tide (E.spotPier n) ⟶ E.blue.cell (tier E.Y) n j :=
  E.surf (E.B.pierπ_in E.Y (tier E.Y) j)

def post (n) : E.tide (E.spotPier n) ⟶ E.wharf.term n :=
  ∑ j, E.postLeg n j ≫ E.land n j

abbrev postSip (n) := E.sip (E.spotPilot n) sounder

open P3.Paired

abbrev spot (n j) :=
  (program P₀).spot E.blue.line E.blue.x (tier E.Y) n j

lemma spot_post (n j) :
    E.spot n j =
      E.drum.input n (fun b => E.swash .spot b n) ≫ E.postLeg n j :=
  E.B.spot_expand E.p.guard E.y.good E.spring E.blue.x (tier E.Y) n j

lemma delayed (n) :
    E.glass.cast.slow.f n ≫ E.sailOut n =
      E.drum.input n (fun b => E.swash .spot b n) ≫ E.post n := by
  have s :
      E.glass.cast.slow.f n = ∑ j, E.spot n j ≫ E.sectionBoat n j :=
    E.glass.mirror.slow n
  rw [s,sum_comp,post,comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E.spot_post,assoc,assoc]

lemma tuned (t : E.PanelTab) (h : ∀ n, E.postSip n ≫ E.visor.map (t.spot n) = E.post n) :
    E.glass.Tune t where
  slow b i := by
    rw [show E.emit r₀.ell i = E.sailOut i by rfl, E.delayed, ← assoc,Slots.feed_input,← h]
    rfl

end BSD.P4.Rec.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
