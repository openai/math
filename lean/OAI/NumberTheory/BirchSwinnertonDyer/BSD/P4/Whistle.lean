module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

/-! # Finite-stage operations viewed through the visor -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

lemma whistle_post {U : IP C} {A B}
    {f : U ⟶ (mist E.weak).obj A} {g : U ⟶ (mist E.weak).obj B}
    {a} (e : f ≫ (mist E.weak).map a = g) :
    E.whistle f ≫ E.visor.map a = E.whistle g :=
  (E.whistle_square (e.trans (id_comp _).symm)).trans (by rw [Pro.const.map_id,id_comp])

variable {I J : Slab}

abbrev tide (X : Shore E.B.R) := Pro.const.obj (X.mer E.weak E.S)

def sip {X : Shore E.B.R} (p : X.QPilot) (I) :
    E.tide X ⟶ E.visor.obj ((sheet p).K I) :=
  E.whistle (beep E.weak E.S p I)

@[reassoc] lemma sip_proj {X : Shore E.B.R} (p : X.QPilot) (h : I ≤ J) :
    E.sip p I ≫ E.visor.map ((sheet p).proj h) = E.sip p J :=
  E.whistle_post (beep_proj ..)

abbrev surf {X Y : Shore E.B.R} {f : X ⟶ Y} (h : f.In E.S) :
    E.tide X ⟶ E.tide Y := Pro.const.map (h.merMap E.weak)

lemma sip_seam {X Y : Calm E.B.R} {p : X.QPilot} {t : Y.QPilot} {f : X ⟶ Y}
    (h : Calm.Legal p t f) (k : f.carry.In E.S) (I) :
    E.sip p I ≫ E.visor.map (seam h I) = E.surf k ≫ E.sip t I :=
  E.whistle_square (beep_seam ..)

lemma gauge_mic (s I) :
    E.gauge s I ≫ E.visor.map (E.B.back.mic E.Y (E.B.rim_here s) I).hom =
      E.sip (E.pilot s) I :=
  E.whistle_post (f := E.read s I) (by rw [E.read_wave]; exact E.B.back.wave_mic ..)

/-- Rotation from the realized image to the visor. -/
def turn : rime E.weak ≅ E.visor := E.rotate

abbrev portSip (n) := E.sip (E.L.pilot n)

lemma floor_nu : 0 ≤ r₀.ν := by radii₀

abbrev gears := E.scope.gear

@[instance_reducible] def blade : E.gears.Blade E.rig where
  floor := rfl
  gain := le_rfl
  flow s i := E.turn.inv.app _ ≫ E.L.pour E.weak 0 s i
  view s i := E.L.absorb E.weak floor_nu s i ≫ E.turn.hom.app _
  flow_lie s := by rw [Loom.pour_zero,comp_zero]
  view_lie s := by rw [Loom.absorb_zero,zero_comp]
  rt h s t := by
    rw [assoc, ← assoc (E.L.pour ..),E.L.pour_absorb E.weak floor_nu h,
      E.turn.hom.naturality]
    exact Iso.inv_hom_id_assoc (E.turn.app _) _
  see s i := by
    rw [assoc]
    exact ((E.L.absorb E.weak floor_nu s i ≫= (E.turn.app _).hom_inv_id_assoc _)).trans
      (E.L.absorb_pour ..)

abbrev knife := E.blade.knife

abbrev drum := slots E.blue.x

/-- Lane meromorphic reading leaving just [u,s). -/
def sound (u s : ℝ) (i) : E.drum.lane i ⟶ (E.rig.slot s).lane i :=
  E.portSip i ⟨u,s⟩ ≫ E.visor.map (E.L.raise u s i)

lemma blade_tail {u} (h : r₀.ν ≤ u) (s i) :
    (E.cup i).p ≫ (E.cup i).tail u ≫ E.blade.view s i = E.sound u s i := by
  refine (E.L.p_trim_absorb_assoc E.weak floor_nu E.S h s i (E.turn.hom.app _)).trans ?_
  rw [E.turn.hom.naturality,← assoc]
  rfl

lemma knife_tail {u} (h : r₀.ν ≤ u) (s i) :
    (E.D.s i).p ≫ (E.D.s i).tail u ≫ E.knife.view s i =
      E.drum.dia (E.rig.slot s) (E.sound u s) i := by
  change E.drum.dia E.gears.slot (fun j => (E.cup j).p) i ≫
    E.gears.slot.dia E.gears.slot (fun j => (E.cup j).tail u) i ≫
      E.gears.slot.dia (E.rig.slot s) (E.blade.view s) i = _
  rw [Slots.dia_dia, Slots.dia_dia, funext (E.blade_tail h s)]

@[instance_reducible] def repair : E.optic.Repair (E.Skin lakeBed) E.rig.head :=
  E.pane.fix E.clearOptic (E.prism lake_iris) E.rig.root fun _ => BinSum.std ..

theorem repairs (i) (hi : 0 < i) : QuasiIsoAt E.repair.patch i :=
  E.repair.quasi_patch E.germIn E.silver.q _ (E.spread lake_tall) E.ses E.oar.links rfl
    (fun _ _ => inferInstance) (fun _ h => E.spread_quasi lake_tall lake_iris h.ne')
    E.gears.quasi i hi

abbrev emit := E.repair.out E.knife

lemma germ_emit (s i) :
    E.germIn.f i ≫ E.repair.patch.f i ≫ E.emit s i = 0 := by
  have z : E.germIn ≫ E.repair.low = 0 :=
    (assoc _ E.RA (E.spread lake_tall)).symm.trans (by rw [E.ses.zero,zero_comp])
  rw [← assoc, ← HomologicalComplex.comp_f, E.repair.patch_germ (g:=E.germIn)
    E.oar.links z, HomologicalComplex.comp_f]
  exact (assoc ..).trans (by rw [E.repair.put_germ_out E.knife, comp_zero])

end BSD.P4.Rec.Venue

namespace BSD.P4.Basin

open Rect Rec Shore Rect.Backdrop
attribute [local instance_reducible] Lens.nominal P2.Box.base

variable (B : Basin) (Y : Primary) {I : Slab}

local notation "F" => cabinAQ B.R

def clasp (I) : (F).obj (B.bwStep Y I) ⟶ (sheet (B.lanePilot Y 1)).K I :=
  (B.canopy.mic Y B.bow_here I).hom ≫ seam (B.legal_draw Y) I

lemma clasp_eq (h : I.lo ≤ I.hi) :
    B.clasp Y I = (cabin B.R).map (B.nock Y h).hom := by
  rw [clasp,seam_eq _ h,nock_hom,Functor.map_comp]; rfl

lemma clasp_shade : B.clasp Y iris ≫ B.shade Y = (F).map (B.wick Y) := by
  erw [clasp_eq _ _ iris_lt.le,shade,← Functor.map_comp,B.nock_snuff]
  rfl

lemma light_clasp (I) : (F).map (B.lightUp Y I) ≫ B.clasp Y I = B.flash Y I := by
  rcases le_total I.lo I.hi with h|h
  · erw [flash_eq _ _ h,clasp_eq _ _ h]
    exact ((small B.R).map_comp _ (B.nock Y h).hom).symm
  · exact ((sheet _).empty h).eq_of_tgt ..
end BSD.P4.Basin

namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired Rect.Backdrop
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C) {I : Slab}

abbrev stem := E.B.cape 0

abbrev origin := E.B.lip E.foam 0

def pulled : E.blue.F.complex.X 1 ⟶ E.drum.lane 1 :=
  E.origin ≫ E.surf ((E.B.fits_draw E.Y).strict_in)

lemma cape_draw :
    E.B.capeGive E.p.guard E.y.good = ((E.B.fits_draw E.Y).strict_in).restrict := by
  have d : (E.B.capeStep E.p.guard E.y.good).under = (E.B.cArr E.Y E.B.bow_cell rfl).carry :=
    E.B.pond_arr_fixed E.Y E.B.bow_cell rfl
  apply Restrict.ext
  rw [Basin.capeGive,Restrict.comp_under,d]
  exact (Calm.comp_carry _ (E.B.give D₀ E.Y first)).symm

lemma q_one : E.blue.q.f 1 = E.pulled ≫ (E.blue.x 1).inr :=
  (E.B.project_wrap_one E.p.guard E.y.good (E.B.wrapX_epic E.J E.y) E.blue.x).trans
    (by rw [E.cape_draw,← assoc]; rfl)

lemma gauge_clasp (I) :
    E.origin ≫ E.gauge E.stem I ≫ E.visor.map (E.B.clasp E.Y I) =
      E.pulled ≫ E.portSip 1 I := by
  rw [pulled,assoc]
  refine congrArg (E.origin ≫ ·) ?_
  let m := (E.B.back.mic E.Y (E.B.rim_here E.stem) I).hom
  let s := seam (E.B.legal_draw E.Y) I
  refine (E.gauge E.stem I ≫= E.visor.map_comp m s).trans ?_
  refine (assoc ..).symm.trans (((E.gauge_mic E.stem I) =≫ E.visor.map s).trans ?_)
  exact E.sip_seam (E.B.legal_draw E.Y) (E.B.fits_draw E.Y).strict_in I

lemma mer_peek (h : Tall I) :
    E.merIn.f 1 ≫ E.peek h 1 =
      E.origin ≫ E.gauge E.stem I ≫ E.disembark E.stem (thick_single _ _) := by
  rw [peek, ← assoc, ← HomologicalComplex.comp_f,E.mer_hang]
  refine (box.cochainMap_π (E.spray h) _ (front 1)).trans ?_
  have g : Thick E.Y.height E.stem.val (E.sail I (front 1)) := thick_single _ _
  rw [E.spray_thick _ h g, ← assoc]; rfl

lemma epi_origin : Epi E.origin := by
  let k (n) : Pro.const.obj (E.vod.obj E.stem) ⟶ Pro.const.obj (E.vod.obj (E.B.cape n)) :=
    if h : n=0 then eqToHom (by cases h; rfl) else 0
  have id : k 0 = 𝟙 _ := dite_eq_left rfl
  exact epi_of_epi_fac ((E.B.edge_lip E.foam k 0).trans id)

lemma epi_mer_peek (h : Tall I) : Epi (E.merIn.f 1 ≫ E.peek h 1) := by
  rw [mer_peek]
  exact @epi_comp _ _ _ _ _ E.origin E.epi_origin _
    (@epi_comp _ _ _ _ _ (E.gauge E.stem I) inferInstance _
      (E.epi_disembark E.stem (thick_single _ I)))

abbrev uncap (I) :
    (E.foil I).obj (front 1) ⟶ E.vessel E.stem I :=
  E.vqa.map (E.B.canopy.skim E.Y (gen_single _ I))

abbrev jars (I) :=
  E.visor.obj ((sheet (E.B.lanePilot E.Y 1)).K I)

def tastings (I) : (E.foil I).obj (front 1) ⟶ E.jars I :=
  E.uncap I ≫ E.visor.map (E.B.clasp E.Y I)

lemma disembark_tastings (I) :
    E.disembark E.stem (thick_single _ I) ≫ E.tastings I =
      E.visor.map (E.B.clasp E.Y I) := by
  erw [tastings, ← assoc]
  exact ((E.vqa.map_comp ..).symm.trans
    ((congrArg E.vqa.map (E.B.canopy.show_skim E.Y
      (thick_single _ I) (gen_single _ I))).trans (E.vqa.map_id _)) =≫
       E.visor.map (E.B.clasp E.Y I)).trans (id_comp _)


omit [Abelian C] in
private lemma through3 {A B D K L M : PIP C}
    {a : A ⟶ B} {b : B ⟶ D} {x : A ⟶ K} {y : K ⟶ L} {z : L ⟶ D}
    {c : D ⟶ M} {d : L ⟶ M} {r : A ⟶ M}
    (e : a ≫ b = x ≫ y ≫ z) (c' : z ≫ c = d) (d' : x ≫ y ≫ d = r) :
    a ≫ b ≫ c = r := by rw [← assoc,e,assoc,assoc,c',d']

lemma peek_tastings (h : Tall I) :
    E.merIn.f 1 ≫ E.peek h 1 ≫ E.tastings I = E.pulled ≫ E.portSip 1 I := by
  exact through3 (E.mer_peek h) (E.disembark_tastings I) (E.gauge_clasp I)

lemma leap_uncap (I) :
    E.leap I (front 1) ≫ E.uncap I = E.vqa.map (E.B.lightUp E.Y I) :=
  (E.vqa.map_comp ..).symm.trans (congrArg E.vqa.map (E.B.leap_skim E.Y I))

lemma leap_tastings (I) :
    E.leap I (front 1) ≫ E.tastings I = E.visor.map (E.B.flash E.Y I) := by
  rw [tastings, ← assoc,E.leap_uncap]
  exact (E.visor.map_comp _ _).symm.trans (congrArg _ (E.B.light_clasp E.Y I))

abbrev ray := E.optic.ray r₀.ν 1
abbrev chink (s : ℝ) : Slab := ⟨r₀.ν,s⟩
lemma chink_tall (s) : Tall (chink s) := sounder_tall.trans sounder_beam.1

def touch (s : ℝ) :
    (E.foil (chink s)).obj (front 1) ⟶ (E.rig.slot s).term 1 :=
  E.tastings (chink s) ≫ E.visor.map (E.B.vane E.Y s)

lemma leap_touch (s) :
    E.leap (chink s) (front 1) ≫ E.touch s = E.visor.map (E.B.phase E.Y s) := by
  rw [touch, ← assoc,E.leap_tastings]
  exact (E.visor.map_comp _ _).symm

lemma sip_vane (s) :
    E.portSip 1 (chink s) ≫ E.visor.map (E.B.vane E.Y s) =
      (E.blue.x 1).inr ≫ E.drum.dia (E.rig.slot s) (E.sound r₀.ν s) 1 := by
  change _ = (E.drum.sum 1).inr ≫ _
  rw [Basin.vane,E.visor.map_comp,Slots.inr_dia,sound]
  exact (assoc ..).symm

lemma mer_touch (s) :
    E.merIn.f 1 ≫ E.ray ≫ E.knife.view s 1 =
      E.merIn.f 1 ≫ E.peek (chink_tall s) 1 ≫ E.touch s := by
  have g : E.merIn.f 1 ≫ E.ray =
      E.blue.q.f 1 ≫ (E.D.s 1).p ≫ (E.D.s 1).tail r₀.ν := E.oar.one
  rw [← assoc,g,assoc,assoc,E.knife_tail le_rfl,E.q_one,assoc,
    ← E.sip_vane, touch, ← assoc, ← E.peek_tastings (chink_tall s),assoc,assoc]

/-- The part visible at a finite stage. -/
lemma peek_view (h : Hot I) (k : I.lo ≤ I.hi) {s} (l : max r₀.ν s ≤ I.hi) (n) :
    E.peek h.halo n ≫ E.script h n ≫ E.knife.view s n =
      E.optic.ray I.lo n ≫ E.knife.view s n := by
  rw [← assoc,E.peek_script h k,Deck.Optic.part,sub_comp,E.knife.view_high _
    ((E.optic.ray_from ..).mono l),sub_zero]

@[reassoc]
lemma peek_down {J} (h : Tall I) (l : I ≤ J) (n) :
    E.peek h n ≫ (E.Narrow l).app (front n) =
      E.peek (h.trans l.1) n := by
  rw [peek,Rec.peek,assoc, ← E.down_π l,E.hang_down_f_assoc]
  rfl

/-- Ray singleton formula, determined by the meromorphic trial
since it factors through one front-peek. -/
lemma ray_touch (s) :
    E.ray ≫ E.knife.view s 1 = E.peek (chink_tall s) 1 ≫ E.touch s := by
  let I := chink (max r₀.ν s)
  have h : Hot I := beam_hot
  have i : I.lo ≤ I.hi := le_max_left ..
  have l : max r₀.ν s ≤ I.hi := le_rfl
  have k : halo I ≤ chink s := (halo_le _).trans ⟨le_rfl, le_max_right ..⟩
  have := E.epi_mer_peek h.halo
  have w : E.script h 1 ≫ E.knife.view s 1 = (E.Narrow k).app (front 1) ≫ E.touch s := by
    rw [← cancel_epi (E.merIn.f 1 ≫ E.peek h.halo 1),assoc,E.peek_view h i l,
      assoc,E.peek_down_assoc]
    exact E.mer_touch s
  exact (E.peek_view h i l 1).symm.trans (by rw [w,E.peek_down_assoc])

lemma string_peek {U} {e : U ⟶ E.mast} {x : U ⟶ E.R.X 1}
    (h : Tall I) (w : x ≫ E.RA.f 1 = e ≫ E.kiteString) :
    x ≫ E.peek h 1 = e ≫ E.leap I (front 1) := by
  change x ≫ (E.RA.f 1 ≫ (E.spread h).f 1) ≫ box.π _ _ {0} = e ≫ E.leap I {0}
  rw [assoc, ← assoc,w,assoc,E.string_spread]

lemma activation (s) :
    E.repair.Spark E.knife s (E.visor.map (E.B.spark E.Y s)) := by
  obtain ⟨_,e,x,y,ep,w,g⟩ := E.string_lift
  rw [Basin.spark, E.visor.map_add, Stack.map_plant]
  refine E.repair.spark E.knife e x _ ?_ ?_ ?_
  · change x ≫ (E.RA.f 1 ≫ (E.spread lake_tall).f 1) ≫
      (E.prism lake_iris).back ≫ E.rig.root.hom = _
    rw [assoc, ← assoc,w,assoc, ← assoc E.kiteString, E.string_seed _ lake_iris,
      Prism.seed_back_assoc]
  · change x ≫ E.ray ≫ E.knife.view s 1 = _
    rw [E.ray_touch, ← assoc,E.string_peek _ w,assoc,E.leap_touch]
  · rw [← assoc, ← g,assoc,E.germ_emit,comp_zero]

end BSD.P4.Rec.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
