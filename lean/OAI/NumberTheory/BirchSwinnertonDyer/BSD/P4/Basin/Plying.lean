module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Darning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spindle.Silk


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C] (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)
open Category
variable {s t : B.Rim} {c d : ℝ} {a b : PVec p.cfg}

omit [J.Additive] [Abelian C] in
lemma hearth_payQ {U V : Log.Raw B.R.A} (m : U ⟶ V) :
    (cabinAQ B.R).map ((payQ B.toContext).map m) =
      (fog B.R).map ((heart _).map m) := by rfl

omit [J.Additive] [Abelian C] in
lemma yarnAQ_payQ {U V : Log.Raw B.R.A} (m : U ⟶ V) :
    (B.yarnAQ J).map ((payQ B.toContext).map m) =
      (B.strandJ J).map ((heart _).map m) := by
  exact congrArg (mist (Air.lee J)).map (B.hearth_payQ m)

omit [J.Additive] [Abelian C] in
lemma yarnAQ_square {U V : Log.Raw B.R.A} {X Y}
    (i : (payQ B.toContext).obj U ⟶ X) (j : (payQ B.toContext).obj V ⟶ Y)
    (n : X ⟶ Y) (m : U ⟶ V) (e : i ≫ n = (payQ B.toContext).map m ≫ j) :
    (B.yarnAQ J).map i ≫ (B.yarnAQ J).map n =
      (B.strandJ J).map ((heart _).map m) ≫ (B.yarnAQ J).map j := by
  rw [← Functor.map_comp,e,Functor.map_comp]
  exact B.yarnAQ_payQ J m =≫ _

abbrev plyEnd {s c a} (ha : B.paid p s c a) :=
  (B.yarnHatch J y ha).inv ≫ B.rimEmbed J y ha

omit [J.Additive] in
private lemma ply_stretch
    (ha : B.paid p s c a) (hb : B.paid p t d b)
    (f : (B.coast y).obj s ⟶ (B.coast z).obj t)
    (m : (B.yarn y s).X c ⟶ (B.yarn z t).X d)
    (dry : f.under.Dry m)
    (w : m.Allows (prolong a) (prolong b))
    (n : (B.back.perform y).high (B.play p s) c a ⟶
      (B.back.perform z).high (B.play p t) d b)
    (e : (B.back.hatch y (B.rim_here s) ha).hom ≫ n =
      (payQ _).map (m.onE (B.yarn_high y ha) (B.yarn_high z hb) w) ≫
      (B.back.hatch z (B.rim_here t) hb).hom) :
    B.plyEnd J y ha ≫ (B.tideX J p).map f =
      (B.yarnAQ J).map n ≫ B.plyEnd J z hb := by
  have pays : f.under.Pays c (prolong a) d (prolong b) :=
    ⟨dry.rep.reaches, fun _ => dry.allows.mpr (w _)⟩
  unfold plyEnd rimEmbed
  erw [← cancel_epi (B.yarnHatch J y ha).hom, assoc (Iso.inv _), Iso.hom_inv_id_assoc,
      assoc, Restrict.ι_water (Air.lee J) f pays (yarn_support a) (yarn_support b),
      ← Functor.map_comp_assoc, pays.embed_sectionMap dry.rep (B.yarn_high y ha) (B.yarn_high z hb) _ (.refl _) w,
      Functor.map_comp_assoc]

  have h : (B.yarnHatch J y ha).hom ≫ (B.yarnAQ J).map n =
      (B.strandJ J).map ((heart _).map (m.onE (B.yarn_high y ha) (B.yarn_high z hb) w)) ≫
      (B.yarnHatch J z hb).hom :=
    by exact B.yarnAQ_square J _ _ n (m.onE (B.yarn_high y ha) (B.yarn_high z hb) w) e
  erw [← assoc (Iso.hom _),h,assoc,Iso.hom_inv_id_assoc]

abbrev yarnRock (s : B.Rim) : B.Coast := ⟨s.1,s.2.1⟩

omit [J.Additive] in
lemma ply_trip (r : (B.back.rate p).Trip (B.play p s) (B.play p t) c a d b) :
    B.plyEnd J y (s := s) r.src ≫ (B.rimX J y).map (homOfLE (show s ≤ t from r.le)) =
    IP.const.map ((B.ashRaw J y).carry r.le c a d b) ≫ B.plyEnd J y (s := t) r.dst := by
  have dry := (B.rock_valid (B.yarnRock s)).dry_ferry (A := Y) (B.rock_valid (B.yarnRock t))
    (B.rock_via (a := B.yarnRock s) (b := B.yarnRock t) r.le)
    (.inl ((Aster.canSwitch_uniform ..).mpr r.cut))
  exact B.ply_stretch J y y (s := s) (t := t) r.src r.dst
    ((B.coast y).map (homOfLE r.le)) (B.back.shift Y s t c d)
    dry (B.back.allowPole y r (B.rim_here t))
    ((B.back.perform y).carry r.le c a d b)
    (B.back.carry_perform y r (B.rim_here s) (B.rim_here t))

omit [J.Additive] in
lemma ply_coeff (f : Y ⟶ Z) (h : B.paid p s c a) :
    B.plyEnd J y h ≫ (B.rimXMap J y z f).app s =
      IP.const.map ((B.rawMap J y z f).app (.high (B.play p s) c a)) ≫ B.plyEnd J z h := by
  exact B.ply_stretch J y z h h
    ((B.coastCoeff y z f).app s) (B.back.wArrow f s c)
    (((B.rock_valid (B.yarnRock s)).coeff f).dry c) ((B.back.wArrow_fits f (B.rim_here s) c).refl _)
    ((B.back.performMap y z f).app (.high (B.play p s) c a))
    (B.back.hatch_performMap y z f (B.rim_here s) h)


abbrev rimHigh (s c a) :
    IP.const.obj ((B.ashRaw J y).high (B.play p s) c a) ⟶ (B.rimG J y).obj s :=
  (B.raw J y).highG (B.play p s) c a

lemma rimHigh_ext {U} {f g : (B.rimG J y).obj s ⟶ U}
    (h : ∀ {c a}, B.paid p s c a →
      B.rimHigh J y s c a ≫ f = B.rimHigh J y s c a ≫ g) : f = g :=
  (B.raw J y).highG_ext' <| Filter.Eventually.of_forall fun c =>
    ((B.back.rate p).eventually_high _ c).mono fun _ => h

lemma rimEnter_ext {U} {f g : (B.rimG J y).obj s ⟶ U}
    (h : ∀ {c a} (ha : B.paid p s c a),
      B.rimEnter J y ha ≫ f = B.rimEnter J y ha ≫ g) : f = g := by
  refine B.rimHigh_ext J y fun {c a} ha => ?_
  rw [← cancel_epi (B.yarnHatch J y ha).hom, ← assoc, ← assoc]
  exact h ha


lemma plyExists (s : B.Rim) :
    ∃ f : (B.rimG J y).obj s ⟶ (B.rimX J y).obj s,
      ∀ {c a} (h : B.paid p s c a), B.rimHigh J y s c a ≫ f = B.plyEnd J y h := by
  refine (B.raw J y).ticktack (B.play p s) (B.rawRule J y) _ ?_
  intro c a d b r
  rw [← B.ply_trip J y r, show homOfLE le_rfl = 𝟙 s from rfl, (B.rimX J y).map_id, comp_id]

@[instance_reducible]
def ply : B.rimG J y ⟶ B.rimX J y where
  app s := (B.plyExists J y s).choose
  naturality s t f := by
    refine B.rimHigh_ext J y fun {c a} h => ?_
    obtain ⟨d,w⟩ := ((B.back.rate p).eventually_trip (t := B.play p t) f.le h).exists
    obtain ⟨b,r⟩ := w.exists
    erw [← assoc, (B.raw J y).highG_map (B.rawRule J y) r, assoc,
         (B.plyExists J y t).choose_spec r.dst,
         ← assoc (B.rimHigh ..), (B.plyExists J y s).choose_spec h]
    exact (B.ply_trip J y r).symm

lemma high_ply (h : B.paid p s c a) :
    B.rimHigh J y s c a ≫ (B.ply J y).app s = B.plyEnd J y h :=
  (B.plyExists J y s).choose_spec h


lemma enter_ply (h : B.paid p s c a) :
    B.rimEnter J y h ≫ (B.ply J y).app s = B.rimEmbed J y h := by
  change ((B.yarnHatch J y h).hom ≫ B.rimHigh J y s c a) ≫ _ = _
  rw [assoc, B.high_ply J y h, plyEnd, Iso.hom_inv_id_assoc]

@[reassoc]
lemma high_gMap (f : Y ⟶ Z) (s c a) :
    B.rimHigh J y s c a ≫ (B.rimGMap J y z f).app s =
    IP.const.map ((B.rawMap J y z f).app (.high (B.play p s) c a)) ≫ B.rimHigh J z s c a := by
  have h := ((B.raw J y).hom (B.raw J z) (B.rawMap J y z f)).highG_Map (B.play p s) c a
  rw [Valid.hom_hereIP] at h
  exact h

@[reassoc]
lemma gMap_ply (f : Y ⟶ Z) :
    B.rimGMap J y z f ≫ B.ply J z = B.ply J y ≫ B.rimXMap J y z f := by
  ext s
  rw [NatTrans.comp_app,NatTrans.comp_app]
  refine B.rimHigh_ext J y fun {c a} h => ?_
  rw [high_gMap_assoc, ← assoc (B.rimHigh ..), high_ply _ _ _ h, high_ply _ _ _ h, ply_coeff]

/-! ### Bounded-below lift -/

open Spindle

omit [Abelian C] [J.Additive] in
lemma rimB_eq : B.rimB J y = signal B J Y := rfl

lemma rimB_regular : Regular (B.rimB J y ⋙ Pro.const) B.stars := by
  rw [B.rimB_eq]
  exact regular_signal B J Y

@[instance_reducible]
def tassel : weft B J Y ⟶ B.rimB J y :=
  by exact murmur B J Y

instance (s) : Mono ((B.tassel J y).app s) := by
  exact mono_murmur B J Y s

instance : Mono (B.tassel J y) :=
  NatTrans.mono_of_mono_app _

omit [J.Additive] in
@[reassoc]
lemma tassel_coeff (f : Y ⟶ Z) :
    weftCoeff B J f ≫ B.tassel J z = B.tassel J y ≫ B.rimBMap J y z f := by
  exact murmur_coeff B J f


abbrev yarnColumn (h : B.paid p s c a) :
    (heart B.R).obj (B.yarnE y s c a) ⟶ (B.yarn y s).B :=
  ((B.yarn y s).sea c).expand arch (B.yarn_high y h) ≫ (B.yarn y s).beta c

lemma enter_ply_i (h : B.paid p s c a) :
    B.rimEnter J y h ≫ (B.ply J y).app s ≫ (B.rimI J y).app s =
      (B.strandJ J).map (B.yarnColumn y h) := by
  rw [← assoc,enter_ply,rimEmbed]
  erw [assoc, ι_merBetti (Air.lee J) (B.yarn y s) c (yarn_support a),
       ← Functor.map_comp, embed_β]

lemma column_shade (h : B.paid p s c a) {k : ℤ} (hk : (k:ℝ) ≤ -prolong a arch) :
    B.yarnColumn y h ≫ shade (B.yarn y s) k = B.yarnColumn y h := by
  exact Spool.shade_of_allows _ c _ k
    (((B.yarn y s).sea c).coords.expand_allows arch (B.yarn_high y h) hk) rfl

lemma column_window (h : B.paid p s c a) {k : ℤ} (hk : (k:ℝ) ≤ -prolong a arch) (l : ℤ) :
    B.yarnColumn y h ≫ window (B.yarn y s) k l =
    (heart _).map (((B.yarn y s).X c).read arch l (B.yarn_high y h) hk ≫
      (B.yarn y s).port.betaBand c k l) := by
  exact Spool.window_of_allows _ c _ k
    (((B.yarn y s).sea c).coords.expand_allows arch (B.yarn_high y h) hk) rfl l _
    (((B.yarn y s).sea c).coords.expand_proj ..)

lemma ply_below : (B.ply J y ≫ B.rimI J y) ≫ cokernel.π (B.tassel J y) = 0 := by
  ext s
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.app_zero]
  refine B.rimEnter_ext J y fun {c a} h => ?_
  rw [← assoc,enter_ply_i, comp_zero]
  obtain ⟨m,hm⟩ : ∃ m : (B.yarnA J).obj (B.yarnE y s c a) ⟶ (weft B J Y).obj s,
      m ≫ (B.tassel J y).app s = (B.strandJ J).map (B.yarnColumn y h) := by
    have e := B.column_shade y h (Int.floor_le _)
    have e := ((B.strandJ J).map_comp ..).symm.trans (congrArg _ e)
    exact see_exists (B.yarn y s) J ((B.strandJ J).map (B.yarnColumn y h)) e
  rw [← hm, assoc, ← NatTrans.comp_app,cokernel.condition,NatTrans.app_zero,comp_zero]


def fringeLift : B.rimG J y ⟶ weft B J Y :=
  (IsSES.cokernel (B.tassel J y)).lift _ (B.ply_below J y)

@[reassoc]
lemma fringeLift_tassel :
    B.fringeLift J y ≫ B.tassel J y = B.ply J y ≫ B.rimI J y :=
  (IsSES.cokernel (B.tassel J y)).lift_f ..

lemma fringeLift_enter (h : B.paid p s c a) :
    B.rimEnter J y h ≫ (B.fringeLift J y).app s ≫ (B.tassel J y).app s =
      (B.strandJ J).map (B.yarnColumn y h) := by
  rw [← NatTrans.comp_app,fringeLift_tassel,NatTrans.comp_app,enter_ply_i]

lemma fringeLift_coeff (f : Y ⟶ Z) :
    B.rimGMap J y z f ≫ B.fringeLift J z = B.fringeLift J y ≫ weftCoeff B J f := by
  have e : B.rimXMap J y z f ≫ B.rimI J z = B.rimI J y ≫ B.rimBMap J y z f := by
    ext s
    exact (B.tideI J p).naturality ((B.coastCoeff y z f).app s)
  rw [← cancel_mono (B.tassel J z), assoc, fringeLift_tassel, gMap_ply_assoc, e, assoc,
      tassel_coeff, fringeLift_tassel_assoc]

/-! ### Porch equations before passing to IP -/

variable (s)
variable {k l i j : ℝ}

abbrev yarnBand (c : ℝ) (v : p.cfg.V) :=
  ((B.yarn y s).X c).band v.1

abbrev yarnDoor (c : ℝ) (v : p.cfg.V) (k l : ℝ) :
    (rat B.R).obj ((B.yarnBand y s c v).B k l) ≅
      (B.back.perform y).band (B.play p s) v k l :=
  B.back.porch y (s := B.play p s) (B.rim_here s) c v k l


lemma alpha_door (v : p.cfg.V) (k l) (e : c ≤ d) :
    (rat B.R).map ((B.yarn y s).alphaBand e v.1 k l) ≫ (B.yarnDoor y s d v k l).hom =
    (B.yarnDoor y s c v k l).hom := by
  exact B.back.tune_tuneOut_assoc y (s := B.play p s) (B.rim_here s) v k l e
    (Backdrop.gate (B.rim_here s) _).hom

lemma door_scroll (c) (v : p.cfg.V) (a : i ≤ k) (b : j ≤ l) :
    (B.yarnDoor y s c v k l).hom ≫ (B.back.perform y).scroll (le_refl (B.play p s)) v k l i j =
    (rat B.R).map ((B.yarnBand y s c v).tr a b) ≫ (B.yarnDoor y s c v i j).hom := by
  have m : (B.back.rate p).Cost (B.play p s) (B.play p s) v k l i j := .self a b
  have can := Aster.canSwitch_same (A := s.1) (B := s.1) rfl (le_refl c)
  have h : ((B.yarn y s).inc (le_refl c)).localMap v.1 = 𝟙 (B.yarnBand y s c v) := by
    rw [Tide.inc_refl]; rfl
  have e : B.back.bMap y m (B.rim_here s) can = (B.yarnBand y s c v).tr a b := by
    exact (Wide.Band.Hom.congr_app h
      (B.back.allowBand y m.le (B.rim_here s) can m.left)
      (B.back.allowBand y m.le (B.rim_here s) can m.right)).trans
      (Wide.Band.Hom.app_id _ a b)
  have r := B.back.scroll_perform y m (B.rim_here s) (B.rim_here s) can
  rw [e] at r
  exact r

/-- Propagate the identification at cutoff zero to every cutoff by
transition via a common *lower* cutoff (transition itself is an
iso, as seen via either of the two targets). -/
lemma through_door {v : p.cfg.V} {U}
    (f : ∀ c : ℝ, (rat B.R).obj ((B.yarnBand y s c v).B k l) ⟶ U)
    (w : ∀ {c d : ℝ} (e : c ≤ d),
      (rat B.R).map ((B.yarn y s).alphaBand e v.1 k l) ≫ f d = f c)
    (g : U ⟶ (B.back.perform y).band (B.play p s) v k l)
    (zero : f 0 ≫ g = (B.yarnDoor y s 0 v k l).hom)
    (c : ℝ) :
    f c ≫ g = (B.yarnDoor y s c v k l).hom := by
  have e := min_le_left c 0
  have h := min_le_right c 0
  have : IsIso ((rat B.R).map ((B.yarn y s).alphaBand e v.1 k l)) := by
    rw [← Tide.push_alphaBand]
    exact (B.yarn y s).regular ..
  rw [← cancel_epi ((rat B.R).map ((B.yarn y s).alphaBand e v.1 k l)),
      ← assoc, w, ← w h, assoc,zero,alpha_door,alpha_door]


lemma rat_beta_door (c k l : ℝ) :
    (rat B.R).map ((B.yarn y s).port.betaBand c k l) ≫
      (rat B.R).map (inv ((B.yarn y s).port.betaBand 0 k l)) ≫
      (B.yarnDoor y s 0 p.arch k l).hom =
    (B.yarnDoor y s c p.arch k l).hom := by
  refine B.through_door y s (v := p.arch) (k := k) (l := l)
    (fun c => (rat B.R).map ((B.yarn y s).port.betaBand c k l)) (fun _ => ?_) _ ?_ c
  · rw [← Functor.map_comp,Tide.Port.alphaBand_betaBand]
  · rw [← Functor.map_comp_assoc, IsIso.hom_inv_id, (rat _).map_id, id_comp]

private lemma climb_drift {R : P2.Realization} (X : Shore R) (q : Nat.Primes)
    (k l) (e : c ≤ d) :
    (rat R).map (X.alphaBand e (.finite q) k l) ≫ X.drift d q k l =
      X.drift c q k l := by
  rw [← Tide.push_alphaBand, Tide.alphaBand, drift, Wide.Band.Hom.app_app]
  have h : X.climb q e ≫ X.slide q d 0 = X.slide q c 0 := by
    rw [← slide_of_le,slide_slide]
  exact Wide.Band.Hom.congr_app h _ _

lemma drift_door (q : p.S) (c k l) :
    (B.yarn y s).drift c q.1 k l ≫ (B.yarnDoor y s 0 (pierPlace p q) k l).hom =
    (B.yarnDoor y s c (pierPlace p q) k l).hom := by
  refine B.through_door y s (v := pierPlace p q) (k := k) (l := l)
    (fun c => (B.yarn y s).drift c q.1 k l)
    (fun e => climb_drift _ _ _ _ e) _ ?_ c
  rw [drift_zero,id_comp]

/-! ### High expansion to the porch -/

abbrev doorAt (c : ℝ) (v : p.cfg.V) (k l : ℝ) :
    (B.yarnA J).obj ((B.yarnBand y s c v).B k l) ≅
    IP.const.obj ((B.portBand J y s v).B k l) :=
  (B.yarnAQ J).mapIso (B.yarnDoor y s c v k l)

variable {s}

abbrev yarnTail (v : p.cfg.V) (h : B.paid p s c a) (hk : k ≤ -a v) :
    (B.yarnA J).obj (B.yarnE y s c a) ⟶ (B.portBand J y s v).tail k :=
  (B.yarnHatch J y h).hom ≫ (B.raw J y).highTail (B.play p s) v c a hk

lemma yarnDepth {v : p.cfg.V} (hk : k ≤ -a v) : k ≤ -prolong a v.val := by
  simpa

lemma tail_door (v : p.cfg.V) (h : B.paid p s c a) (hk : k ≤ -a v) (l : ℝ) :
    B.yarnTail J y v h hk ≫ (B.portBand J y s v).tailπ k l =
      (B.yarnA J).map (((B.yarn y s).X c).read v.val l (B.yarn_high y h) (yarnDepth hk)) ≫
        (B.doorAt J y s c v k l).hom := by
  unfold yarnTail
  rw [assoc, Valid.highTail_π]
  exact B.yarnAQ_square J _ _ _ (B.back.ebMap y h hk l)
    (B.back.expand_perform y (B.rim_here s) h hk l)

abbrev yarnGL (s) (v : p.cfg.V) :
    (B.rimG J y).obj s ⟶ (B.portBand J y s v).laur :=
  ((B.raw J y).glv v).app (B.play p s)

lemma tail_yarnGL (v : p.cfg.V) (h : B.paid p s c a) (hk : k ≤ -a v) :
    B.yarnTail J y v h hk ≫ (B.portBand J y s v).tailι k =
      B.rimEnter J y h ≫ B.yarnGL J y s v := by
  unfold yarnTail rimEnter yarnGL
  erw [assoc,Valid.highTail_ι,assoc,Valid.highG_glv]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
