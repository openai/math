module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PortLane

/-! # Activation on singleton steps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4
open Log

namespace Rect.Backdrop
open Wide
variable {C : Context} (D : Backdrop C) {Y Z : Primary}
  (f : Y ⟶ Z) {s : Scene} (hs : Here C s.face) {I : Slab}

@[reassoc] theorem gaugeQ_map (h : I.lo ≤ I.hi) :
    (D.gaugeQ Y hs I).hom ≫ ((D.ribbon_valid hs).legal_coeff f).map h =
      D.send f (.step s I) ≫ (D.gaugeQ Z hs I).hom := by
  obtain ⟨a,ha,_⟩ := (D.wide Y s I.lo).exists_high_ge 0
  obtain ⟨b,hb,ab⟩ := (D.wide Z s I.hi).exists_high_ge a
  obtain ⟨c,hc,bc⟩ := (D.wide Y s I.hi).exists_high_ge b
  have := D.epi_see Y hs I h (ha.mono (ab.trans bc)) hc
  have ok := ((D.ribbon_valid hs).coeff_free f I.hi).refl c
  rw [← cancel_epi (D.see Y s I I.hi hc), D.see_gaugeQ_assoc Y hs I h,
    D.see_send_assoc f s I I.hi hc (hb.mono bc) ok,
    D.see_gaugeQ Z hs I h]
  have e := (((D.ribbon_valid hs).legal_coeff f).respects h).atE_map I.hi hc (hb.mono bc) (ok.push (payQ C) _ _)
  refine e.trans (congrArg (· ≫ _) ?_)
  exact Hom.push_onE _ _ _ _ _ _ ok

@[reassoc] theorem gauge_dmap (h : I.lo ≤ I.hi) :
    (D.gauge Y hs I).hom ≫ ((D.ribbon_valid hs).legal_coeff f).dmap h =
      (Raw.baseChange C.R.W.aqΛ).map (D.send f (.step s I)) ≫ (D.gauge Z hs I).hom := by
  erw [← map_gaugeQ, ← map_gaugeQ, Calm.Legal.dmap_eq,
    ← Functor.map_comp, gaugeQ_map _ _ _ h, Functor.map_comp]

end Rect.Backdrop

namespace Basin
open Rect Rect.Backdrop Rec

variable (B : Basin)

abbrev canopy : Backdrop B.toContext := nominal B.toContext

def berthed (a : Seat) : Prop := ↑a.face ⊆ B.park

theorem berthed_single (I) :
    B.berthed (.placed (.single (B.axis 0) I)) :=
  fun _ h => Finset.mem_singleton.mp h ▸ B.axis_park 0

variable {B} {a : Seat}

lemma berthed.foot (h : B.berthed a) : B.canopy.foot a.face ⊆ B.park :=
  Set.union_subset h ((nominal_live _).le.trans (Set.empty_subset _))

lemma berthed.aloft (h : B.berthed a) : B.canopy.Aloft B.pool a :=
  ⟨Set.Subset.trans h B.park_axes, B.pool_free.mono_right h.foot⟩

lemma berthed.span (h : B.berthed a) (i) : B.canopy.Span B.pool B.poolAux i iris a :=
  ⟨h.aloft, B.pool_disjoint.symm, B.poolAux_free.mono_right h.foot,
    (nominal_standard_basin B).width_pos i, by
      rw [nominal_width,B.width]
      exact b_lt_iris⟩

variable (B) (Y : Primary)

lemma bow_here : Here B.toContext B.bow.val.face :=
  (B.berthed_single iris).aloft.here

abbrev bwStep (I) := B.canopy.step Y B.bow.1 I

def lightUp (I) : (payQ _).obj (B.pool.J Y) ⟶ B.bwStep Y I :=
  ignite B.pool Y (B.axis 0) I

/-- Lie extraction. -/
def wick :
    B.bwStep Y iris ⟶ (payQ _).obj (B.pool.J Y) :=
  B.canopy.showCell Y (thick_single _ _) ≫
    (truss B.pool Y).undo B.poolAux (B.axis 0) iris .blank (.placed (.single (B.axis 0) iris))

@[reassoc] lemma lightUp_wick :
    B.lightUp Y iris ≫ B.wick Y = 𝟙 _ := by
  rw [lightUp, wick, ignite_show_assoc _ _ _ (B.berthed_single iris).aloft]
  exact (truss B.pool Y).up_undo (.single _ le_rfl) ((B.berthed_single iris).span _)

attribute [local instance_reducible] Plate.single
@[reassoc] lemma lightUp_turn {I J} (l : I ≤ J) :
    B.lightUp Y I ≫ B.canopy.turn Y (.self B.bow.1 l) = B.lightUp Y J := by
  have h : Plate.single (B.axis 0) I ≤ Plate.single (B.axis 0) J :=
    ⟨le_refl _, fun _ _ => l⟩
  have e : B.canopy.skim Y (gen_single (B.axis 0) I) ≫ B.canopy.turn Y (.self B.bow.1 l) =
      B.canopy.act Y h ≫ B.canopy.skim Y (gen_single (B.axis 0) J) :=
    (go_go ..).trans (go_go ..).symm
  rw [lightUp, lightUp, ← point_skim _ _ _ (B.berthed_single I).aloft, assoc, e,
    Awning.point_act_assoc _ _ (B.berthed_single J).aloft]
  exact point_skim _ _ _ (B.berthed_single J).aloft

variable {Y} {Z : Primary} (f : Y ⟶ Z)

@[reassoc] lemma lightUp_send (I) :
    B.lightUp Y I ≫ B.canopy.send f (.step B.bow.1 I) =
      (payQ _).map (B.pool.mapJ f) ≫ B.lightUp Z I :=
  ignite_send _ _ _ (B.berthed_single I).aloft

@[reassoc] lemma send_wick :
    B.canopy.send f (.step B.bow.1 iris) ≫ B.wick Z =
      B.wick Y ≫ (payQ _).map (B.pool.mapJ f) := by
  rw [wick, wick, assoc]
  refine (B.canopy.send_go_assoc f (.showCell (thick_single _ _))
    (.showCell (thick_single _ _)) _).trans (congrArg _ ?_)
  exact (truss_undo_send f (.single _ le_rfl) ((B.berthed_single iris).span _)).symm

variable (Y)

lemma legal_draw :
    Calm.Legal (B.buoyPilot Y B.bow) (B.hubPilot D₀ Y 1) (B.draw Y) :=
  (B.legal_cArr Y B.bow_cell rfl).comp (B.legal_give D₀ Y _)

lemma legal_loose :
    Calm.Legal (B.hubPilot D₀ Y 1) (B.buoyPilot Y B.bow) (B.loose Y) :=
  (B.legal_take D₀ Y _).comp (B.legal_cArr Y B.cell_bow rfl)

attribute [local instance_reducible] Lens.nominal P2.Box.base

variable {I J : Slab}

local notation "F" => Raw.baseChange B.R.W.aqΛ

def nock (h : I.lo ≤ I.hi) :
    (F).obj (B.bwStep Y I) ≅ (B.lanePilot Y 1).chart.K h :=
  B.canopy.gauge Y B.bow_here I ≪≫
  { hom := (B.legal_draw Y).dmap h
    inv := (B.legal_loose Y).dmap h
    hom_inv_id := (B.legal_draw Y).dmap_pair h (B.legal_loose Y) (B.draw_loose Y)
    inv_hom_id := (B.legal_loose Y).dmap_pair h (B.legal_draw Y) (B.loose_draw Y) }

lemma nock_hom (h : I.lo ≤ I.hi) :
    (B.nock Y h).hom = (B.canopy.gauge Y B.bow_here I).hom ≫ (B.legal_draw Y).dmap h := rfl

@[reassoc] lemma nock_proj (h : I.lo ≤ I.hi) (k : J.lo ≤ J.hi) (l : I ≤ J) :
    (B.nock Y h).hom ≫ (B.lanePilot Y 1).chart.proj h k l.1 l.2 =
      (F).map (B.canopy.turn Y (.self B.bow.1 l)) ≫ (B.nock Y k).hom := by
  rw [nock_hom, nock_hom, assoc, (B.legal_draw Y).dmap_proj h k,
    B.canopy.gauge_proj_assoc Y B.bow_here h k l]

variable {Y} in
@[reassoc] lemma nock_coeff (h : I.lo ≤ I.hi) :
    (B.nock Y h).hom ≫ (B.legal_hubCoeff D₀ f 1).dmap h =
      (F).map (B.canopy.send f (.step B.bow.1 I)) ≫ (B.nock Z h).hom := by
  rw [nock_hom, nock_hom, assoc, Calm.Legal.dmap_dmap,
    Calm.Legal.congr_dmap _ _ (B.draw_coeff f),
    ← Calm.Legal.dmap_dmap _ (B.legal_cCoeff f _) (B.legal_draw Z)]
  exact B.canopy.gauge_dmap_assoc f B.bow_here h _

abbrev lie := B.R.W.extend.obj (B.pool.J Y)

/-- Activation of singleton horizontal data. -/
def kindle (h : I.lo ≤ I.hi) :
    B.lie Y ⟶ (B.lanePilot Y 1).chart.K h :=
  (F).map (B.lightUp Y I) ≫ (B.nock Y h).hom

/-- Extraction to Lie. -/
def snuff :
    (B.lanePilot Y 1).chart.K iris_lt.le ⟶ B.lie Y :=
  (B.nock Y iris_lt.le).inv ≫ (F).map (B.wick Y)

@[reassoc] lemma kindle_snuff :
    B.kindle Y iris_lt.le ≫ B.snuff Y = 𝟙 _ := by
  erw [kindle, snuff, assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, lightUp_wick,
    (F).map_id]
  rfl

@[reassoc] lemma nock_snuff :
    (B.nock Y iris_lt.le).hom ≫ B.snuff Y = (F).map (B.wick Y) := by
  erw [snuff, Iso.hom_inv_id_assoc]

@[reassoc] lemma kindle_proj (h : I.lo ≤ I.hi) (k : J.lo ≤ J.hi) (l : I ≤ J) :
    B.kindle Y h ≫ (B.lanePilot Y 1).chart.proj h k l.1 l.2 = B.kindle Y k := by
  erw [kindle, assoc, B.nock_proj _ h k l, ← Functor.map_comp_assoc, B.lightUp_turn Y l]
  rfl

variable {Y}

@[reassoc] lemma kindle_coeff (h : I.lo ≤ I.hi) :
    B.kindle Y h ≫ (B.legal_hubCoeff D₀ f 1).dmap h =
      B.R.W.extend.map (B.pool.mapJ f) ≫ B.kindle Z h := by
  erw [kindle, assoc, nock_coeff, ← Functor.map_comp_assoc, lightUp_send, Functor.map_comp_assoc]
  rfl

@[reassoc] lemma coeff_snuff :
    (B.legal_hubCoeff D₀ f 1).dmap iris_lt.le ≫ B.snuff Z =
      B.snuff Y ≫ B.R.W.extend.map (B.pool.mapJ f) := by
  erw [← cancel_epi (B.nock Y iris_lt.le).hom, nock_coeff_assoc, nock_snuff, nock_snuff_assoc,
    ← Functor.map_comp, send_wick, Functor.map_comp]
  rfl

end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
