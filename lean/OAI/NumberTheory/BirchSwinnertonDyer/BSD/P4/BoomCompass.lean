module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Colonnade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Billboard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Metal
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Brutal
public import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Tremolo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge.Float
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Draught
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Spinnaker

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits

/-! # Exactness on the local rational residue -/

namespace BSD.P4
open Rec Depth Landing Wide Headers

namespace Headers.Billed

variable {R : P2.Realization}

abbrev current (i : ℤ) : Billed R .safe ⥤ Current R where
  obj X := (X.obj i).raiseStrong (X.easy.integral i)
  map f := (f.app i).raiseStrong (ChargeAt.potent i ⟨_, le_rfl, f.bill⟩)

instance (i : ℤ) : (current (R := R) i).Additive where
  map_add := by intros; rfl

end Headers.Billed

namespace Basin
variable (B : Basin) (p : Nat.Primes) {X Y : Primary} (f : X ⟶ Y)
local notation "V" => fun X => B.vista X p

abbrev eyepiece (X : Primary) : Reactor (V X) :=
  (B.driftwood X).image (keel B.R p).rev

abbrev spireCoeff (s i) :
    ((B.spire X).slot s).term i ⟶ ((B.spire Y).slot s).term i :=
  (Billed.current i).map (B.cloudedMap f s)

abbrev vistaCoeff (s i) :
    ((V X).slot s).term i ⟶ ((V Y).slot s).term i :=
  (keel B.R p).rev.map (B.spireCoeff f s i)

lemma spireCoeff_d (s i) :
    B.spireCoeff f s i ≫ (B.driftwood Y).d s i =
      (B.driftwood X).d s i ≫ B.spireCoeff f s (i+1) :=
  viaForget (B.d_bearing f s i).symm

lemma vistaCoeff_d (s i) :
    B.vistaCoeff p f s i ≫ (B.eyepiece p Y).d s i =
      (B.eyepiece p X).d s i ≫ B.vistaCoeff p f s (i+1) := by
  have e := congrArg (keel B.R p).rev.map (B.spireCoeff_d f s i)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

abbrev glass (i) := Billed.current i ⋙ (keel B.R p).rev

lemma glass_slide (X s t i) :
    (B.glass p i).map (B.shiftCloud X s t) = (V X).slide s t i :=
  (B.spire X).map_slide (keel B.R p).rev s t i

@[reassoc]
lemma vistaCoeff_slide (s t i) :
    B.vistaCoeff p f s i ≫ (V Y).slide s t i =
      (V X).slide s t i ≫ B.vistaCoeff p f t i := by
  have e := congrArg (B.glass p i).map (B.shiftCloud_comm f s t)
  rw [Functor.map_comp, Functor.map_comp, glass_slide, glass_slide] at e
  exact e.symm

@[instance_reducible]
def vistaReceiver (X i) : Receiver (B := B) (B.glass p i) X ((V X).hall i) where
  ι s := (V X).enter s i
  comm h := (congrArg (· ≫ _) (B.glass_slide p X _ _ i)).trans ((V X).slide_enter i h)
  ext _ _ e := (V X).enter_ext e
  desc f h :=
    let w {s t} (a : s ≤ t) : (V X).slide s t i ≫ f t = f s := by
      exact ((congrArg (· ≫ f t) (B.glass_slide p X s t i)).symm.trans (h a))
    ⟨(V X).leave f @w, (V X).enter_leave f @w⟩

def scopeCoeff (i) : (V X).hall i ⟶ (V Y).hall i :=
  ((B.vistaReceiver p X i).exists_covers (B.vistaReceiver p Y i) f).choose

@[reassoc]
lemma enter_scopeCoeff (s i) :
    (V X).enter s i ≫ B.scopeCoeff p f i = B.vistaCoeff p f s i ≫ (V Y).enter s i :=
  ((B.vistaReceiver p X i).exists_covers (B.vistaReceiver p Y i) f).choose_spec s

@[reassoc]
lemma scopeCoeff_survey (s i) :
    B.scopeCoeff p f i ≫ (V Y).survey s i = (V X).survey s i ≫ B.vistaCoeff p f s i :=
  (V X).enter_ext fun t => by
    rw [enter_scopeCoeff_assoc, Stack.enter_survey, Stack.enter_survey_assoc, vistaCoeff_slide]

lemma scopeCoeff_d (i) :
    B.scopeCoeff p f i ≫ (B.eyepiece p Y).dh i =
      (B.eyepiece p X).dh i ≫ B.scopeCoeff p f (i+1) :=
  (V Y).survey_ext fun s => by
    rw [assoc, assoc, Reactor.dh_survey, scopeCoeff_survey, scopeCoeff_survey_assoc,
      Reactor.dh_survey_assoc, vistaCoeff_d]

abbrev panorama (X) := (B.eyepiece p X).arcade

abbrev panoramaMap : B.panorama p X ⟶ B.panorama p Y where
  f := B.scopeCoeff p f
  comm' i _ h := by
    cases h
    rw [Reactor.arcade_d, Reactor.arcade_d]
    exact B.scopeCoeff_d p f i

lemma panoramaMap_survey (s i) :
    (B.panoramaMap p f).f i ≫ (V Y).survey s i =
      (V X).survey s i ≫ B.vistaCoeff p f s i :=
  B.scopeCoeff_survey p f s i

lemma panoramaMap_splits {Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Coeff.Designated f.hom g.hom) (i) :
    Splits ((B.panoramaMap p f).f i) ((B.panoramaMap p g).f i) :=
  (B.vistaReceiver p X i).splits (B.vistaReceiver p Y i) (B.vistaReceiver p Z i) h _ _
    (fun s => B.enter_scopeCoeff p f s i) (fun s => B.enter_scopeCoeff p g s i)

end Basin

namespace Rec.Reactor
open _root_.CochainComplex CochainComplex
variable {C : Type*} [Category* C] [Abelian C]

lemma brutal_splits (p : ℤ → Prop) {X Y Z : CochainComplex C ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} (i) (h : Splits (f.f i) (g.f i)) :
    Splits ((brutalMap p f).f i) ((brutalMap p g).f i) :=
  ⟨h.some.retract _ _ _ _ _ _
    (X.bin_bout p i) (Y.bin_bout p i) (Z.bin_bout p i)
    (brutalMap_bin p f i) (brutalMap_bin p g i)
    (bout_brutalMap p f i) (bout_brutalMap p g i)⟩

variable [HasColimitsOfShape ℝ C] [HasExactColimitsOfShape ℝ C]
  [SharedCat.SubobjectComplete C] {X : Stack C} (r : Reactor X)

lemma arcade_pad : r.arcade.d 0 1 = 0 := by
  suffices r.dh 0 = 0 from (r.arcade_d 0).trans this
  exact X.survey_ext fun s => by rw [dh_survey, pad, comp_zero, zero_comp]

abbrev trimPad : r.arcade ⟶ r.arcade.brutalGE 1 where
  f := r.arcade.bout _
  comm' i _ h := by
    cases h
    by_cases a : 1 ≤ i
    · exact r.arcade.bout_d _ _ _ a
    by_cases b : i = 0
    · subst i
      rw [brutal_d, show (0 : ℤ)+1 = 1 from rfl, arcade_pad, zero_comp, comp_zero, comp_zero]
    exact (r.arcade.isZero_brutal (1 ≤ ·) (i+1) (by omega)).eq_of_tgt _ _

lemma trimPad_iso {i} (h : i ≠ 0) : IsIso (r.trimPad.f i) := by
  by_cases k : 1 ≤ i
  · exact (r.arcade.brutalXIso (1 ≤ ·) i k).isIso_inv
  have z : IsZero (X.hall i) := (IsZero.iff_id_eq_zero _).mpr
    (X.enter_ext fun s => (X.term_neg s (by omega : i < 0)).eq_of_src _ _)
  exact ⟨0, z.eq_of_src _ _, (r.arcade.isZero_brutal _ _ k).eq_of_src _ _⟩

end Rec.Reactor

namespace Basin
open _root_.CochainComplex CochainComplex
variable (B : Basin) (p : Nat.Primes) {X Y Z : Primary} (f : X ⟶ Y)

abbrev azimuth (X) := (B.panorama p X).brutalGE 1

abbrev unpad (X) : B.panorama p X ⟶ B.azimuth p X :=
  (B.eyepiece p X).trimPad

abbrev azimuthMap : B.azimuth p X ⟶ B.azimuth p Y :=
  brutalMap _ (B.panoramaMap p f)

@[reassoc]
lemma unpad_azimuthMap :
    B.unpad p X ≫ B.azimuthMap p f = B.panoramaMap p f ≫ B.unpad p Y := by
  ext i : 1
  exact bout_brutalMap (1 ≤ ·) (B.panoramaMap p f) i

lemma panorama_unit : IsZero (B.panorama p .unit) := by
  rw [IsZero.iff_id_eq_zero]
  ext i : 1
  exact (B.vista .unit p).enter_ext fun s =>
    ((B.glass p i).map_isZero (B.clouded_unit s)).eq_of_src _ _

lemma azimuth_unit : IsZero (B.azimuth p .unit) :=
  .of_mono ((B.panorama p .unit).ιBrutalGE 1) (B.panorama_unit p)

lemma azimuthMap_ses {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Coeff.Designated f.hom g.hom) :
    IsSES (B.azimuthMap p f) (B.azimuthMap p g) :=
  IsSES.of_f fun i =>
    (Reactor.brutal_splits (1 ≤ ·) i (B.panoramaMap_splits p h i)).ses.isSES

end Basin
end BSD.P4

namespace BSD.P4.Basin
open Rec Depth Landing Soundings Shore P3.Paired Ripple Subobject
variable (B : Basin) (p : Nat.Primes) {X Y : Primary} (f : X ⟶ Y)

abbrev dory := (Pair.complexFunctor _ _).map (B.basinCoeff p p f)

namespace Gravel
variable {B} (g : B.Gravel) (d : ℤ → ℝ) (r : ℝ)

local notation "sk" => (B.dory p f)

lemma dory_maps (i u) :
    MapsTo ((sk).f i) (((g.raft X p d).slot.term i).U r u) (((g.raft Y p d).slot.term i).U r u) := by
  have k (j) := Mobile.move_depth ((g.raft X p d).m j) ((g.raft Y p d).m j)
    (B.laneCoeff_pays f j r 0).reaches
    (B.laneCoeff_allows f p j (Splice.depth p (d j) u))
  exact ((std _ i).mapsTo_map (std _ i)).mpr ⟨k _, k _⟩

lemma dory_flows (i) :
    Flows ((g.raft X p d).slot.term i) ((g.raft Y p d).slot.term i) ((sk).f i) r r :=
  ⟨g.dory_maps p f d r i _, fun _ => ⟨_, g.dory_maps p f d r i _⟩⟩

variable {v : Profile} (ok : ∀ n, v n (.finite p) ≤ -d n)

local notation "PH" => fun Z => pages p (B.pair Z) r v

def lineslide (v : Profile) (i) :
    (pages p (B.pair X) r v).A.term i ⟶ (pages p (B.pair Y) r v).A.term i :=
  (pages p (B.pair X) r v).A.dia (pages p (B.pair Y) r v).A
    (fun n => (surfaced B.R p).map (B.laneCoeff_pays f n r (v n)).sectionMap) i

lemma lash_lineslide (i) :
    ((PH X).term i).Lash ((PH Y).term i) (B.axialDia f r v i) (lineslide p f r v i) :=
  (PH X).dia (PH Y) (fun n => coral_map p (B.laneCoeff_pays f n r (v n)).sectionMap) i

lemma dory_dia (i) :
    (sk).f i = (outline _).dia (outline _) ((B.basinCoeff p p f).f) i := rfl

lemma cord_dory (i) :
    (g.raft X p d).cord ok r i ≫ (g.dory_flows p f d r i).base.restrict =
      lineslide p f r v i ≫ (g.raft Y p d).cord ok r i := by
  rw [← cancel_mono (((g.raft Y p d).slot.term i).U r 0).arrow, assoc, assoc, MapsTo.restrict_arrow]
  rw [← assoc, cord_arrow, cord_arrow, dory_dia, Slots.dia_dia, lineslide, Slots.dia_dia]
  exact congrArg (fun l => (PH X).A.dia (outline (basin (B.pair Y) p p)) l i)
    (funext fun n => (B.laneCoeff_pays f n r (v n)).flarp p p)

lemma tune_vistaCoeff {s}
    (m : Tremolo (g.raft X p d) (B.song X).motif s)
    (n : Tremolo (g.raft Y p d) (B.song Y).motif s)
    (h : B.Aligned X Y) (i) :
    (m.tune i).app r ≫ B.vistaCoeff p f s i =
      (g.dory_flows p f d r i).base.restrict ≫ (n.tune i).app r := by
  refine m.square n (g.dory_flows p f d r i) (B.spireCoeff f s i) ?_
  rw [← assoc _ (MapsTo.restrict _), cord_dory, assoc, ← assoc]
  exact ((m.lash ..).comp ((keel B.R p).top_map _)).settle
    ((lash_lineslide p f r i).comp (n.lash ..)) (B.F_bearing f h ..)

lemma cord_inr :
    (floes (B.pair X) p v r 1).inr ≫ (g.raft X p d).cord ok r 1 ≫
      (((g.raft X p d).slot.term 1).U r 0).arrow =
      (B.lane X 1).flarp p p r (v 1) ≫ biprod.inr := by
  rw [cord_arrow]
  exact (PH X).A.inr_dia (outline (basin _ p p)) _ _

lemma tune_low {s} (m : Tremolo (g.raft X p d) (B.song X).motif s) (l : r ≤ r₀.φ) :
    (floes (B.pair X) p v r 1).inr ≫ (g.raft X p d).cord ok r 1 ≫ (m.tune 1).app r = 0 :=
  (((PH X).spread 1).inr.comp (m.lash ok r 1)).settle (.zero ..)
    (((B.song X).one r v s).trans (B.peep_low X l _ s))

end Gravel
end BSD.P4.Basin

open Preadditive

/-! # Compass: the residue square for the whole trench -/

namespace BSD.P4.Basin
open SharedCat Rec Depth Landing Local Soundings Shore Glaze
open Subobject P3.Paired _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

variable {B : Basin} (g : B.Gravel) (p : Nat.Primes)
  {s : Soundings} {S Ω : Finset Nat.Primes} {X Y : Primary}

namespace Gravel

abbrev compass (X : Primary) : B.Windrose p X where
  R := B.azimuth p X
  residue := g.deluge X p ≫ B.unpad p X

variable (f : X ⟶ Y)

local notation "T" => fun Z => Pair.totals (basin (B.pair Z) p p) (trench (B.pair Z) p p)

@[reassoc]
lemma set_abyss (d r i) :
    g.setTrench X p d r i ≫ (B.abyss_map p f).full.f i =
      (g.dory_flows p f d r i).base.restrict ≫ g.setTrench Y p d r i := by
  rw [← cancel_mono (T Y i).arrow, assoc, assoc]
  have e : (B.abyss_map p f).full.f i ≫ (T Y i).arrow =
      (T X i).arrow ≫ (B.dory p f).f i := MapsTo.restrict_arrow (Pair.totals_map (B.abyss_map p f) i)
  rw [e, setTrench, setTrench, ofLE_arrow_assoc, ofLE_arrow, MapsTo.restrict_arrow]

lemma deluge_map (h : B.Aligned X Y) :
    (B.abyss_map p f).full ≫ g.deluge Y p =
      g.deluge X p ≫ B.panoramaMap p f := by
  ext i : 1
  refine g.trench_ext X p fun d r => survey_ext B Y p fun t ht => ?_
  rw [comp_f, comp_f, set_abyss_assoc]
  simp only [assoc]
  rw [set_deluge_survey _ _ _ _ _ _ ht, panoramaMap_survey,
    set_deluge_survey_assoc _ _ _ _ _ _ ht]
  exact (g.tune_vistaCoeff p f d r _ _ h i).symm

lemma natural (h : B.Aligned X Y) :
    Windrose.Natural f (g.compass p X) (g.compass p Y) (B.azimuthMap p f) := by
  simp only [Windrose.Natural, compass, assoc, unpad_azimuthMap]
  rw [← assoc, g.deluge_map p f h, assoc]

variable (x : B.Beachhead s S Ω X)

private lemma ok (p : Nat.Primes) (n : ℤ) :
    (0 : Rec.Profile) n (.finite p) ≤ -(0 : ℤ → ℝ) n := by simp

@[reassoc]
private lemma launch_exit :
    launch S (B.pair X) p p ≫ (x.exit p).f 1 =
      (floes (B.pair X) p 0 0 1).inr ≫
        (g.raft X p 0).cord (ok p) 0 1 ≫ g.setTrench X p 0 0 1 := by
  rw [← cancel_mono (T X 1).arrow, assoc, assoc, assoc]
  rw [Beachhead.exit, IsSub.ofLE_f, ofLE_arrow, launch_arrow, setTrench, ofLE_arrow, g.cord_inr]
  rfl

lemma launch_deluge :
    launch S (B.pair X) p p ≫ (x.exit p).f 1 ≫ (g.deluge X p).f 1 = 0 := by
  refine survey_ext B X p fun t ht => ?_
  rw [assoc, assoc, g.launch_exit_assoc p x, set_deluge_survey _ _ _ _ _ _ ht, zero_comp]
  exact g.tune_low p _ _ _ _ (by radii₀)

lemma launch_zero :
    launch S (B.pair X) p p ≫ (x.exit p ≫ (g.compass p X).residue).f 1 = 0 := by
  simpa only [comp_f, compass, zero_comp, assoc] using
    congrArg (· ≫ (B.unpad p X).f 1) (g.launch_deluge p x)

end Gravel

namespace Harbor
variable {p} {r : Filling.Radius p} {d : ℤ → ℝ} (h : B.Harbor X s S Ω r d)

include h in
lemma head : B.Beachhead s S Ω X :=
  ⟨h.sup_entry, B.seas_of h.guard h.entry, h.brisk⟩

variable {g}

section
variable (w : Landing.Buoy (basin (B.pair X) p p).complex (g.raft X p d).slot.term)

lemma depth :
    w.net = (basin (B.pair X) p p).totals (h.head.compact p p).lan :=
  funext fun i => (w.net_eq i).trans ((h.chart g).shallows_total i).symm

def adapter : w.netC ⟶ (h.head.wide p p).full :=
  w.net_sub.ofLE _ ((h.depth w).le.trans (Pair.totals_mono _
    (shallows_le_dune s S (B.pair X) p p)))

lemma adapter_range :
    h.adapter w ≫ (h.head.wide p p).stable.isSub.ι = w.net_sub.ι :=
  IsSub.ofLE_ι ..

lemma away (q : Ω) (e : q ≠ (h.drift g).here) :
    (h.drift g).press.U q = (h.head.compact p q).lan :=
  ((h.drift g).press_edge q e).trans ((g.raft X p d).shallows_eq
    (fun k => e (Subtype.ext k))).symm

private lemma net_ext (i) {T : B.R.sat.RAb}
    {f k : w.netC.X i ⟶ T} (e : ∀ t, w.set t i ≫ f = w.set t i ≫ k) :
    f = k := by
  rw [← sub_eq_zero, ← image_eq_bot_iff, ← push_top, ← w.union i,
    push_iSup, iSup_eq_bot]
  intro t
  rw [← image_comp, image_eq_bot_iff, comp_sub, e, sub_self]

@[reassoc]
lemma set_adapter (t i) :
    w.set t i ≫ (h.adapter w).f i ≫ (h.head.exit p).f i = g.setTrench X p d t i := by
  rw [adapter, Beachhead.exit, IsSub.ofLE_f, IsSub.ofLE_f, Buoy.set, ofLE_comp_ofLE, ofLE_comp_ofLE]

end

variable {a l c t : ℝ} {q : ℕ}
variable (w : Wharf (basin (B.pair X) p p).complex (g.raft X p d).slot.term
  (B.eyepiece p X) a l)

abbrev zeta : w.stash ⟶ B.azimuth p X :=
  w.inclusion ≫ B.unpad p X

variable {w}

lemma zeta_iso (u : Afloat w c t q) (i) :
    IsIso ((Frac.functor (some p.val)).map ((zeta w).f i)) := by
  by_cases e : i = 0
  · subst i
    have z : IsZero (w.stash.X 0) := by
      change IsZero (w.store 0 : B.R.sat.RAb)
      rw [u.blank]
      exact (Limits.isZero_zero ..).of_iso botCoeIsoZero
    have y : IsZero ((B.azimuth p X).X 0) :=
      isZero_brutal _ _ _ (by norm_num)
    have : IsIso ((zeta w).f 0) := ⟨0, z.eq_of_src _ _, y.eq_of_src _ _⟩
    infer_instance
  have : IsIso ((Frac.functor (some p.val)).map (w.inclusion.f i)) :=
    (u.span i e).isIso
  have : IsIso ((B.unpad p X).f i) := Reactor.trimPad_iso _ e
  rw [zeta, comp_f, Functor.map_comp]
  infer_instance

variable (rain : ∀ u i, w.set u i ≫ w.readout.f i =
  g.setTrench X p d u i ≫ (g.deluge X p).f i)
include rain

lemma adapter_deluge :
    h.adapter w.toBuoy ≫ h.head.exit p ≫ g.deluge X p = w.readout := by
  ext i : 1
  refine net_ext w.toBuoy i fun u => ?_
  rw [comp_f, comp_f, set_adapter_assoc, rain]

lemma adapter_residue :
    h.adapter w.toBuoy ≫ h.head.exit p ≫ (g.compass p X).residue =
      w.cross ≫ zeta w := by
  simp only [Gravel.compass, zeta, Wharf.cross_inclusion_assoc]
  rw [← h.adapter_deluge rain, assoc, assoc]

-- give witness directly (not just existence)
lemma fitsDock (u : Afloat w c t q) :
    Wedge.FitsDock (h.drift g).press u.mooring
      (h.head.wedge (g.compass p X) h.sup_guard h.hp)
      (h.adapter w.toBuoy) (zeta w) where
  away := h.away
  depth := h.depth _
  range := h.adapter_range _
  residue := h.adapter_residue rain

end Harbor
end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
