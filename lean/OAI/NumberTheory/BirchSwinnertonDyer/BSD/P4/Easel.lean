module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Axial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Concat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bearing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.HeightExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackSplit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive

/-! # Constant filtrations -/

namespace BSD.P4
open Wide
variable {R : P2.Realization}

namespace Calm

def Ease (X : Calm R) : Prop :=
  ∀ {s t : ℝ} (h : s ≤ t), ∃ g : X.X t ⟶ X.X s,
    g.Fits 1 ∧ X.inc h ≫ g = 𝟙 _ ∧ g ≫ X.inc h = 𝟙 _

variable {X : Calm R}

lemma Ease.quay (m : Ease X) (r : Reef X) : Ease r.quay := by
  intro s t h
  obtain ⟨g,f,u,v⟩ := m h
  have d : (r.res t).Descends (r.res s) g := by
    apply Residual.Descends.of_comm (i := false) (j := false)
    conv_rhs =>
      rw [← comp_id (_ ≫ _), ←u, assoc, ← assoc ((r.res s).J false), r.step, assoc]
    rw [← assoc g, v, id_comp]
  refine ⟨(r.cut t).induce (r.cut s) g, Endpoint.induce_fits _ _ d f,
    ((r.cut s).induce_comp _ _ (X.inc h) d).symm.trans ?_,
    ((r.cut t).induce_comp _ _ g (r.descends h)).symm.trans ?_⟩
  · rw [u, Endpoint.induce_id]; rfl
  · rw [v, Endpoint.induce_id]; rfl

lemma Ease.fleet {I : Type} [Finite I] {Y : I → Calm R}
    (m : ∀ i, Ease (Y i)) : Ease (fleet Y) := by
  intro s t h
  choose g f u v using fun i => m i h
  refine ⟨sum.diag (Shore.pack R) g,(sum.diag_fits ..).mpr f,?_,?_⟩
  · change sum.diag (Shore.pack R) (fun i => (Y i).inc h) ≫ sum.diag _ g = 𝟙 _
    exact sum.π_ext _ fun i => by rw [assoc,sum.diag_π,sum.diag_π_assoc,u,comp_id,id_comp]
  · change sum.diag _ g ≫ sum.diag (Shore.pack R) (fun i => (Y i).inc h) = 𝟙 _
    exact sum.π_ext _ fun i => by rw [assoc,sum.diag_π,sum.diag_π_assoc,v,comp_id,id_comp]

lemma dark {C : Type*} [Category C] [Preadditive C] {A B D : C}
    {u : A ⟶ B} {v : B ⟶ D} (k : Splitting u v) {g : B ⟶ A} (i : g ≫ u = 𝟙 _) :
    IsZero D := by
  have z : v = 0 := by rw [← id_comp v, ← i, assoc,k.zero,comp_zero]
  subst v
  rw [IsZero.iff_id_eq_zero, ← k.s_p, comp_zero]

lemma Ease.berth (m : Ease X) {s t : ℝ} (h : s ≤ t) :
    IsZero (X.berth (Shore.pack R) h).K := by
  let k := X.berthSplitting (Shore.pack R) h
  have x := X.high_left s t
  have y := X.high_right s t
  obtain ⟨g,f,-,v⟩ := m h
  have i : g.onE y x (f.refl _) ≫ X.alpha h x y = 𝟙 _ := by
    rw [Tide.alpha,Wide.Hom.onE_onE,Wide.Hom.congr_onE v,Wide.Hom.onE_id_self]
  exact dark k i

lemma Ease.step (m : Ease X) (s t) : IsZero (X.step s t) :=
  m.berth (min_le_right s t)

end Calm

open Ribbon

lemma Context.ease (C : Context) (a : C.Coast) {Y : Primary} (k : Y.obj.KTrivial) :
    (C.buoy Y a).Ease := by
  intro s t h
  have x := C.rock_valid a
  have l := ktrivial_link x k
  exact ⟨_, ktrivial_fits x k t s, (l s t).cancel (l t s), (l t s).cancel (l s t)⟩

namespace Basin
open Rec
variable (B : Basin)

section
variable {Y : Primary} (k : Y.obj.KTrivial)
include k

lemma ease (D : Design) (n) : (B.hub D Y n).Ease :=
  Calm.Ease.fleet fun i => Calm.Ease.quay (B.toContext.ease _ k) (B.reef D Y i)

lemma k_lamp (n) : IsZero ((B.refrain Y).cuff.lamp n) := by
  by_cases h : n = 0
  · subst n
    exact (earth _).map_isZero (B.pool.isZero_J k.drWeights)
  · exact (B.refrain Y).cuff.dark h

lemma k_band (n w) : IsZero (((B.refrain Y).cuff.band n).K w) :=
  (earth _).map_isZero (Calm.Ease.step (B.ease k D₀ n) w.lo w.hi)

lemma k_lane (t n) : IsZero (((B.refrain Y).stack.slot t).lane n) :=
  (IsZero.iff_id_eq_zero _).mpr <|
    ((B.refrain Y).cuff.hem t n).hom_ext
      ((B.k_lamp k n).eq_of_tgt _ _) ((B.k_band k ..).eq_of_tgt _ _)

end

lemma unit_lane (t n) : IsZero (((B.refrain .unit).stack.slot t).lane n) :=
  B.k_lane (Coeff.kTrivial_triv _) ..

lemma unit_term (t i) : IsZero (((B.refrain .unit).stack.slot t).term i) :=
  Slots.term_zero _ i (B.unit_lane ..) (B.unit_lane ..)

lemma aligned_unit (Y) : B.Aligned Y .unit := .inr B.unit_lane

section
variable {X Y Z : Primary} {f : X ⟶ Y} {g : Y ⟶ Z} (h : Coeff.Designated f.hom g.hom)
include h

lemma height_desig : X.height = Y.height := by
  have z : Z.Low := h.tag.elim (fun l => l.2.2) (fun k => k.kTrivial.isLow)
  rw [Primary.height_eq_max_of_ses X Y Z f.hom g.hom h.split, z.height,
    max_eq_left X.one_le_height]

lemma aligned_desig : B.Aligned X Y ∧ B.Aligned Y Z := by
  refine ⟨.inl (height_desig h), ?_⟩
  rcases h.tag with ⟨_,y,z⟩ | s
  · exact .inl ((Primary.Low.height y).trans (Primary.Low.height z).symm)
  · exact .inr (B.k_lane s.kTrivial)

end

end Basin
end BSD.P4

/-! # Integral gauge arithmetic -/

namespace BSD.P4
open Rec Depth Log Shore
variable {R : P2.Realization}
namespace Rec
section
variable {X Y Z : ℤ → Hall R}

structure Spread (s : ∀ i, SumFrame (X i) (Y i) (Z i)) : Prop where
  inl : Dry intParam (fun i => (s i).inl)
  inr : Dry intParam (fun i => (s i).inr)
  fst : Dry intParam (fun i => (s i).fst)
  snd : Dry intParam (fun i => (s i).snd)

section
variable {f : ∀ i, X i ⟶ Y i}
lemma dry_all (h : Safe intParam f) (k : ∀ i, Whole (f i)) : Dry intParam f :=
  h.toRWt.integral h.source_int h.target_int fun i => (k i).integral

lemma safe_after (h : Safe intParam f) {g : ∀ i, Y i ⟶ Z i} (k : Safe intParam g) :
    Safe intParam (fun i => f i ≫ g i) :=
  (h.comp k (.const ..) (.const ..)).weaken fun _ => le_of_eq (by ext <;> simp)
end
end

section
variable {X Y Z : ℤ → Raw R.W.Λ}

local notation "ι" => (small R)
lemma core_safe {f : ∀ i, (ι).obj (X i) ⟶ (ι).obj (Y i)}
    (h : ChargedLo 0 f) : Safe intParam f := by
  have e : f = (fun i => (ι).map ((ι).preimage (f i))) := funext fun _ => ((ι).map_preimage _).symm
  rw [e] at h ⊢
  exact .solo h.source.reflect_core h.target.reflect_core h.reflect_core

lemma spread {s : ∀ i, SumFrame ((ι).obj (X i)) ((ι).obj (Y i)) ((ι).obj (Z i))}
    (h : EasyFrame s) (k : ∀ i, IntFrame (s i)) : Spread s where
  inl := dry_all (core_safe h.inl) fun i => (k i).winl
  inr := dry_all (core_safe h.inr) fun i => (k i).winr
  fst := dry_all (core_safe h.fst) fun i => (k i).wfst
  snd := dry_all (core_safe h.snd) fun i => (k i).wsnd

end

lemma Jacket.Good.spread {A : Slots (Hall R)} {J : Jacket A} (h : J.Good) :
    Spread (fun i => (J.coat.sum i).fixed) :=
  Rec.spread h.easy.sum h.int.sum

namespace Envelope.Good

variable {X : ℤ → Shore R} {p : Profile} {r : Radii} {L : Loom r X}
  {E : Envelope L p} (c : E.Good) (hx : Weather X) (hp : Profile.Tidy p)
  {s t : ℝ}
include c

lemma hem (a : r.ν ≤ s) : Spread (E.hem a) :=
  Rec.spread (c.easy_hem a) (c.int_hem a)

include hx hp

lemma up (a : r.ν ≤ s) (b : s ≤ t) : Spread (E.up a b).seat :=
  Rec.spread (c.easy_up_seat hx hp a b) (c.int_up_seat a b)

lemma rig (b : s ≤ t) : Spread (E.rig b).lane where
  inl := dry_all ((L.fair hx).stage_inl b hp) fun i => (c.int_rig b i).winl
  fst := dry_all ((L.fair hx).stage_fst b hp) fun i => (c.int_rig b i).wfst
  inr := dry_all (safe_after (core_safe (c.step b).lane) ((L.fair hx).stage_inr b hp))
    fun i => (c.int_rig b i).winr
  snd := dry_all (safe_after ((L.fair hx).stage_snd b hp) (core_safe (c.step b).lane_inv))
    fun i => (c.int_rig b i).wsnd

end Envelope.Good

namespace Loom

variable {r : Radii} {X Y : ℤ → Shore R} (L : Loom r X) (K : Loom r Y)

lemma easy_lamp : Easy L.cuff.lamp :=
  (L.easy_hem 0).left

lemma dry_lamp {f : ∀ n, L.cuff.lamp n ⟶ K.cuff.lamp n}
    (x : L.lamp ⟶ K.lamp) (e : f 0 = (earth R).map x) :
    Dry intParam f := by
  refine RWt.glue (· = 0) ?_ ?_
  · let I := {n : ℤ // n = 0}
    change Dry (fun i : I => intParam (Subtype.val i)) (fun i => f (Subtype.val i))
    rw [show (Subtype.val : I → ℤ) = (fun _ => 0) from funext fun i => i.property]
    simp only [e]
    exact .core (R.W.preserves_extend.obj (TameSys.AllObj.const_obj _ L.lamp))
      (R.W.preserves_extend.obj (TameSys.AllObj.const_obj _ K.lamp))
      (R.W.preserves_extend.map (TameSys.AllObj.const_obj ..)
        (TameSys.AllObj.const_obj ..) (TameSys.AllMap.const_map _ x))
  · let I := {n : ℤ // ¬ n = 0}
    change Dry (fun i : I => intParam i) (fun i => f i)
    rw [show (fun i : I => f i) = (fun _ => 0) from
      funext fun i => (L.cuff.dark i.property).eq_of_src _ _]
    exact RWt.zero (L.easy_lamp.rtame.reindex _) (K.easy_lamp.rtame.reindex _)

end Loom
end Rec

namespace Basin
open Wide
variable (B : Basin) {X Y Z : Primary} (f : X ⟶ Y) (g : Y ⟶ Z)

lemma dry_lamp : Dry intParam (B.bearingLamp f) :=
  Loom.dry_lamp _ _ (B.pool.mapJ f) rfl

lemma lamp_splits (h : Coeff.Designated f.hom g.hom) :
    ∃ k : ∀ i, Splitting (B.bearingLamp f i) (B.bearingLamp g i),
      Dry intParam (fun i => (k i).r) ∧ Dry intParam (fun i => (k i).s) := by
  obtain ⟨t⟩ := B.pool.splitsJ f g h
  let k (i) : Splitting (B.bearingLamp f i) (B.bearingLamp g i) :=
    if hi : i = 0 then hi.symm ▸ t.map (earth _)
    else
      { r := 0
        s := 0
        zero := ((B.refrain X).cuff.dark hi).eq_of_src _ _
        i_r := ((B.refrain X).cuff.dark hi).eq_of_src _ _
        s_p := ((B.refrain Z).cuff.dark hi).eq_of_src _ _
        total := ((B.refrain Y).cuff.dark hi).eq_of_src _ _ }
  exact ⟨k,Loom.dry_lamp _ _ t.r rfl,Loom.dry_lamp _ _ t.s rfl⟩

end Basin
end BSD.P4

/-! # Coefficient arrows at compact gauges -/

namespace BSD.P4.Basin
open Rec Depth Log Shore
variable {B : Basin}

/-- A system of compact gauges. -/
structure Yardstick (B : Basin) where
  p : Profile
  tidy : Profile.Tidy p
  weather (X) : Weather (B.lane X)
  cloth (X) : Envelope (B.refrain X) p
  good (X) : (cloth X).Good

  dryX {X Y} (f : X ⟶ Y) (s) : Dry intParam (fun n => B.axialLane f n s (p n))
  cutX {X Y Z : Primary} {f : X ⟶ Y} {g : Y ⟶ Z} (h : Coeff.Designated f.hom g.hom) (s) :
    ∃ k : ∀ n, Wide.Splitting (B.axialLane f n s (p n)) (B.axialLane g n s (p n)),
      Dry intParam (fun n => (k n).r) ∧ Dry intParam (fun n => (k n).s)

namespace Yardstick

variable (M : B.Yardstick) {X Y : Primary} (f : X ⟶ Y)
  {s t : ℝ} (a : r₀.ν ≤ s) (b : s ≤ t)

abbrev canvas (X) (s) := waves (B.lane X) s M.p
abbrev sew (X) := (M.cloth X).step b
abbrev sewR (X) := (M.cloth X).trim a

abbrev gX (s n) :
    (M.canvas X s).lane n ⟶ (M.canvas Y s).lane n :=
  B.axialLane f n s _

def gK (n) :
    (M.sew b X).coat.lane n ⟶ (M.sew b Y).coat.lane n :=
  ((M.sew b X).laneIso n).hom ≫ B.bearingBand f n ⟨s,t⟩ ≫ ((M.sew b Y).laneIso n).inv

def gR (n) :
    (M.sewR a X).coat.lane n ⟶ (M.sewR a Y).coat.lane n :=
  ((M.sewR a X).laneIso n).hom ≫ B.bearingMap f s n ≫ ((M.sewR a Y).laneIso n).inv

abbrev sheet (X) := ((M.cloth X).rig b).lane
abbrev bed (X) := (M.cloth X).hem a

lemma sheet_l (n) :
    (M.sheet b X n).inl ≫ M.gX f t n = M.gX f s n ≫ (M.sheet b Y n).inl := by
  unfold sheet gX axialLane
  rw [Envelope.rig_inl,Envelope.rig_inl,
    Loom.rig_lane,Loom.rig_lane,Chart.stage_inl,Chart.stage_inl,
    ← Functor.map_comp, ← Functor.map_comp, Hom.Pays.sectionMap_raise, Hom.Pays.raise_sectionMap]

lemma sheet_r (n) :
    M.gX f t n ≫ (M.sheet b Y n).snd = (M.sheet b X n).snd ≫ M.gK f b n := by
  unfold sheet
  rw [gK,Envelope.rig_snd,Envelope.rig_snd,assoc _ (Iso.inv _),Iso.inv_hom_id_assoc,
    ← assoc, ← assoc, B.bearingBand_eq _ _ b]
  exact congrArg (· ≫ _) ((B.legal_hubCoeff D₀ f n).sectionMap_board b
    (B.laneCoeff_pays f n t (M.p n)))

lemma bed_l (n) :
    M.gR f a n ≫ (M.bed a Y n).fst = (M.bed a X n).fst ≫ B.bearingLamp f n := by
  unfold bed
  rw [gR,Envelope.hem_fst,Envelope.hem_fst,assoc,assoc,
    Iso.inv_hom_id_assoc,bearing_fst,assoc]

lemma bed_r (n) :
    M.gR f a n ≫ (M.bed a Y n).snd = (M.bed a X n).snd ≫ M.gK f a n := by
  unfold bed
  simp only [gR,gK,Envelope.hem_snd,assoc,Iso.inv_hom_id_assoc,bearing_snd_assoc,sewR,sew]

@[reassoc]
lemma gR_trim (n) :
    M.gR f a n ≫ ((M.sewR a Y).laneIso n).hom =
      ((M.sewR a X).laneIso n).hom ≫ B.bearingMap f s n := by simp [gR]


def dia :=
  (M.sewR a X).coat.dia (M.sewR a Y).coat (M.gR f a)

abbrev lift (X) := ((M.cloth X).up a b).seat
abbrev flag (X) := (M.sewR a X).termIso

@[reassoc]
lemma tie (i) :
    M.dia f a i ≫ (M.flag a Y i).hom = (M.flag a X i).hom ≫ B.bearingDia f s i := by
  simp only [dia,flag,bearingDia,Jacket.termIso_hom,Slots.dia_dia,gR_trim]

@[reassoc]
lemma tuck (X i) :
    (M.lift a b X i).inl ≫ (M.flag (a.trans b) X i).hom =
      (M.flag a X i).hom ≫ (B.refrain X).stack.slide s t i :=
  Envelope.up_seat_inl ..

lemma lift_dia (i) :
    (M.lift a b X i).inl ≫ M.dia f (a.trans b) i = M.dia f a i ≫ (M.lift a b Y i).inl := by
  rw [← cancel_mono (M.flag (a.trans b) Y i).hom,assoc,tie,assoc,tuck_assoc,tuck,
    tie_assoc,bearing_slide]

lemma lift_id (X i) : (M.lift a le_rfl X i).inl = 𝟙 _ := by
  rw [← cancel_mono (M.flag a X i).hom,tuck,Stack.slide_id,comp_id,id_comp]

lemma lift_comp {r} (c : t ≤ r) (X i) :
    (M.lift a b X i).inl ≫ (M.lift (a.trans b) c X i).inl =
      (M.lift a (b.trans c) X i).inl := by
  rw [← cancel_mono (M.flag ((a.trans b).trans c) X i).hom,assoc,tuck,tuck_assoc,tuck,
    Stack.slide_comp _ ((min_le_left ..).trans b)]

lemma flag_hom (X) : Safe intParam (fun i => (M.flag a X i).hom) :=
  core_safe ((M.good X).trim a |>.term ((B.refrain X).easy_slot s))

lemma flag_inv (X) : Safe intParam (fun i => (M.flag a X i).inv) :=
  core_safe ((M.good X).trim a |>.term_inv ((B.refrain X).easy_slot s))

end Yardstick
end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
