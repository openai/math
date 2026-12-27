module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.PerformanceExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tag

/-!
# A venue for a performance

In the target category we are given `X`: a frame tagged by the chart
of the arithmetic performance wherever faces are within `A`, and zero
outside. Geometry belongs to backdrop `D`, prices (`rate`) to `E`;
on retained faces we require them to agree up to zoom.

Two venues of interest:
* full performance after any additive realization,
* clip to `A`, restrict support to sufficiently spacious set of axes
  containing `A` and live footprint, then realize.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect

variable {C : Context} {p : Site} {Y : Primary}
variable {cat : Type*} [Category* cat] [Abelian cat]

structure Venue (D E : Backdrop C) (A : Set ℝ) (y : p.Admits Y) (X : Raw p.cfg cat) where
  S : Set ℝ
  F : Log.RawOver (C.inBlockQ S) ⥤ cat
  [additive : F.Additive]
  inf : S.Infinite
  incl : S ⊆ C.model.axes
  cl : C.halo S ⊆ S
  live : D.live ⊆ S
  axes : A ⊆ S
  std : D.Standard
  z : ℝ
  zoom : E.Zoom D A z
  tag {i : Frame p.cfg} (hi : ↑i.face ⊆ A) : Tag F (X.obj i) ((D.perform y).obj i)
  move {i j : Frame p.cfg} (e : i ⟶ j) (hi : ↑i.face ⊆ A) (hj : ↑j.face ⊆ A) :
    (tag hi).Travels (tag hj) (X.map e) ((D.perform y).map e)
  outside (i : Frame p.cfg) (hi : ¬↑i.face ⊆ A) : IsZero (X.obj i)

attribute [instance] Venue.additive

namespace Venue
open P3.Stars

variable {D E : Backdrop C} {A : Set ℝ}

def full (y : p.Admits Y) (hd : D.Standard) (F : QA C ⥤ cat) [F.Additive] :
    Venue D D C.model.axes y ((D.perform y).post F) where
  S := C.model.axes
  F := Log.RawOver.forget _ ⋙ F
  inf := C.model.infinite_axes
  incl := le_rfl
  cl := C.halo_axes.le
  live := D.axes
  axes := le_rfl
  std := hd
  z := 1
  zoom := ⟨one_pos, fun _ _ => (one_mul _).symm, fun _ _ => (one_mul _).symm⟩
  tag hi := Tag.taut _ ((D.perform_over y D.axes le_rfl C.halo_axes.le).obj hi)
  move e hi hj := by
    refine ⟨(D.perform_over y D.axes le_rfl C.halo_axes.le).map e hi hj, ?_⟩
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id,Category.id_comp]
    rfl
  outside _ h := F.map_isZero (D.perform_out y h)

def within (y : p.Admits Y) (hd : D.Standard)
    {S : Set ℝ} (inf : S.Infinite) (incl : S ⊆ C.model.axes) (cl : C.halo S ⊆ S)
    (live : D.live ⊆ S) (axes : A ⊆ S) {r : ℝ} (h : E.Zoom D A r)
    (F : Log.RawOver (C.inBlockQ S) ⥤ cat) [F.Additive] :
    Venue D E A y ((D.perform_over y live axes cl).within.post F) where
  S := S
  F := F
  inf := inf
  incl := incl
  cl := cl
  live := live
  axes := axes
  std := hd
  z := r
  zoom := h
  tag hi := ⟨(D.perform_over y live axes cl).obj hi,
    F.mapIso ((D.perform_over y live axes cl).enter hi).symm⟩
  move e hi hj := by
    let t := D.perform_over y live axes cl
    refine ⟨t.map e hi hj, ?_⟩
    change F.map (t.within.map e) ≫ F.map (t.enter hj).inv =
      F.map (t.enter hi).inv ≫ F.map (t.lifted e hi hj)
    rw [← F.map_comp,← F.map_comp,t.within_map_eq e hi hj,
      Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  outside i h := F.map_isZero ((D.perform_over y live axes cl).within_zero i h)

variable {X : Raw p.cfg cat} {y : p.Admits Y} (g : Venue D E A y X)
variable {F : Finset ℝ}

include g

lemma here (h : ↑F ⊆ A) : Here C F := (h.trans g.axes).trans g.incl

lemma foot (h : ↑F ⊆ A) : D.foot F ⊆ g.S := Set.union_subset (h.trans g.axes) g.live

lemma halo (h : ↑F ⊆ A) : C.halo (D.foot F) ⊆ g.S :=
  (C.halo_mono (g.foot h)).trans g.cl

lemma widen (h : ↑F ⊆ A) : D.apron F ≤ C.inBlock g.S := C.inBlock_mono (g.foot h)

lemma widenQ (h : ↑F ⊆ A) : D.apronQ F ≤ C.inBlockQ g.S := C.inBlockQ_mono (g.foot h)

lemma widen_hom (h : ↑F ⊆ A) {X Y : QA C} {f : X ⟶ Y}
    (hf : f.over (D.apronQ F)) : f.over (C.inBlockQ g.S) :=
  Backdrop.larger_hom (g.widenQ h) hf

variable {s t : p.cfg.Plays} {a b : PVec p.cfg} {v : p.cfg.V}
    {c d k l k' l' : ℝ}

/-- A retained star. -/
abbrev Has {p : Cfg} (A : Set ℝ) (s : p.Plays) : Prop := ↑s.val.face ⊆ A

omit g in
lemma Has.down (ht : Has A t) (st : s ≤ t) : Has A s :=
  fun _ h => ht (st.1 h)

lemma high_iff (hs : Has A s) :
    (E.rate p).High s c a ↔ (D.rate p).High s c a := by
  rw [Rate.High,Rate.High,g.zoom.ceil hs]

lemma high (hs : Has A s) (ha : (E.rate p).High s c a) :
    (D.rate p).High s c a :=
  (g.high_iff hs).mp ha

lemma top (hs : Has A s) (ha : (E.rate p).High s c a) :
    (D.w Y s c).High (D.pole s.val.root a) :=
  D.wideHigh y (g.high hs ha)

lemma base (hs : Has A s) (ha : (E.rate p).Low s c a) :
    (D.w Y s c).Low (D.pole s.val.root a) := by
  rw [Rate.Low,g.zoom.floor hs] at ha
  exact D.play_low y ha

lemma trip (ht : Has A t) (j : (E.rate p).Trip s t c a d b) :
    (D.rate p).Trip s t c a d b :=
  ⟨j.le, j.cut, g.high (ht.down j.le) j.src, g.high ht j.dst,
    (g.zoom.rate_fee j.le ht) ▸ j.pay⟩

lemma cost (ht : Has A t) (j : (E.rate p).Cost s t v k l k' l') :
    (D.rate p).Cost s t v k l k' l' := by
  have e := g.zoom.rate_fee j.le ht
  exact ⟨j.le,e ▸ j.left,e ▸ j.right⟩

/-- Integral version of `F`. -/
abbrev Fz : Log.RawOver (C.inBlock g.S) ⥤ cat :=
  Log.RawOver.baseChange C.R.W.aAQ (fun _ h => h) ⋙ g.F

@[instance_reducible]
def unpay {x : cat} {X : Log.Raw C.R.A} (e : Tag g.F x ((payQ C).obj X)) : Tag g.Fz x X :=
  ⟨e.over,e.chart⟩

lemma unpay_moves {x y : cat} {X Y : Log.Raw C.R.A}
    {e : Tag g.F x ((payQ C).obj X)} {k : Tag g.F y ((payQ C).obj Y)}
    {f : x ⟶ y} {φ : X ⟶ Y} (h : e.Travels k f ((payQ C).map φ)) :
    (g.unpay e).Travels (g.unpay k) f φ :=
  ⟨h.over,h.comm⟩

lemma outE {s c a} (h : ¬Has A s) : IsZero (X.high s c a) :=
  g.outside (.high s c a) h

lemma outB {s v k l} (h : ¬Has A s) : IsZero (X.band s v k l) :=
  g.outside (.band s v k l) h

lemma out_step {I} (h : ¬Has A s) : IsZero (X.sight.step s I) :=
  g.outside (.eye (.step s I)) h

lemma out_cell {B : Plate} (h : ¬↑B.face ⊆ A) : IsZero (X.sight.cell B) :=
  g.outside (.eye (.cell B)) h

lemma high_out (ha : ¬(E.rate p).High s c a) : IsZero (X.high s c a) := by
  by_cases hs : Has A s
  · exact (g.tag (i := .high s c a) hs).isZero (D.perform_high_zero y
      (fun h => ha ((g.high_iff hs).mpr h.2)))
  · exact g.outE hs

abbrev eye {i : Eye p.cfg} (hi : ↑i.face ⊆ A) :
    Tag g.F (X.sight.obj i) (D.K Y (D.item i)) :=
  g.tag (i := .eye i) hi

abbrev cell {B : Plate} (h : ↑B.face ⊆ A) :
    Tag g.F (X.sight.cell B) (D.cell Y (D.plate B)) :=
  g.eye (i := .cell B) h

abbrev step (hs : Has A s) (I) :
    Tag g.F (X.sight.step s I) (D.step Y (D.star s) (D.slab s.val.root I)) :=
  g.eye (i := .step s I) hs

section
variable (hs : Has A s) (ha : (E.rate p).High s c a)

abbrev hatch : D.eQ Y s c a ≅ (D.perform y).high s c a :=
  D.hatch y (g.here hs) (g.high hs ha)

@[instance_reducible]
def deck : Tag g.F (X.high s c a) (D.eQ Y s c a) :=
  (g.tag (i := .high s c a) hs).gauge (g.hatch hs ha)
    (g.widen_hom hs (D.hatch_over y _ _)) (g.widen_hom hs (D.hatch_inv_over y _ _))

abbrev eTag : Tag g.Fz (X.high s c a) (D.eZ Y s c a) := g.unpay (g.deck hs ha)

private lemma hatchIn :
    (g.deck hs ha).Travels (g.tag (i := .high s c a) hs) (𝟙 _) (g.hatch hs ha).hom :=
  Tag.gaugeHom ..

private lemma hatchOut :
    (g.tag (i := .high s c a) hs).Travels (g.deck hs ha) (𝟙 _) (g.hatch hs ha).inv :=
  Tag.gaugeInv ..
end

section
variable (hs : Has A s) (c : ℝ) (v : p.cfg.V) (k l : ℝ)

abbrev porch : D.bQ Y s c v k l ≅ (D.perform y).band s v k l :=
  D.porch y (g.here hs) c v k l

@[instance_reducible]
def terrace : Tag g.F (X.band s v k l) (D.bQ Y s c v k l) :=
  (g.tag (i := .band s v k l) hs).gauge (g.porch hs c v k l)
    (g.widen_hom hs (D.porch_over y (g.here hs) c v k l))
    (g.widen_hom hs (D.porch_inv_over y (g.here hs) c v k l))

abbrev bTag : Tag g.Fz (X.band s v k l) (D.bZ Y s c v k l) :=
  g.unpay (g.terrace hs c v k l)

private lemma porchIn :
    (g.terrace hs c v k l).Travels (g.tag (i := .band s v k l) hs) (𝟙 _) (g.porch hs c v k l).hom :=
  Tag.gaugeHom ..

private lemma porchOut :
    (g.tag (i := .band s v k l) hs).Travels (g.terrace hs c v k l) (𝟙 _) (g.porch hs c v k l).inv :=
  Tag.gaugeInv ..
end

lemma carryQ (ht : Has A t) (j : (E.rate p).Trip s t c a d b) :
    (g.deck (ht.down j.le) j.src).Travels (g.deck ht j.dst)
      (X.carry j.le c a d b) ((payQ C).map (D.eMap y (g.trip ht j) (g.here ht))) :=
  (g.move (Frame.Edge.carry j.le c a d b) (ht.down j.le) ht).swap
    (g.hatchIn ..) (g.hatchOut ..) (D.carry_perform ..)

lemma carry (ht : Has A t) (j : (E.rate p).Trip s t c a d b) :
    (g.eTag (ht.down j.le) j.src).Travels (g.eTag ht j.dst)
      (X.carry j.le c a d b) (D.eMap y (g.trip ht j) (g.here ht)) :=
  g.unpay_moves (g.carryQ ht j)

lemma scroll (ht : Has A t) (j : (E.rate p).Cost s t v k l k' l')
    (can : s.val.CanSwitch t.val c d) :
    (g.bTag (ht.down j.le) c v k l).Travels (g.bTag ht d v k' l')
      (X.scroll j.le v k l k' l') (D.bMap y (g.cost ht j) (g.here ht) can) :=
  g.unpay_moves <|
    (g.move (Frame.Edge.scroll j.le v k l k' l') (ht.down j.le) ht).swap
      (g.porchIn ..) (g.porchOut ..) (D.scroll_perform ..)

lemma expand (hs : Has A s) (ha : (E.rate p).High s c a) (h : k ≤ -a v) (l) :
    (g.eTag hs ha).Travels (g.bTag hs c v k l)
      (X.expand s c a v k l h) (D.ebMap y (g.high hs ha) h l) :=
  g.unpay_moves <|
    (g.move (Frame.Edge.expand s c a v k l h) hs hs).swap
      (g.hatchIn ..) (g.porchOut ..) (D.expand_perform ..)

lemma see (hs : Has A s) (ha : (E.rate p).High s c a) (I) :
    (g.deck hs ha).Travels (g.step hs I)
      (X.see s c a I)
      (D.see Y (D.star s) (D.slab s.val.root I) (D.cut s.val.root c) (g.top hs ha)) := by
  have h := (g.hatchIn hs ha).comp (g.move (Frame.Edge.see s c a I) hs hs)
  rw [Category.id_comp] at h
  exact h.congr (D.see_perform ..)

open Wide

lemma shift_id (hs : Has A s) (c) : D.shift Y s s c c = 𝟙 _ :=
  Ribbon.res_self (D.play_valid Y (g.here hs) c)

lemma inc (hs : Has A s) (ha : (E.rate p).High s c a) (ab : a ≤ b) :
    (g.eTag hs ha).Travels (g.eTag hs (ha.mono ab))
      (X.carry le_rfl c a c b)
      ((D.w Y s c).inc (g.top hs ha) ((D.pole_le_pole _).mpr ab)) := by
  refine (g.carry hs (ha.inc ab)).congr ?_
  unfold Backdrop.eMap
  rw [Hom.congr_onE (g.shift_id hs c), Hom.onE_id _ _ ((D.pole_le_pole _).mpr ab)]

lemma tr (hs : Has A s) (c v) (hk : k' ≤ k) (hl : l' ≤ l) :
    (g.bTag hs c v k l).Travels (g.bTag hs c v k' l')
      (X.scroll le_rfl v k l k' l')
      (((D.w Y s c).band v.val).tr
        ((D.depth_le_depth _).mpr hk) ((D.depth_le_depth _).mpr hl)) := by
  refine (g.scroll hs (.self hk hl) (Aster.canSwitch_same rfl le_rfl)).congr ?_
  have i : (D.shift Y s s c c).localMap v.val = 𝟙 _ :=
    congrArg (fun f => Hom.localMap f v.val) (g.shift_id hs c)
  unfold Backdrop.bMap
  rw [Band.Hom.congr_app i, Band.Hom.app_id _ ((D.depth_le_depth _).mpr hk) ((D.depth_le_depth _).mpr hl)]

end Venue

end BSD.P4.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
