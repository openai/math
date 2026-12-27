module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Combine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Roof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Exhibit.Packet


/-!
## Firing a beacon

A beacon suffices for entrywise seal mobility of ink, via high roofs.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits Rect Canvas Exhibit SharedCat
open scoped Entries

variable {d J : Type} [Fintype d] [LinearOrder d]

namespace Cast

section

variable {C : Context} {z : Plot C d J} {P : Pen z}

abbrev Box (z : Plot C d J) := J → Log.RawOver z.R

abbrev sound (a : Box z) : Samples J z.M :=
  fun j => z.listen.obj (a j)

abbrev record {a b : Box z} (f : a ⟶ b) : sound a ⟶ sound b :=
  fun j => z.listen.map (f j)

abbrev voice (a : Box z) : Sheets C J :=
  fun j => (a j).raw

variable {a b c : Box z} {f : a ⟶ b}

omit [Fintype d] [LinearOrder d] in
lemma silent (h : ∀ j, (f j).raw = 0) : record f = 0 := by
  funext j
  exact (congrArg z.listen.map (Log.Proj.Hom.raw_ext (h j)) : record f j = z.listen.map 0).trans
    (Functor.map_zero _ _ _)

omit [Fintype d] [LinearOrder d] in
lemma quiet (h : ∀ j, IsZero ((a j).raw)) : IsZero (sound a) := by
  rw [IsZero.iff_id_eq_zero]
  exact (funext fun j => (z.listen.map_id (a j)).symm).trans (silent (f := 𝟙 a)
    (fun j => (h j).eq_of_src _ _))

omit [Fintype d] [LinearOrder d] in
lemma sound_comp (f : a ⟶ b) (g : b ⟶ c) :
    record (f ≫ g) = record f ≫ record g :=
  funext fun _ => Functor.map_comp ..

structure Slot (a : Box z) (X : Sheets C J) where
  u : ∀ j, X j ≅ voice a j
  admits : z.Admits u

variable {X Y : Sheets C J}

abbrev raise (s : Slot a X) (x : Touch P X) : Seal P.G (sound a) :=
  (x.via s.admits).wax

lemma cast_ok {x : Touch P X} {y : Touch P Y} {g : X ⟶ Y}
    (s : Slot a X) (t : Slot b Y) (f : a ⟶ b) (h : x.OK y g)
    (w : ∀ j, (s.u j).hom ≫ (f j).raw = g j ≫ (t.u j).hom) :
    (raise s x).OK (raise t y) (record f) := by
  suffices (x.via s.admits).OK (y.via t.admits) (fun j => (f j).raw) from this.wax
  exact ((x.via_inv s.admits).comp (h.comp (y.via_hom t.admits))).of_eq
    (fun j => show (s.u j).inv ≫ g j ≫ _ = _ from by rw [← w, Iso.inv_hom_id_assoc])

end

end Cast

variable {B : Basin} {b : B.toContext.AxisRegion} {p : Site} {M : Type}
    {W : Swatch p M} {e : Exhibit B b.axes d J}
    {P : Pen e.z}

namespace Beacon

open Cast

variable (W e)

abbrev full (j) := (e.D j).ink (e.std j) W

abbrev on (e : Exhibit B b.axes d J) :=
  onAxes (p := p.cfg) (M := M) e.focus

abbrev fits' (j) : (full W e j).OverOn (on e) e.z.R :=
  (W.palette B).over (e.std j) (fits e j)

abbrev cut (j) := (fits' W e j).within

abbrev box (i : Ink p.cfg M) : Box e.z := fun j => (cut W e j).obj i

abbrev edge {i i'} (f : i ⟶ i') : box W e i ⟶ box W e i' :=
  fun j => (cut W e j).map f

abbrev board := report (fun j => (printAt (W.palette B) e j).ink)

omit [LinearOrder d] in
lemma ready : Ready (board W e) (bill B p) e.focus :=
  ready_report (fun j => (W.palette B).panel_ready (e.std j) (fits e j)
    ⟨_, (e.r j).pos, fun _ h => e.factor j h⟩)

abbrev gate {i} (h : on e i) (j) :
    (full W e j).obj i ≅ (box W e i j).raw :=
  (Log.RawOver.forget _).mapIso ((fits' W e j).enter h)

omit [LinearOrder d] in
@[reassoc] lemma gate_nat {i i'} (h : on e i) (k : on e i')
    (f : i ⟶ i') (j) :
    (gate W e h j).hom ≫ (edge W e f j).raw =
      (full W e j).map f ≫ (gate W e k j).hom :=
  congrArg Log.Proj.Hom.raw ((fits' W e j).enter_nat f h k).symm

omit [LinearOrder d] in
lemma outside {i} (h : ¬ on e i) : IsZero ((board W e).obj i) :=
  quiet (a := box W e i) (fun _ => View.shutter_closed _ _ h)

omit [LinearOrder d] in
lemma mute {i i'} (f : i ⟶ i') (h : ∀ j, (full W e j).map f = 0) :
    (board W e).map f = 0 := by
  apply silent (f := edge W e f)
  intro j
  change View.ajar _ _ ≫ (full W e j).map f ≫ _ = _
  rw [h, zero_comp, comp_zero]

abbrev use {i} (h : on e i) :
    Slot (box W e i) (fun j => (full W e j).obj i) where
  u := gate W e h
  admits := ⟨fun j => ((fits' W e j).enter h).hom.raw_over,
    fun j => ((fits' W e j).enter h).inv.raw_over⟩

abbrev after {i} (h : on e i) {X : Sheets B.toContext J}
    {u : ∀ j, X j ≅ (full W e j).obj i} (hu : e.z.Admits u) :
    Slot (box W e i) X where
  u j := (u j) ≪≫ gate W e h j
  admits := ⟨fun j => (hu.1 j).comp ((use W e h).admits.1 j),
    fun j => ((use W e h).admits.2 j).comp (hu.2 j)⟩

variable {s t : p.cfg.Plays} {c k : ℝ} {a u : PVec p.cfg}

omit [LinearOrder d] in
lemma outer (hs : e.Has s) (j) :
    (e.D j).apronQ s.val.face ≤ e.z.R :=
  B.toContext.inBlockQ_mono
    ((Set.union_subset (hs.trans e.focus_s) (fits e j).live).trans (B.toContext.subset_halo _))

abbrev bright (hue : Color M) (hs : e.Has s) (ha : (bill B p).High s c a) :
    Slot (box W e (.hue hue (.high s c a))) (e.sec (W.letter hue) s c a) :=
  after W e (i := .hue hue (.high s c a)) hs
    (u := fun j => (e.D j).hatch (W.admits hue) (e.here hs) (e.high j hs ha))
    ⟨fun j => Log.Proj.Hom.overMono (outer e hs j)
        ((e.D j).hatch_over (W.admits hue) (e.here hs) (e.high j hs ha)),
     fun j => Log.Proj.Hom.overMono (outer e hs j)
        ((e.D j).hatch_inv_over (W.admits hue) (e.here hs) (e.high j hs ha))⟩

abbrev window (hue : Color M) (hs : e.Has s) (c v l) :
    Slot (box W e (.hue hue (.band s v 0 l))) (e.band (W.letter hue) s c v 0 l) :=
  after W e (i := .hue hue (.band s v 0 l)) hs
    (u := fun j => (e.D j).porch (W.admits hue) (e.here hs) c v 0 l)
    ⟨fun j => Log.Proj.Hom.overMono (outer e hs j)
      ((e.D j).porch_over (W.admits hue) (e.here hs) c v 0 l),
     fun j => Log.Proj.Hom.overMono (outer e hs j)
      ((e.D j).porch_inv_over (W.admits hue) (e.here hs) c v 0 l)⟩

variable {W e} (L : Beacon W e P) (hue : Color M)

omit [LinearOrder d] in
lemma high_or (s c a) :
    (e.Has s ∧ (bill B p).High s c a) ∨
      IsZero (((board W e).pigment hue).high s c a) := by
  by_cases hs : e.Has s
  · by_cases ha : (bill B p).High s c a
    · exact .inl ⟨hs, ha⟩
    exact .inr ((ready W e).stable hue |>.high_out ha)
  exact .inr (outside W e (i := .hue hue (.high s c a)) hs)

open scoped Classical

def high (s c a) : Seal P.G (((board W e).pigment hue).high s c a) :=
  if h : e.Has s ∧ (bill B p).High s c a then
    Cast.raise (bright W e hue h.1 h.2) (L.light (W.admits hue) h.1 h.2)
  else
    .blank P.mirror ((high_or hue s c a).resolve_left h)

lemma lit (hs : e.Has s) (ha : (bill B p).High s c a) :
    L.high hue s c a =
      Cast.raise (bright W e hue hs ha) (L.light (W.admits hue) hs ha) :=
  dite_eq_left ⟨hs, ha⟩

lemma carry (st : s ≤ t) (c a k u) :
    (L.high hue s c a).OK (L.high hue t k u)
      (((board W e).pigment hue).carry st c a k u) := by
  have := P.mirror.add
  by_cases ht : e.Has t
  swap
  · exact Seal.haze P.mirror (.inr (outside W e (i := .hue hue (.high t k u)) ht)) _
  let f := Ink.Edge.pigment hue (Frame.Edge.carry st c a k u)
  by_cases q : (bill B p).Trip s t c a k u
  swap
  · refine (Seal.zero ..).of_eq (mute W e f (fun j => ?_)).symm
    exact (e.D j).carry_zero (W.admits hue) st (fun v => q (e.trip' j ht v))
  rw [L.lit hue (e.also st ht) q.src, L.lit hue ht q.dst]
  refine cast_ok _ _ (edge W e f) (L.ride (W.admits hue) ht q) (fun j => ?_)
  simp only [Iso.trans_hom, Category.assoc]
  rw [gate_nat]
  · exact (e.D j).carry_perform_assoc (W.admits hue) (e.trip j ht q)
      (e.here (e.also st ht)) (e.here ht) _

lemma seedStep (I : Slab) (hi : I.lo < I.hi) (hc : I.hi ≤ c)
    (ha : (bill B p).High s c a) :
    ∃ y, (L.high hue s c a).OK y (((board W e).pigment hue).see s c a I) := by
  let i := Ink.hue hue (.eye (.step s I))
  by_cases hs : e.Has s
  swap
  · have z := outside W e (i := i) hs
    exact ⟨.blank P.mirror z, Seal.haze P.mirror (.inr z) _⟩
  obtain ⟨t, ht⟩ := L.step (W.admits hue) hs ha I hi hc
  rw [L.lit hue hs ha]
  let f := Ink.Edge.pigment hue (Frame.Edge.see s c a I)
  refine ⟨_, cast_ok _ (use W e (i := i) hs) (edge W e f) ht (fun j => ?_)⟩
  simp only [Iso.trans_hom, Category.assoc]
  rw [gate_nat]
  exact (e.D j).see_perform_assoc (W.admits hue) (e.here hs) (e.high j hs ha) I _

lemma seedCell {A : Plate} (live : A.Live) (th : Rect.Thick p.cfg.height s A)
    (ha : (bill B p).High s (A.slab s.val.root).hi a) :
    ∃ y, (L.high hue s _ a).OK y
      (((board W e).pigment hue).see s (A.slab s.val.root).hi a _ ≫
        ((board W e).pigment hue).sight.showCell th) := by
  let i := Ink.hue (p := p.cfg) hue (.eye (.cell A))
  have eq : e.Has s ↔ on e i := by
    change (↑s.val.face ⊆ e.focus) ↔ (↑A.face ⊆ e.focus)
    rw [th.face]
  by_cases hs : e.Has s
  swap
  · have z := outside W e (i := i) (eq.not.mp hs)
    exact ⟨.blank P.mirror z, Seal.haze P.mirror (.inr z) _⟩
  obtain ⟨t, ht⟩ := L.cell (W.admits hue) hs live th ha
  rw [L.lit hue hs ha]
  let I := A.slab s.val.root
  let f := Ink.Edge.pigment hue (Frame.Edge.see s I.hi a I)
  let g := Ink.Edge.pigment hue (Frame.Edge.eyeEdge (.showCell th))
  refine ⟨_, (cast_ok _ (use W e (eq.mp hs)) (edge W e f ≫ edge W e g)
    ht (fun j => ?_)).of_eq (sound_comp _ _)⟩
  change _ ≫ (edge W e f j).raw ≫ (edge W e g j).raw = _
  simp only [Iso.trans_hom, Category.assoc]
  rw [gate_nat_assoc, gate_nat]
  · exact (e.D j).see_perform_assoc (W.admits hue) (e.here hs) (e.high j hs ha) I _
  · exact hs

def roof : Roof P.G ((board W e).pigment hue) (bill B p) where
  mirror := P.mirror
  law := ((ready W e).stable hue).toFrameLaw
  rep _ := report_rep _ _
  outside {s t} st {v k l k' l'} h := by
    by_cases ht : e.Has t
    · let f := Ink.Edge.pigment hue (.scroll st v k l k' l')
      exact mute W e f (fun j => (e.D j).scroll_zero (W.admits hue) st
        (fun q => h (e.cost' j ht q)))
    · exact (outside W e (i := .hue hue (.band t v k' l')) ht).eq_of_tgt _ _
  high := L.high hue
  carry st := L.carry hue st
  seedStep s I hi := by
    filter_upwards [Filter.eventually_ge_atTop I.hi] with c hc
    filter_upwards [(bill B p).eventually_high s c] with _ ha
    exact L.seedStep hue I hi hc ha
  seedCell {A} h _ {s} th := by
    obtain ⟨a, ha⟩ := ((bill B p).eventually_high s (A.slab s.val.root).hi).exists
    exact ⟨a, ha, L.seedCell hue h th ha⟩

lemma markHigh (z : Color M) (f : W.letter hue ⟶ W.letter z)
    (r : Ink.Edge (.hue hue (.high s c a)) (.hue z (.high s c a)))
    (eq : ∀ j, (full W e j).map r =
      ((e.D j).performMap (W.admits hue) (W.admits z) f).app (.high s c a)) :
    (L.high hue s c a).OK (L.high z s c a) ((board W e).map r) := by
  rcases high_or (W := W) (e := e) hue s c a with ⟨hs, ha⟩ | h
  swap
  · exact Seal.haze P.mirror (.inl h) _
  rw [L.lit hue hs ha, L.lit z hs ha]
  refine cast_ok _ _ (edge W e r) (L.coeff (W.admits hue) (W.admits z) f hs ha)
    (fun j => ?_)
  simp only [Iso.trans_hom, Category.assoc]
  rw [gate_nat, eq]
  exact (e.D j).hatch_performMap_assoc (W.admits hue) (W.admits z) f (e.here hs) (e.high j hs ha) _

abbrev base : Seal P.G (board W e).paper :=
  Cast.raise (use W e (i := .base) (by change (↑(∅ : Finset ℝ) : Set ℝ) ⊆ _; simp))
    L.paper

lemma up (x c a) :
    L.base.OK (L.high .unit (p.cfg.single x) c a) ((board W e).up x c a) := by
  rcases high_or (W := W) (e := e) .unit (p.cfg.single x) c a with ⟨hs, ha⟩ | h
  swap
  · exact Seal.haze P.mirror (.inr h) _
  let r := Ink.Edge.up (p := p.cfg) (M := M) x c a
  by_cases hn : 0 ≤ a
  swap
  · have := P.mirror.add
    refine (Seal.zero ..).of_eq (mute W e r (fun j => ?_)).symm
    change (e.D j).shine (e.std j) W _ _ _ = 0
    rw [Backdrop.shine, dite_eq_right (fun g => hn g.2.2)]
  rw [L.lit .unit hs ha]
  refine cast_ok _ _ (edge W e r) (L.white x hs ha hn) (fun j => ?_)
  simp only [Iso.trans_hom]
  erw [gate_nat]
  exact (e.D j).shine_eq_assoc (e.std j) W (e.here hs) (e.high j hs ha) hn _

include L
lemma reach (s : p.cfg.Plays) (c v) {l} (h : 0 < l) :
    ∃ a : PVec p.cfg, 0 ≤ a ∧ (bill B p).High s c a ∧
      ∃ k : 0 = -a v, Epi (((board W e).pigment hue).expand s c a v 0 l k.le) := by
  let := P.mirror.add
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨b, hb, g⟩ := ((L.roof hue).law.wide s c).raise
    ((0 : PVec p.cfg).update v (-l)) w
  change (bill B p).High s c b at hb
  let a := b.update v 0
  have el : l = -b v := by rw [← g.away (Ne.symm hw)]; simp
  have ek : 0 = -a v := by simp [a, Wide.update_self_apply]
  have d : Wide.Bump v b a := .update (by linarith)
  refine ⟨a, fun i => ?_, hb.mono d.le, ek, ?_⟩
  · by_cases q : i = v
    · simp [q, a, Wide.update_self_apply]
    exact le_trans (Wide.update_of_ne _ _ q).symm.le ((g.le.trans d.le) i)
  · convert (((ready W e).stable hue).expand_ses hb d).epi

lemma stroke (m x v l) :
    L.base.OK ((L.roof (.extension m)).cutout.band _ _ _ _)
      ((board W e).stroke m x v l) := by
  let s := p.cfg.single x
  let c := Color.extension m
  by_cases hs : e.Has s
  swap
  · exact Seal.haze P.mirror (.inr (outside W e (i := .hue c (.band s v 0 l)) hs)) _
  rcases le_or_gt l 0 with h | h
  · exact Seal.haze P.mirror (.inr ((L.roof c).law.band_empty s v h)) _
  obtain ⟨a, nn, ha, hv, epi⟩ := L.reach c s 0 v h
  obtain ⟨t, col, ex⟩ := L.color x hs m v l h ha nn hv
  let w := Cast.raise (window W e c hs 0 v l) t
  have high : (L.high c s 0 a).OK w (((board W e).pigment c).expand s 0 a v 0 l hv.le) := by
    rw [L.lit c hs ha]
    refine cast_ok _ _ (edge W e (.pigment c (.expand s 0 a v 0 l hv.le)))
      ex (fun j => ?_)
    simp only [Iso.trans_hom, Category.assoc]
    rw [gate_nat]
    exact (e.D j).expand_perform_assoc (W.admits c) (e.here hs) (e.high j hs ha) hv.le l _
  refine Seal.OK.change ?_ (high.share P.mirror epi ((L.roof c).cutout.expand ..))
  refine cast_ok _ _ (edge W e (.stroke m x v l)) col (fun j => ?_)
  simp only [Iso.trans_hom]
  erw [gate_nat]
  exact (e.D j).wash_eq_assoc (e.std j) W m (e.here hs) 0 v l _

def outline : Outline P.G (board W e) (bill B p) where
  rule := (ready W e).rule
  pigment h := (L.roof h).cutout
  paper := L.base
  inMark m :=
    (L.roof .main).paints (L.roof (.extension m)) _ (fun _ _ _ =>
      L.markHigh .main (.extension m) (W.mark m).ι (.inMark m _) (fun _ => rfl))
  outMark m :=
    (L.roof (.extension m)).paints (L.roof .unit) _ (fun _ _ _ =>
      L.markHigh (.extension m) .unit (W.mark m).π (.outMark m _) (fun _ => rfl))
  up := L.up
  stroke := L.stroke

end Beacon

theorem aboard (W : Swatch p M) (B : Basin)
    (h : ∀ {d J : Type} [Fintype d] [LinearOrder d] {Ω} (e : Exhibit B Ω d J)
      (P : Pen e.z), Ω.Infinite → Nonempty (Beacon W e P)) :
    Aboard (W.palette B) :=
  fun {_ _} _ _ {b} e P =>
    (Classical.choice (h e P b.inf)).outline.lifts

end BSD.P4.Motion

end

/-! ## Full Beacon -/

namespace BSD.P4.Motion
open _root_.CategoryTheory CategoryTheory Limits Canvas Rect P3.Vol Exhibit

variable {p : Site} {M : Type} (W : Swatch p M) (B : Basin)

@[expose] public noncomputable def fire {d J : Type} [Fintype d] [LinearOrder d]
    {Ω : Set ℝ} (e : Exhibit B Ω d J) (P : Pen e.z) :
    Beacon W e P where
  light y _ _ _ hs ha := e.light P y hs ha
  ride y _ _ _ _ _ _ ht q := e.ok_ride P y ht q
  coeff y z f _ _ _ hs ha := e.ok_coeff P y z f hs ha
  step y _ _ _ hs ha I _ lit := e.ok_step P y hs ha I lit
  cell y _ _ hs _ _ th ha := e.ok_cell P y hs ha th le_rfl
  paper := e.paperTouch P
  white _ hs _ _ ha nn := e.ok_white P W hs ha nn
  color x hs m _ _ hl _ ha nn hv :=
    ok_color P W m hs 0 (fun b => gloss hs _ 0 b P (alone_single x hs))
      ha nn hl hv.le

public lemma afloat : Aboard (W.palette B) :=
  aboard W B fun e P _ => ⟨fire W B e P⟩

end BSD.P4.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
