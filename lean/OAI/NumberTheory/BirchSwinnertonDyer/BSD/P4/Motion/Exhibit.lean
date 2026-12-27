module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Color


/-! ## Exhibit

Families at the finite-support panel, for both mobile and spectator lifts.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open Rect
open P2

structure Hall (C : Context) (s : Set ℝ) (d : Type) where
  axes : s ⊆ C.model.axes
  k : d ↪ ℝ
  live : ∀ i, k i ∈ s

structure Exhibit (B : Basin) (s : Set ℝ) (d J : Type) extends Hall B.toContext s d where
  A : Set d
  r : J → (Panel.desk B.toContext A).Scale
  pos : ∀ j i, 0 < ((r j).base i).width

variable {C : Context} {s : Set ℝ} {d J : Type}

namespace Hall

variable (e : Hall C s d)

abbrev panel : Panel C d where
  B :=
    { k := e.k
      s := C.model.spread (C.halo s)
      mem i := C.model.subset_spread _ (C.subset_halo _ (e.live i)) }
  allowed := ⟨fun i => e.axes (e.live i),
    fun i => C.model.pool_subset_spread (C.subset_halo _ (e.live i))⟩

end Hall

namespace Exhibit

variable {B : Basin} (e : Exhibit B s d J)

abbrev z : Plot B.toContext d J where
  toPanel := e.panel
  A := e.A
  r := e.r

abbrev axesAll := Set.range e.k

abbrev focus := e.k '' e.A

lemma focus_all : e.focus ⊆ e.axesAll := Set.image_subset_range _ _

lemma axes_s : e.axesAll ⊆ s := Set.range_subset_iff.mpr e.live

lemma focus_s : e.focus ⊆ s := e.focus_all.trans e.axes_s

lemma focus_axes : e.focus ⊆ B.model.axes := e.focus_s.trans e.axes

@[simp] lemma k_focus (i) : e.k i ∈ e.focus ↔ i ∈ e.A :=
  by simp [focus]

abbrev base (j : J) : ℝ → Pole :=
  Function.extend e.k (e.r j).base fun _ => B.R.ref

lemma off (j : J) {x} (hx : x ∉ e.axesAll) : e.base j x = B.R.ref :=
  Function.extend_apply' _ _ _ hx

lemma used (j : J) : {x | e.base j x ≠ B.R.ref} ⊆ e.axesAll :=
  fun _ hn => not_imp_comm.mp (e.off j) hn

@[simp] lemma place (j : J) (i) : e.base j (e.k i) = (e.r j).base i :=
  e.k.injective.extend_apply ..

lemma width_pos (j : J) (x) : 0 < (e.base j x).width := by
  by_cases hx : x ∈ e.axesAll
  · obtain ⟨i, rfl⟩ := hx
    rw [place]; exact e.pos j i
  rw [e.off j hx, Backdrop.width_ref]
  exact B.R.b_pos

variable [Finite d]

abbrev box (j : J) : B.R.Rect :=
  ⟨e.base j, (Set.finite_range _).subset (e.used j)⟩

def D (j : J) : Backdrop B.toContext :=
  .standard _ (e.box j) ((e.used j).trans (e.axes_s.trans e.axes)) (e.width_pos j)

lemma std (j : J) : (e.D j).Standard :=
  Backdrop.standard_isStandard _ _ _ _

lemma live_all (j : J) : (e.D j).live ⊆ e.axesAll := e.used j

@[simp] lemma placed (j : J) (i) : (e.D j).base (e.k i) = (e.r j).base i :=
  e.place j i

lemma width (j : J) {x} (hx : x ∈ e.focus) :
    (e.D j).width x = (e.r j).s * b₀ := by
  obtain ⟨i, hi, rfl⟩ := hx
  rw [Backdrop.width, placed, ← B.width]
  exact (e.r j).active i hi

lemma factor (j : J) {x} (hx : x ∈ e.focus) : (e.D j).factor x = (e.r j).s := by
  rw [(e.std j).factor, e.width j hx, mul_div_cancel_right₀ _ b₀_pos.ne']

lemma backdrops {D E : Backdrop C} (h : D.Standard) (k : E.Standard)
    (eq : ∀ x, D.base x = E.base x) :
    D = E := by
  have eL : D.toLens = E.toLens :=
    Lens.ext (fun i => by rw [h.factor, k.factor, Backdrop.width, Backdrop.width, eq])
  exact Backdrop.ext (congrArg Lens.factor eL) (congrArg Lens.cut eL)
    (congrArg Lens.depth eL) (congrArg Lens.wind eL) (Box.ext eq)

lemma nominal (j : J) (h : ∀ i, (e.r j).base i = B.R.ref) : e.D j = .nominal _ := by
  refine backdrops (e.std j) (Backdrop.nominal_standard_basin B) ?_
  intro x
  by_cases hx : x ∈ e.axesAll
  · obtain ⟨i, rfl⟩ := hx
    exact (e.placed ..).trans (h i)
  exact e.off j hx

end Exhibit
end BSD.P4.Motion

end

/-! ## Seals of finite-family arithmetic matrices

Still over the panel ring, recording support. Can therefore work directly
with the global matrices; in proving lift along a pen, we deduce support
rather than needing to carry it around.
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log
open scoped Entries

variable {C : Context} {d J : Type} [Fintype d] [LinearOrder d]
    {z : Plot C d J}

abbrev Sheets (C : Context) (J : Type) := J → Raw C.R.AQ

abbrev Plot.listen (z : Plot C d J) : RawOver z.R ⥤ P2.Obj z.M :=
  RawOver.restrict _ ⋙ Raw.toMatP _ ⋙ P2.reps _

variable (z : Plot C d J)

abbrev Plot.roll (X : Sheets C J) (hx : ∀ j, (X j).over z.R) : Samples J z.M :=
  fun j => z.listen.obj (RawOver.lift _ (hx j))

abbrev Plot.hear {X Y : Sheets C J} (f : X ⟶ Y)
    (hx : ∀ j, (X j).over z.R) (hy : ∀ j, (Y j).over z.R)
    (hf : ∀ j, (f j).over z.R) :
    z.roll X hx ⟶ z.roll Y hy :=
  fun j => z.listen.map (RawOver.liftHom _ (hf j))

variable {z} (p : Pen z)

structure Touch (X : Sheets C J) where
  over : ∀ j, (X j).over z.R
  wax : Seal p.G (z.roll X over)

variable {p} {X Y Z : Sheets C J}

namespace Plot

variable (z)

omit [Fintype d] [LinearOrder d]
def Admits (u : (j : J) → X j ≅ Y j) :=
  (∀ j, (u j).hom.over z.R) ∧ ∀ j, (u j).inv.over z.R

variable (hx : ∀ j, (X j).over z.R) (hy : ∀ j, (Y j).over z.R) (hz : ∀ j, (Z j).over z.R)
    {f : X ⟶ Y} {g : Y ⟶ Z}

lemma hear_comp (hf : ∀ j, (f j).over z.R) (hg : ∀ j, (g j).over z.R) :
    z.hear f hx hy hf ≫ z.hear g hy hz hg =
      z.hear (f ≫ g) hx hz (fun j => (hf j).comp (hg j)) :=
  funext fun _ => (z.listen.map_comp _ _).symm

lemma hear_id :
    z.hear (𝟙 X) hx hx (fun j => (hx j).id) = 𝟙 _ :=
  funext fun _ => z.listen.map_id _

abbrev audible {u : ∀ j, X j ≅ Y j} (h : z.Admits u) : z.roll X hx ≅ z.roll Y hy :=
  Pi.isoMk (fun j => z.listen.mapIso (RawOver.liftIso _ (h.1 j) (h.2 j)))

end Plot

namespace Touch

structure OK (x : Touch p X) (y : Touch p Y) (f : X ⟶ Y) : Prop where
  over : ∀ j, (f j).over z.R
  wax : x.wax.OK y.wax (z.hear f x.over y.over over)

variable {x : Touch p X} {y : Touch p Y} {w : Touch p Z}
    {f : X ⟶ Y} {g : Y ⟶ Z}

lemma id (x : Touch p X) : x.OK x (𝟙 _) :=
  ⟨_, x.wax.id.of_eq (z.hear_id x.over).symm⟩

lemma OK.of_eq (h : x.OK y f) {f'} (e : ∀ j, f j = f' j) : x.OK y f' :=
  funext e ▸ h

lemma OK.comp (h : x.OK y f) (k : y.OK w g) : x.OK w (f ≫ g) :=
  ⟨_, (h.wax.comp k.wax).of_eq (z.hear_comp x.over y.over w.over h.over k.over)⟩

variable {u : ∀ j, X j ≅ Y j}

omit [Fintype d] [LinearOrder d] in
lemma adm_over (h : z.Admits u) (j) : (Y j).over z.R := by
  have k := (h.2 j).comp (h.1 j)
  rw [Iso.inv_hom_id] at k
  exact k

def via (x : Touch p X) (h : z.Admits u) : Touch p Y :=
  ⟨adm_over h, x.wax.via (z.audible _ _ h)⟩

lemma via_hom (x : Touch p X) (h : z.Admits u) :
    x.OK (x.via h) (fun j => (u j).hom) :=
  ⟨h.1, x.wax.via_hom (z.audible _ _ h)⟩

lemma via_inv (x : Touch p X) (h : z.Admits u) :
    (x.via h).OK x (fun j => (u j).inv) :=
  ⟨h.2, x.wax.via_inv (z.audible _ _ h)⟩

lemma zero (x : Touch p X) (y : Touch p Y) : x.OK y 0 := by
  have := p.mirror.add
  exact ⟨fun _ => .zero, (Seal.zero ..).of_eq
    (funext fun _ => z.listen.map_zero _ _).symm⟩

lemma blank (p : Pen z) (e : ∀ j, IsZero (X j)) : Nonempty (Touch p X) := by
  have h (j) : Proj.Hom.over (𝟙 (X j)) z.R := by rw [(e j).eq_of_src (𝟙 _) 0]; exact .zero
  have := p.mirror.add
  open scoped ZeroObject in
  refine ⟨h, 0, (p.G.map_isZero (isZero_zero _)).iso ?_⟩
  rw [IsZero.iff_id_eq_zero, ← z.hear_id]
  funext j
  refine Eq.trans ?_ (z.listen.map_zero _ _)
  exact congrArg z.listen.map (Proj.Hom.raw_ext ((e j).eq_of_src _ _))

end Touch
end BSD.P4.Motion

end

/-!
## Beacon interfaces

Arithmetic inputs to frame mobility. These are just lift problems on
the physical matrices; no canvas quivers yet.
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Rect Canvas

variable {B : Basin} {Ω : Set ℝ} {d J : Type} [Fintype d]
    {p : Site} {M : Type}

namespace Exhibit

abbrev bill (B : Basin) (p : Site) :=
  (Backdrop.nominal B.toContext).rate p

variable (e : Exhibit B Ω d J) (j : J)
    {s t : p.cfg.Plays} {c k : ℝ} {a b : PVec p.cfg}

lemma zoom : (Backdrop.nominal _).Zoom (e.D j) e.focus (e.r j).s :=
  (Backdrop.nominal_standard_basin B).zoom (e.std j) (e.r j).pos
    (fun _ h => (e.factor j h).trans (mul_one _).symm)

abbrev Has (s : p.cfg.Plays) := (s.val.face : Set ℝ) ⊆ e.focus

omit [Fintype d] in
lemma here (hs : e.Has s) : Here B.toContext s.val.face :=
  hs.trans e.focus_axes

omit [Fintype d] in
lemma also (st : s ≤ t) (ht : e.Has t) : e.Has s :=
  fun _ hi => ht (st.1 hi)

lemma high_iff (hs : e.Has s) :
    (bill B p).High s c a ↔ ((e.D j).rate p).High s c a := by
  unfold Rate.High bill
  rw [(e.zoom j).ceil hs c]

lemma high (hs : e.Has s) (ha : (bill B p).High s c a) :
    ((e.D j).rate p).High s c a :=
  (e.high_iff j hs).mp ha

lemma fee_eq (st : s ≤ t) (ht : e.Has t) :
    (bill B p).fee s t = ((e.D j).rate p).fee s t :=
  (e.zoom j).rate_fee st ht

lemma trip (ht : e.Has t) (q : (bill B p).Trip s t c a k b) :
    ((e.D j).rate p).Trip s t c a k b :=
  ⟨q.le, q.cut, e.high j (e.also q.le ht) q.src, e.high j ht q.dst,
    e.fee_eq j q.le ht ▸ q.pay⟩

lemma trip' (ht : e.Has t) (q : ((e.D j).rate p).Trip s t c a k b) :
    (bill B p).Trip s t c a k b :=
  ⟨q.le, q.cut, (e.high_iff j (e.also q.le ht)).mpr q.src, (e.high_iff j ht).mpr q.dst,
    (e.fee_eq j q.le ht).symm ▸ q.pay⟩

lemma cost' (ht : e.Has t) {v k l k' l'} (g : ((e.D j).rate p).Cost s t v k l k' l') :
    (bill B p).Cost s t v k l k' l' :=
  ⟨g.le, (e.fee_eq j g.le ht).symm ▸ g.left, (e.fee_eq j g.le ht).symm ▸ g.right⟩

variable {Y : Primary} (y : p.Admits Y)

abbrev sec (Y : Primary) (s : p.cfg.Plays) (c : ℝ) (a : PVec p.cfg) : Sheets B.toContext J :=
  fun j => (e.D j).eQ Y s c a

abbrev ride (ht : e.Has t) (q : (bill B p).Trip s t c a k b) :
    e.sec Y s c a ⟶ e.sec Y t k b :=
  fun j => (payQ _).map ((e.D j).eMap y (e.trip j ht q) (e.here ht))

abbrev coeff {Z} (z : p.Admits Z) (f : Y ⟶ Z)
    (hs : e.Has s) (ha : (bill B p).High s c a) :
    e.sec Y s c a ⟶ e.sec Z s c a :=
  fun j => (payQ _).map ((e.D j).eArrow y z f (e.here hs) (e.high j hs ha))

abbrev eye (Y : Primary) (i : Eye p.cfg) : Sheets B.toContext J :=
  fun j => (e.D j).K Y ((e.D j).item i)

abbrev glimpse (hs : e.Has s) (ha : (bill B p).High s c a) (I) :
    e.sec Y s c a ⟶ e.eye Y (.step s I) :=
  fun j => (e.D j).see Y _ _ _ ((e.D j).wideHigh y (e.high j hs ha))

abbrev flash (hs : e.Has s) (ha : (bill B p).High s c a)
    {A} (th : Rect.Thick p.cfg.height s A) :
    e.sec Y s c a ⟶ e.eye Y (.cell (p := p.cfg) A) :=
  fun j => e.glimpse y hs ha (A.slab s.val.root) j ≫
    (e.D j).showCell Y ((e.D j).thick (th.weaken y.height_le))

abbrev band (Y : Primary) (s : p.cfg.Plays) (c : ℝ) (v : p.cfg.V) (k l : ℝ) :
    Sheets B.toContext J :=
  fun j => (e.D j).bQ Y s c v k l

abbrev paper : Sheets B.toContext J :=
  fun j => (e.D j).paper (e.std j)

abbrev expand (hs : e.Has s) (ha : (bill B p).High s c a)
    {v k} (h : k ≤ -a v) (l) :
    e.sec Y s c a ⟶ e.band Y s c v k l :=
  fun j => (payQ _).map ((e.D j).ebMap y (e.high j hs ha) h l)

variable (W : Swatch p M)

abbrev white (hs : e.Has s) (ha : (bill B p).High s c a) (hn : 0 ≤ a) :
    e.paper ⟶ e.sec .unit s c a :=
  fun j => ((e.D j).white (e.std j) s c).app
    ((e.D j).wideHigh W.unit (e.high j hs ha))
    ((e.D j).white_bound (e.std j) (e.here hs) c hn)

abbrev color (m) (hs : e.Has s) (c v l) :
    e.paper ⟶ e.band (W.mark m).E s c v 0 l :=
  fun j => ((e.D j).color (e.std j) W m s c v).app
    ((e.D j).color_depth (e.std j) W m (e.here hs) c v) _

end Exhibit

open Exhibit

structure Beacon [LinearOrder d] (W : Swatch p M)
    (e : Exhibit B Ω d J) (P : Pen e.z) where
  light {Y} (y : p.Admits Y) {s c a} (hs : e.Has s) (ha : (bill B p).High s c a) :
    Touch P (e.sec Y s c a)
  ride {Y} (y : p.Admits Y) {s t c a k b} (ht : e.Has t)
      (q : (bill B p).Trip s t c a k b) :
    (light y (e.also q.le ht) q.src).OK (light y ht q.dst) (e.ride y ht q)
  coeff {Y Z} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z)
      {s c a} (hs : e.Has s) (ha : (bill B p).High s c a) :
    (light y hs ha).OK (light z hs ha) (e.coeff y z f hs ha)
  step {Y} (y : p.Admits Y) {s c a} (hs : e.Has s) (ha : (bill B p).High s c a)
      (I : Slab) (live : I.lo < I.hi) (lit : I.hi ≤ c) :
    ∃ t, (light y hs ha).OK t (e.glimpse y hs ha I)
  cell {Y} (y : p.Admits Y) {s a} (hs : e.Has s)
      {A : Plate} (live : A.Live) (th : Rect.Thick p.cfg.height s A)
      (ha : (bill B p).High s (A.slab s.val.root).hi a) :
    ∃ t, (light y hs ha).OK t (e.flash y hs ha th)

  paper : Touch P e.paper
  white (x) (hs : e.Has (p.cfg.single x)) {c a}
      (ha : (bill B p).High (p.cfg.single x) c a) (nn : 0 ≤ a) :
    paper.OK (light W.unit hs ha) (e.white W hs ha nn)
  color (x) (hs : e.Has (p.cfg.single x)) (m v l) (hl : 0 < l)
      {a} (ha : (bill B p).High (p.cfg.single x) 0 a)
      (nn : 0 ≤ a) (hv : 0 = -a v) :
    ∃ t, paper.OK t (e.color W m hs 0 v l) ∧
      (light (W.extra m) hs ha).OK t (e.expand (W.extra m) hs ha hv.le l)

end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
