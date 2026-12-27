module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.TameE
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LeanTo


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I : Type} {u : I → ℝ}

structure Shed (C : Context) where
  X : Ribbon
  valid : X.Valid C
  c : ℝ

namespace Shed

variable {M N O : Primary} {f : M.obj ⟶ N.obj} {g : N.obj ⟶ O.obj}

section
variable (D : Shed C)

abbrev axes := D.X.axes C
abbrev block := C.inBlock D.axes
abbrev x (M : Primary) : Ribbon := D.X.prim M D.c
abbrev w (M : Primary) := (D.x M).wide C
abbrev frame (M : Primary) := (D.x M).frame C
abbrev v (M : Primary) : (D.x M).Valid C := D.valid.tag _

abbrev op (f : M.obj ⟶ N.obj) : D.w M ⟶ D.w N :=
  arrow C (D.x M) (D.x N) f.matrix

abbrev fits (f : M.obj ⟶ N.obj) : (D.op f).Fits 1 := primary_arrow_fits D.valid f D.c

abbrev E (f : M.obj ⟶ N.obj) {a} (hm : (D.w M).High a) (hn : (D.w N).High a) :=
  (D.op f).onE hm hn ((D.fits f).refl _)

abbrev band (f : M.obj ⟶ N.obj) (v : Place ℚ) (k l) :=
  ((D.op f).localMap v).app ((D.fits f v).refl k) ((D.fits f v).refl l)

lemma frame_over (M) : (D.frame M).Over D.block := (D.v M).frame_over

lemma op_over (f : M.obj ⟶ N.obj) : (D.op f).Over D.block :=
  primary_arrow_over D.valid f D.c

def ceiling (M N O) := max (D.w M).ceil (max (D.w N).ceil (D.w O).ceil)

structure Admits (M N O : Primary) (a : Pole (Place ℚ)) : Prop where
  m : (D.w M).High a
  n : (D.w N).High a
  o : (D.w O).High a

variable {D} {a : Pole (Place ℚ)}

lemma admits : D.Admits M N O a ↔ D.ceiling M N O ≤ deg a :=
  ⟨fun h => max_le h.m (max_le h.n h.o),
    fun h => ⟨le_of_max_le_left h, le_of_max_le_left (le_of_max_le_right h),
      le_of_max_le_right (le_of_max_le_right h)⟩⟩

abbrev Split (D : Shed C) (f : M.obj ⟶ N.obj) (g : N.obj ⟶ O.obj) (h : D.Admits M N O a) :=
  Splitting (D.E f h.m h.n) (D.E g h.n h.o)

abbrev Seq (D : Shed C) (f : M.obj ⟶ N.obj) (g : N.obj ⟶ O.obj) :=
  ESES (D.op f) (D.op g)

def Localized (s : D.Seq f g) : Prop :=
  ∀ a (h : s.ceil ≤ deg a), (s.split (a := a) h).Over D.block

variable (D) (f g) in
def atAll (split : ∀ a (h : D.Admits M N O a), D.Split f g h) : D.Seq f g where
  first := D.fits f
  second := D.fits g
  ceil := D.ceiling M N O
  x := le_max_left ..
  y := le_max_of_le_right (le_max_left ..)
  z := le_max_of_le_right (le_max_right ..)
  split h := split _ (admits.mpr h)

abbrev bandSplit (s : D.Seq f g) (v k l) :
    Splitting (D.band f v k l) (D.band g v k l) :=
  s.band (D.frame M) (D.frame N) (D.frame O) v k l

abbrev full (s : D.Seq f g) (h : D.Admits M N O a) : D.Split f g h :=
  s.full (D.frame M) (D.frame N) (D.frame O) h.m h.n h.o

namespace Localized

variable {s : D.Seq f g}

lemma tame (hs : Localized s) :
    ESES.Tame (Log.Raw.supportSys D.block) Place.sizeR (fun _ : Unit => 0) (fun _ => s) :=
  fun _ _ _ _ => ⟨.const .., fun _ h => .of_over fun i => hs _ (h i)⟩

lemma band (hs : Localized s) (v k l) : (bandSplit s v k l).Over D.block := by
  have z := hs.tame.band (D.frame_over _).tame (D.frame_over _).tame
    (D.frame_over _).tame (D.op_over g).tame
    (v := fun _ => v) (.const ..) (.const _ k) (.const _ l)
  exact ⟨z.r (),z.s ()⟩

lemma full_over (hs : Localized s) (h : D.Admits M N O a) : (full s h).Over D.block := by
  have z := hs.tame.full (D.frame_over _).tame (D.frame_over _).tame
    (D.frame_over _).tame (D.op_over f).tame (D.op_over g).tame
    (.const _ _ a) (fun _ => h.m) (fun _ => h.n) (fun _ => h.o)
  exact ⟨z.r (),z.s ()⟩

end Localized
end

variable {D : I → Shed C} {s : ∀ i, (D i).Seq f g}

structure Easy (u : I → ℝ) (D : I → Shed C) : Prop where
  ctrl : Ctrl C u (fun i => (D i).X)
  c : Lin u (fun i => (D i).c)

namespace Easy
variable (hd : Easy u D)
include hd

lemma x (M : Primary) : Ctrl C u (fun i => (D i).x M) :=
  hd.ctrl.prim M hd.c

lemma reindex {K : Type} {w : K → ℝ} (r : K → I) (hr : Lin w (fun i => u (r i))) :
    Easy w (fun i => D (r i)) :=
  ⟨hd.ctrl.reindex r hr, (hd.c.comp r).mono hr⟩

lemma frame (M) : Frame.Tame C.tame Place.sizeR u (fun i => (D i).frame M) :=
  (hd.x M).frame_tame

lemma op (f : M.obj ⟶ N.obj) :
    MapTame C.tame Place.sizeR u (fun i => (D i).op f) :=
  hd.ctrl.primary_arrow_tame f hd.c

lemma ceiling (M N O) : ExpLin u (fun i => (D i).ceiling M N O) :=
  (hd.x M).ceil.max ((hd.x N).ceil.max (hd.x O).ceil)

lemma band (hs : ESES.Tame C.tame Place.sizeR u s)
    {v : I → Place ℚ} {k l} (mv : Moderate u (fun i => (v i).sizeR))
    (mk : Moderate u k) (ml : Moderate u l) :
    Splitting.Tame C.tame u (fun i => bandSplit (s i) (v i) (k i) (l i)) :=
  hs.band (hd.frame M) (hd.frame N) (hd.frame O) (hd.op g) mv mk ml

lemma full_tame (hs : ESES.Tame C.tame Place.sizeR u s)
    {a} (ha : SmallPole Place.sizeR u a) (h : ∀ i, (D i).Admits M N O (a i)) :
    Splitting.Tame C.tame u (fun i => full (s i) (h i)) :=
  hs.full (hd.frame M) (hd.frame N) (hd.frame O) (hd.op f) (hd.op g) ha _ _ _

lemma tame (t : ∀ {K : Type} {w : K → ℝ} (r : K → I), Easy w (fun i => D (r i)) →
      ESES.Test C.tame Place.sizeR w (fun i => s (r i))) :
    ESES.Tame C.tame Place.sizeR u s := by
  intro K w r p
  obtain ⟨_,pr,lr,l⟩ := ((boost_poly w).and ((boost_lin w).and p.boost)).exists
  have e := t r (hd.reindex r l)
  refine ⟨e.ceil.mono pr, fun ma h => ?_⟩
  have k := e.split (ma.mono lr.poly) h
  exact ⟨k.r.mono pr,k.s.mono pr⟩

end Easy

lemma Easy.const (D : Shed C) (u : I → ℝ) : Easy u (fun _ => D) :=
  ⟨.const u D.valid, .const ..⟩
end Shed
end BSD.P4.Ribbon


namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I : Type} {u : I → ℝ}

variable {M N O : Primary} {f : M.obj ⟶ N.obj} {g : N.obj ⟶ O.obj}

namespace Shed

open Log

section
variable {R : Type*} [Ring R] {S T U : Subring R}
  {x y z x' y' z' b : Raw R}
  {i : x ⟶ y} {p : y ⟶ z} {i' : x' ⟶ y'} {p' : y' ⟶ z'}
  {kx : Knot x b x'} {ky : Knot y b y'} {kz : Knot z b z'}

/-- Exterior splitting. -/
def exterior
    (hx : kx.Tight) (hy : ky.Tight) (hz : kz.Tight)
    (hc : Cross S T U) (hb : b.over T)
    (hi : i.over S) (hp : p.over S)
    (ei : kx.map ky i (𝟙 _) = i')
    (ep : ky.map kz p (𝟙 _) = p')
    (t : Splitting i p) (ot : t.Over S) : Splitting i' p' where
  r := ky.map kx t.r (𝟙 _)
  s := kz.map ky t.s (𝟙 _)
  zero := by rw [← ei, ← ep, hy.map_comp' _ _ hc hb hi hb.id, t.zero, Knot.map_zero₁]
  i_r := by rw [← ei, hy.map_comp' _ _ hc hb hi hb.id, t.i_r, Category.id_comp, hx.map_id]
  s_p := by rw [← ep, hy.map_comp' _ _ hc hb ot.s hb.id, t.s_p, Category.id_comp, hz.map_id]

  total := by
    rw [← ei, ← ep, hx.map_comp' _ _ hc hb ot.r hb.id, hz.map_comp' _ _ hc hb hp hb.id,
      ← Knot.map_add₁, t.total, Category.id_comp, hy.map_id]

end

section
variable (D : Shed C) (h : Coeff.Designated f g)

/-- Exactness at common highs and bounded-arity splittings. -/
def rough (D : Shed C) (h : Coeff.Designated f g) {a} (k : D.Admits M N O a) :
    D.Split f g k :=
  Vane.split h ⟨D.X,D.c,a,D.valid,k.m,k.n,k.o⟩

lemma rough_over {a} (k : D.Admits M N O a) :
    (D.rough h k).Over D.block :=
  Vane.over h _

abbrev crop : Shed C where
  X := D.X.crop C D.X.star.face
  valid := D.valid.crop _
  c := D.c

abbrev more : More C D.crop.X (D.X.fringe C D.X.star.face) D.X :=
  D.valid.more le_rfl

abbrev knot (M : Primary) (a) :=
  (D.crop.x M).peelE C (D.X.fringe C D.X.star.face) (D.x M) a

variable {D}

lemma Admits.crop {a} (k : D.Admits M N O a) : D.crop.Admits M N O a :=
  ⟨(D.more.prim ..).high_iff.mp k.m,(D.more.prim ..).high_iff.mp k.n,
    (D.more.prim ..).high_iff.mp k.o⟩

lemma knot_tight {a} (m : (D.crop.w M).High a) : (D.knot M a).Tight :=
  (D.more.prim ..).tightE m
lemma knot_over {a} (m : (D.crop.w M).High a) : (D.knot M a).Over D.block :=
  (D.more.prim ..).overE m

lemma knot_vertical (f : M.obj ⟶ N.obj) {a}
    (m : (D.crop.w M).High a) (n : (D.crop.w N).High a) :
    (D.knot M a).map (D.knot N a) (D.crop.E f m n) (𝟙 _) =
      D.E f ((D.more.prim ..).high m) ((D.more.prim ..).high n) :=
  (D.more.primary_arrow f D.c).onE _ _ _

def patio (D : Shed C) (h : Coeff.Designated f g) {a} (k : D.Admits M N O a) :
    D.Split f g k :=
  exterior (knot_tight k.crop.m) (knot_tight k.crop.n) (knot_tight k.crop.o)
    D.more.cross D.more.over_specs
    ((D.crop.op_over f).onE _ _ _) ((D.crop.op_over g).onE _ _ _)
    (knot_vertical f _ _) (knot_vertical g _ _)
    (D.crop.rough h k.crop) (D.crop.rough_over h k.crop)

lemma patio_over {a} (k : D.Admits M N O a) : (D.patio h k).Over D.block :=
  have j := (D.crop.rough_over h k.crop).mono (C.inBlock_mono D.more.left)
  have i := D.more.over_specs.id
  ⟨(knot_over k.crop.n).map (knot_over k.crop.m) j.r
      (fun _ _ => C.inBlock_mono D.more.right (i _ _)),
    (knot_over k.crop.o).map (knot_over k.crop.n) j.s
      (fun _ _ => C.inBlock_mono D.more.right (i _ _))⟩

def flat (D : Shed C) (h : Coeff.Designated f g) : D.Seq f g :=
  D.atAll f g (fun _ => D.patio h)

lemma flat_localized : Localized (D.flat h) :=
  fun _ k => patio_over h (admits.mpr k)

end

variable {D : I → Shed C} (h : Coeff.Designated f g)

namespace Easy
variable (hd : Easy u D)
include hd

lemma rough (small : Compact C (fun i => (D i).X)) {a}
    (ha : SmallPole Place.sizeR u a) (k : ∀ i, (D i).Admits M N O (a i)) :
    Splitting.Tame C.tame u (fun i => (D i).rough h (k i)) := by
  obtain ⟨_,p,t,l⟩ := ((boost_poly u).and (ha.boost.and (boost_lin u))).exists
  have z := Vane.tame h (D := fun i => ⟨(D i).X,(D i).c,a i,(D i).valid,
    (k i).m,(k i).n,(k i).o⟩) ⟨hd.ctrl.mono l, hd.c.mono l, t, small⟩
  exact ⟨z.r.mono p,z.s.mono p⟩

lemma crop : Easy u (fun i => (D i).crop) :=
  ⟨hd.ctrl.crop _,hd.c⟩

lemma knot {a} (ha : SmallPole Place.sizeR u a)
    (m : ∀ i, ((D i).crop.w M).High (a i)) :
    Knot.Tame C.R.plot (.basic u) (fun i => (D i).knot M (a i)) :=
  (hd.x M).peelE (fun i => (D i).more.prim ..) ha m

lemma patio (empty : ∀ i, (D i).X.leaves = ∅) {a}
    (ha : SmallPole Place.sizeR u a) (k : ∀ i, (D i).Admits M N O (a i)) :
    Splitting.Tame C.tame u (fun i => (D i).patio h (k i)) := by
  have sm : Compact C (fun i => (D i).crop.X) := by
    refine ⟨1,fun i => ?_⟩
    have e := ((axes_crop _ C le_rfl).subset.trans Set.inter_subset_right).trans
      (face_singleton_of_leaves (empty i))
    simpa using Set.encard_le_encard e
  have t := hd.crop.rough h sm ha (fun i => (k i).crop)
  have n := hd.knot ha (fun i => (k i).crop.n)
  have g' := (hd.ctrl.good_specs (fun i => (D i).more)).id
  exact ⟨n.goodMap (hd.knot ha (fun i => (k i).crop.m)) t.r g',
    (hd.knot ha (fun i => (k i).crop.o)).goodMap n t.s g'⟩

lemma flat (empty : ∀ i, (D i).X.leaves = ∅) :
    ESES.Tame C.tame Place.sizeR u (fun i => (D i).flat h) :=
  hd.tame fun _ e =>
    ⟨(e.ceiling M N O).moderate,
      fun ha k => e.patio h (fun _ => empty _) ha (fun i => admits.mpr (k i))⟩

end Easy
end Shed
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
