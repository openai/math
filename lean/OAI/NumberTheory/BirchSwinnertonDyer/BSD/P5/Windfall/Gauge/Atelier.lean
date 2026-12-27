module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Meter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TreeWireSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

/-!
# The atelier

We fix a controlled family of unary ribbons with a low primary, log cutoff zero,
and enough support room. Instantiate the setup for insertion. The target
Width fee is constant.

Use caps/durations of exponential-linear control, bundled here as in P4.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 P4 Transfer Transfer.Counter Capture

structure Atelier (C : Context) where
  P : Primary
  low : P.Low
  I : Type
  live : Nonempty I
  u : I → ℝ
  X : I → Ribbon
  ctrl : Ribbon.Ctrl C u X
  solo : ∀ i, Solo C (X i)
  s : I → Set ℝ
  arcade : ∀ i, Arcade C (X i) (s i)

namespace Atelier
variable {C : Context} (t : Atelier C)

abbrev b := Budget.quick t.u
abbrev Y := coat t.P t.X

lemma lin : Lin t.b.loose.u t.u := by
  rw [t.b.loose_u]
  exact Budget.quick_speed t.u

abbrev F : Scene C where
  α := t.I
  b := t.b.loose
  light := t.b.loose_light
  P := t.P
  X := t.X
  ctrl := t.ctrl.mono t.lin
  solo := t.solo
  support := fun i => C.model.spread (t.s i)
  pool i := C.model.pool_subset_spread (t.arcade i).root

abbrev W := t.F.W
abbrev D := t.W.Depth
abbrev V := t.W.Plc
abbrev A := t.W.Cap
abbrev K := fee C t.P

lemma room (i) : Roomy C (t.W.B i) 5 := by
  refine ⟨t.W.allows i, ?_⟩
  obtain ⟨f,h⟩ := (t.arcade i).spares
  let g k : C.model.axes := ⟨f k, (t.arcade i).subset (h k).1⟩
  exact ⟨⟨g,fun _ _ e => f.injective (congrArg Subtype.val e)⟩,fun k =>
    ⟨fun ⟨_,e⟩ => (h k).2 e, C.model.pool_subset_spread (h k).1⟩⟩

lemma shelfSpace (i) : (t.W.B i).s ⊆ C.model.spread (t.s i) := Set.Subset.rfl

lemma bill : Bill C t.P t.b t.W.B () 0 :=
  ⟨⟨t.low,t.W.allows,.const _ 0⟩, fun i => (t.room i).of_le (by decide)⟩

abbrev w (a : t.A) : t.D := (t.F.d a).width ()
abbrev base : t.D := Ctrl.const _ C.R.b

lemma width (a) : t.w a = t.base + a.deg := by
  rw [w,t.F.d_eq,Twist.width_unary_eq,Plane.pole,map_add,Ctrl.mass_uniform]
  exact congrArg (· + _) (Ctrl.ext (funext fun _ => C.R.mass_ref))

lemma width_apply (a i) : t.w a i = girth C (a i) := by
  rw [t.width]; rfl

lemma rent (i) : t.bill.rent i = t.K := by
  simp [Draft.rent]

abbrev top : t.D := t.F.wire.ceil ⊔ (t.bill.rent - t.base)

abbrev Full (a : t.A) := t.top ≤ a.deg

lemma full_iff (a) : t.Full a ↔ t.F.high a ∧ t.bill.rent ≤ t.w a := by
  rw [Full,top,sup_le_iff,sub_le_iff_le_add',width]

namespace Full
variable {t} {a c : t.A}
lemma high (h : t.Full a) : t.F.high a := ((t.full_iff _).mp h).1
lemma each (h : t.Full a) : ∀ i, (t.F.wide i).High (a i) := (t.F.H a).mp (high h)
lemma width (h : t.Full a) : t.bill.rent ≤ t.w a := ((t.full_iff _).mp h).2
lemma climb (h : t.Full a) (le : a ≤ c) : t.Full c := le_trans h (Ctrl.deg_mono le)
end Full

abbrev newCap {a} (h : Wide.PoleCtrl t.u a) : t.A := ⟨a,h.mono t.lin⟩
abbrev newPlace {v} (h : Near t.u v) : t.V := ⟨v,h.mono t.lin⟩
abbrev newDepth {l} (h : ExpLin t.u l) : t.D := ⟨l,h.mono t.lin⟩

lemma full_newCap {a} (h : Fresh C t.Y t.u t.K a) : t.Full (t.newCap h.small) :=
  (t.full_iff _).mpr ⟨(t.F.H _).mpr h.high, fun i => by rw [t.width_apply,t.rent]; exact h.width i⟩

lemma low_newCap {a} (h : Spent C t.Y t.u t.K a) :
    t.w (t.newCap h.small) ≤ -t.bill.rent :=
  fun i => by rw [Ctrl.neg_apply,t.width_apply,t.rent]; exact h.width i

variable (v : t.V) {a c : t.A} {k l : t.D}

abbrev rest (a : t.A) (k l : t.D) : t.A := v.set a (-(k ⊔ l))

lemma lower (e : v.get a = -k) :
    t.F.d a - (t.F.z v (l-k)).val = t.F.d (t.rest v a k l) := by
  have g : t.rest v a k l = a - v.single ((l-k) ⊔ 0) := by
    rw [rest,v.set_eq,e,neg_sub_neg,← neg_sub,sup_sub,sub_self,sup_comm 0,v.single_neg,
      ← sub_eq_add_neg]
  rw [g,t.F.d_eq,t.F.d_eq]
  change Twist.unary () (t.F.pole a) - Twist.unary () _ = _
  simp [Plane.pole,add_sub_assoc]

abbrev topAt (a : t.A) : t.D := -v.get a

lemma rest_bump (h : v.Bump c a) :
    t.rest v a (t.topAt v a) (t.topAt v c) = c := by
  rw [rest,sup_eq_right.mpr (neg_le_neg h.get),neg_neg,h.back]

/-- A lane of synchronously full caps up through depth d. -/
abbrev lane (d k : t.D) : t.A :=
  v.set (v.high (-d) t.top) (-k)

variable {d : t.D}

lemma get (d k) : v.get (t.lane v d k) = -k := v.get_set ..

lemma step (d) (h : k ≤ l) : v.Bump (t.lane v d l) (t.lane v d k) :=
  .sets v _ (neg_le_neg h)

lemma ample (h : k ≤ d) : t.Full (t.lane v d k) := by
  have e : t.lane v d d = v.high (-d) t.top := by
    simpa only [lane,v.get_high] using v.set_get (v.high (-d) t.top)
  have f : t.Full (t.lane v d d) := e.symm ▸ v.high_high (-d) t.top
  exact f.climb (t.step v d h).le

lemma left (hk : k ≤ d) (hl : l ≤ d) :
    t.Full (t.rest v (t.lane v d k) k l) := by
  rw [rest,lane,v.set_set]
  exact t.ample v (sup_le hk hl)

abbrev E (a : t.A) : RawSeq C t.I := leaves C t.Y a
abbrev B (k l : t.D) : RawSeq C t.I := bands C t.Y v k l

abbrev inc (ha : t.Full a) (le : a ≤ c) : RawArrow (t.E a) (t.E c) :=
  fun i => (silk C).map ((t.F.wide i).inc (ha.each i) (le i))

abbrev read (ha : t.Full a) (e : v.get a = -k) (l) : RawArrow (t.E a) (t.B v k l) :=
  fun i => (silk C).map ((t.F.wide i).read _ _ (ha.each i) (t.F.hedge v e i))

variable {k' l' : t.D}

abbrev tr (hk : k' ≤ k) (hl : l' ≤ l) : RawArrow (t.B v k l) (t.B v k' l') :=
  Counter.inc hk hl

lemma natural (ha : t.Full a) (hc : t.Full c)
    (e : v.get a = -k) (f : v.get c = -k') (le : a ≤ c)
    (hk : k' ≤ k) (hl : l' ≤ l) (i) :
    t.read v ha e l i ≫ t.tr v hk hl i = t.inc ha le i ≫ t.read v hc f l' i := by
  rw [tr, Counter.inc, inc, read, read, ← Functor.map_comp, ← Functor.map_comp,
    Wide.Data.read_tr, Wide.Data.inc_read]

end Atelier
end BSD.P5.Windfall.Gauge
end

/-!
# Meter infrastructure for band operators

Specify instruments metering sections and all bands. Require fares
for read and cap increase and their splittings. The prices on band
transitions (including retractions) follow by lifting up to a common
lane of large caps.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 P4 Transfer Transfer.Counter Capture

namespace Atelier
variable {C : Context} (t : Atelier C)

/-- Priced instruments, in terms of modeled readings and cap increases. -/
structure Loom where
  page {a} : t.Full a → Meter t.u t.s (t.E a)
  band (v k l) : Meter t.u t.s (t.B v k l)
  inc {a c} (ha : t.Full a) (hc : t.Full c) (le : a ≤ c) :
    (page ha).Fare (page hc) (t.inc ha le)
  incRet {a c} (ha : t.Full a) (hc : t.Full c) (le : a ≤ c) :
    (page ha).HasRetract (page hc) (t.inc ha le)
  read {a} (ha : t.Full a) (v : t.V) {k} (l) (e : v.get a = -k) :
    (page ha).Fare (band v k l) (t.read v ha e l)
  readSeat {a} (ha : t.Full a) (v : t.V) {k} (l) (e : v.get a = -k)
    (h : t.Full (t.rest v a k l)) :
    (page ha).HasSeat (band v k l) (t.read v ha e l)
  readRet {a} (ha : t.Full a) (v : t.V) {k} (l) (e : v.get a = -k)
    (h : t.w (t.rest v a k l) ≤ -t.bill.rent) :
    (page ha).HasRetract (band v k l) (t.read v ha e l)

variable (v : t.V) {a c : t.A} {k l : t.D}

lemma decap (a) : v.get a = -t.topAt v a := (neg_neg _).symm

lemma exactOf (ha : t.Full a) (hc : t.Full c) (h : v.Bump a c)
    (e : v.get c = -k) (f : v.get a = -l) (i) :
    Wide.SES (t.inc ha h.le i) (t.read v hc e l i) := by
  obtain rfl : k = -v.get c := neg_eq_iff_eq_neg.mp e.symm
  obtain rfl : l = -v.get a := neg_eq_iff_eq_neg.mp f.symm
  obtain ⟨g⟩ := (Ribbon.isSplit (t.Y i) C).bump (ha.each i) (h i)
  exact Wide.Splits.ses ⟨g.map (silk C)⟩

lemma inc_inc {d} (ha : t.Full a) (hc : t.Full c) (ac : a ≤ c) (cd : c ≤ d) (i) :
    t.inc ha ac i ≫ t.inc hc cd i = t.inc ha (ac.trans cd) i := by
  rw [inc,inc,inc, ← Functor.map_comp, Wide.Data.inc_inc]

namespace Loom
variable {t} (L : t.Loom) {k' l' : t.D}

lemma tr (hk : k' ≤ k) (hl : l' ≤ l) :
    (L.band v k l).Fare (L.band v k' l') (t.tr v hk hl) := by
  let d := k ⊔ l
  have h := t.ample v (show k ≤ d from le_sup_left)
  have h' := t.ample v (show k' ≤ d from hk.trans le_sup_left)
  have e := t.get v d k
  have f := t.get v d k'
  have le := (t.step v d hk).le
  obtain ⟨s,ps,eq⟩ := L.readSeat h v l e (t.left v le_sup_left le_sup_right)
  refine (ps.comp ((L.inc h h' le).comp (L.read h' v l' f))).congr fun i => ?_
  rw [← natural t v h h' e f le hk hl, ← Category.assoc, eq i, Category.id_comp]

private lemma chase {D : Type*} [Category* D] [Preadditive D] {A B B' X X' : D}
    {i : A ⟶ B} {p : B ⟶ X} {i' : A ⟶ B'} {p' : B' ⟶ X'}
    {f : B ⟶ B'} {g : X ⟶ X'} {r : B' ⟶ B} {s : X' ⟶ B'}
    (h : Wide.SES i p) (h' : Wide.SES i' p')
    (inc : i ≫ f = i') (sq : p ≫ g = f ≫ p') (hs : s ≫ p' = 𝟙 _) (hr : f ≫ r = 𝟙 _) :
    g ≫ s ≫ r ≫ p = 𝟙 _ := by
  obtain ⟨z,hz⟩ := h'.cokernel (r ≫ p) (by rw [← inc,Category.assoc,
    ← Category.assoc f, hr,Category.id_comp,h.zero])
  have := h.epi
  rw [← hz, ← Category.assoc s, hs, Category.id_comp, ← cancel_epi p,
      ← Category.assoc,sq, Category.assoc,hz,← Category.assoc f,hr,
      Category.id_comp,Category.comp_id]

lemma trRet (hk : k' ≤ k) (hl : k ≤ l) :
    (L.band v k l).HasRetract (L.band v k' l) (t.tr v hk le_rfl) := by
  have low := t.ample v (le_refl l)
  have h := t.ample v hl
  have h' := t.ample v (hk.trans hl)
  have eq := t.get v l l
  have e := t.get v l k
  have f := t.get v l k'
  have le := (t.step v l hk).le
  obtain ⟨s,ps,es⟩ := L.readSeat h' v l f (t.left v (hk.trans hl) le_rfl)
  obtain ⟨r,pr,er⟩ := L.incRet h h' le
  exact ⟨_, ps.comp (pr.comp (L.read h v l e)), fun i =>
    chase (t.exactOf v low h (t.step v l hl) e eq i)
      (t.exactOf v low h' (t.step v l (hk.trans hl)) f eq i)
      (t.inc_inc low h _ le i) (t.natural v h h' e f le hk le_rfl i)
      (es i) (er i)⟩

@[instance_reducible] def shelf : Shelf C t.Y t.u t.K t.s where
  plinth h := without_expected_type L.page (t.full_newCap h)
  bar p _ _ k l := without_expected_type L.band (t.newPlace p) (t.newDepth k) (t.newDepth l)
  tr p _ _ _ _ k l k' l' e g := without_expected_type L.tr (t.newPlace p)
    (k := t.newDepth k) (l := t.newDepth l) (k' := t.newDepth k') (l' := t.newDepth l') e g
  ret p _ _ _ k l k' e g := without_expected_type L.trRet (t.newPlace p)
    (k := t.newDepth k) (l := t.newDepth l) (k' := t.newDepth k') e g
  read h _ p _ l := without_expected_type L.read (t.full_newCap h) (t.newPlace p) (t.newDepth l) (t.decap ..)
  seat h r _ p bump := without_expected_type L.readSeat (t.full_newCap h) (t.newPlace p)
    (t.topAt (t.newPlace p) (t.newCap r.small)) (t.decap ..)
    (by rw [t.rest_bump (t.newPlace p)
      (a := t.newCap h.small) (c := t.newCap r.small) bump]; exact t.full_newCap r)
  detect h r _ p bump := without_expected_type L.readRet (t.full_newCap h) (t.newPlace p)
    (t.topAt (t.newPlace p) (t.newCap r.small)) (t.decap ..)
    (by rw [t.rest_bump (t.newPlace p)
      (a := t.newCap h.small) (c := t.newCap r.small) bump]; exact t.low_newCap r)

end Loom

/-! ## Betti -/

abbrev north : t.V := t.W.north
abbrev front (a : t.A) : t.D := t.topAt t.north a
abbrev Plain (k l : t.D) : RawSeq C t.I := bare C t.X k l

abbrev dye (k l) (j : t.P.obj.ι) : RawArrow (t.B t.north k l) (t.Plain k l) :=
  shade t.ctrl.valid k l j

abbrev β (h : t.Full a) (l) (j : t.P.obj.ι) : RawArrow (t.E a) (t.Plain (t.front a) l) :=
  fun i => (silk C).map (Capstone.read (t.ctrl.valid i) (h.each i) (l i) j)

lemma read_dye (h : t.Full a) (l j i) :
    t.read t.north h (t.decap ..) l i ≫ t.dye (t.front a) l j i = t.β h l j i :=
  ((silk C).map_comp _ _).symm

namespace Loom
variable {t}

/-- Direct Betti price statements. -/
structure Bright (L : t.Loom) : Prop where
  color {a : t.A} (h : t.Full a) (l : t.D) (j : t.P.obj.ι) :
    Stamp t.u t.s (fun i => (L.page h).run i ≫ t.β h l j i)
  detector {a : t.A} (h : t.Full a) (l : t.D) (long : t.w a + t.w a ≤ l - t.front a) :
    ∃ g : t.P.obj.ι → RawArrow (t.Plain (t.front a) l) (t.E a),
      (∀ j, Stamp t.u t.s (fun i => g j i ≫ (L.page h).put i)) ∧
      ∀ i, ∑ j, t.β h l j i ≫ g j i = 𝟙 _

namespace Bright
variable {L : t.Loom} (b : L.Bright)
include b

lemma band_aux (ha : t.Full a) (e : t.north.get a = -k)
    (hr : t.Full (t.rest t.north a k l)) (j) :
    Stamp t.u t.s (fun i => (L.band t.north k l).run i ≫ t.dye k l j i) := by
  obtain rfl : k = t.front a := neg_eq_iff_eq_neg.mp e.symm
  obtain ⟨g,pg,eg⟩ := L.readSeat ha t.north l e hr
  refine (pg.stamp.comp (b.color ha l j)).congr fun i => ?_
  rw [Category.assoc,Category.assoc,Meter.id_assoc,← t.read_dye,
    ← Category.assoc (g i),eg i,Category.id_comp]

lemma band (k l : t.D) (j) :
    Stamp t.u t.s (fun i => (L.band t.north k l).run i ≫ t.dye k l j i) :=
  b.band_aux (t.ample t.north (le_sup_left (b := l))) (t.get ..)
    (t.left t.north le_sup_left le_sup_right) j

lemma cabinet :
    Nonempty (Cabinet C t.P t.ctrl.valid t.u t.K t.s) :=
  ⟨⟨L.shelf,
    fun mk ml j => without_expected_type b.band (t.newDepth mk) (t.newDepth ml) j,
    fun h _ ml long => without_expected_type b.detector (t.full_newCap h) (t.newDepth ml)
      (fun i => by rw [Ctrl.add_apply,t.width_apply, ← two_mul]; exact long i)⟩⟩

end Bright
end Loom
end Atelier
end BSD.P5.Windfall.Gauge

end
end OAI.NumberTheory.BirchSwinnertonDyer
