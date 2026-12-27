module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Receipt

/-!
# Tensor a rational gauge

Here is the price rule for use with a spindle. On the meter disk use the
**literal** format with spectator: all prices spin through. Shelf bands
have knot labels (and linear-exponential spectator size), so the display
morphisms remain ordinary. Section objects need no labels: use band reading
to check that the display morphisms remain ordinary.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 _root_.CategoryTheory CategoryTheory BSD.Bound Log

variable {I J : Type} {C : Context} {u : I → ℝ}

open Counter

abbrev globe (C : Context) {I : Type} (_ : I) := C.model.axes

namespace Spindle

lemma knotCross (p : Spindle C) :
    Cross (C.inBlock p.hub) (C.inBlock p.rim) (C.inBlock C.model.axes) :=
  ⟨C.inBlock_mono p.left.subset,C.inBlock_mono p.right.subset,
   C.R.palette.live.commute (C.model.spread_disjoint p.left.subset p.right.subset p.apart)⟩

abbrev hubs (p : I → Spindle C) (i) := (p i).hub

abbrev Trim (u : I → ℝ) (p : I → Spindle C) := SlimRaw u (fun i => (p i).spectator)

abbrev Thread (p : I → Spindle C) (M N : RawSeq C I) :=
  ∀ i, (p i).Wound (M i) (N i)

namespace Thread

variable {p : I → Spindle C} {M N M' N' : RawSeq C I}
    (x : Thread p M N) (y : Thread p M' N')
    {f : RawArrow M M'} {g : RawArrow N N'}

abbrev Marked := ∀ i, (x i).Marked

def send (f : RawArrow M M') : RawArrow N N' :=
  fun i => (x i).weave (y i) (f i)

lemma spin (h : Warrant u (hubs p) f) (i) : Spin (x i) (y i) (f i) (x.send y f i) :=
  .of_over _ _ (h.over i)

lemma post {x : Thread p M N} {y : Thread p M' N'}
    (m : x.Marked) (m' : y.Marked) (size : SlimRaw u N')
    (h : Stamp u (hubs p) f)
    (e : ∀ i, Spin (x i) (y i) (f i) (g i)) :
    Stamp u (globe C) g :=

  ⟨fun i => (e i).yarn_over,
    Spin.ordinary e m m' (ExpLin.moderate size) h.deal.ordinary,
    Spin.afford e m m' size h.deal.affordable⟩

variable (a : Meter u (hubs p) M) (b : Meter u (hubs p) M')

abbrev card (i) :=
  (p i).knotCross.kron.obj (RawOver.lift (a.disk i) (a.over i))
    (RawOver.lift _ (p i).over)

def tablet : RawSeq C I := fun i => (card a i).raw

lemma slim (s : Trim u p) : SlimRaw u (tablet a) :=
  (ExpLin.mul a.slim s).congr (fun i => by
    change _ = ((Fintype.card ((a.disk i).shape × (p i).spectator.shape) : ℕ) : ℝ)
    rw [Fintype.card_prod, Nat.cast_mul])

def tie : Thread p a.disk (tablet a) :=
  fun i => (p i).ball _ (Knot.tight_ofIso (p i).knotCross (Iso.refl _))
    ((Knot.label_refl ..).over (card a i).raw_over) (a.over i)

lemma label : (tie a).Marked :=
  fun i => by rw [tie]; exact (p i).marked (Knot.label_refl ..)

def put := x.send (tie a) a.put
def run := (tie a).send x a.run

lemma put_spin (i) : Spin (x i) (tie a i) (a.put i) (x.put a i) :=
  x.spin (tie a) a.put_ok _

lemma run_spin (i) : Spin (tie a i) (x i) (a.run i) (x.run a i) :=
  (tie a).spin x a.run_ok _

lemma fare_post (s : Trim u p) (e : ∀ i, Spin (x i) (y i) (f i) (g i))
    (h : a.Fare b f) :
    Stamp u (globe C) (fun i => x.run a i ≫ g i ≫ y.put b i) :=
  post (label _) (label _) (slim _ s) h.stamp
    (fun i => (x.run_spin _ i).comp ((e i).comp (y.put_spin _ i)))

def Ready := Ordinary u (x.put a) ∧ Ordinary u (x.run a)

lemma ready (s : Trim u p) (m : x.Marked)
    (size : Moderate u (fun i => Fintype.card (N i).shape)) :
    x.Ready a :=
  ⟨Spin.ordinary (x.put_spin a) m (label _) (ExpLin.moderate (slim _ s)) a.put_ok.ordinary,
   Spin.ordinary (x.run_spin a) (label _) m size a.run_ok.ordinary⟩

@[reducible] def meter (s : Trim u p) (q : x.Ready a) : Meter u (globe C) N :=
  ⟨_,_,_,fun i => ((x.put_spin _ i).comp (x.run_spin _ i)).eq .id (a.id i),
    fun i => (card a i).raw_over, slim _ s,
    ⟨fun _ => (x.put_spin ..).yarn_over,q.1⟩, ⟨fun _ => (x.run_spin ..).yarn_over,q.2⟩,
    post (label _) (label _) (slim _ s) a.stamp
      (fun i => (x.run_spin _ i).comp (x.put_spin _ i))⟩

variable {x y a b} {s : Trim u p} {q : x.Ready a} {q' : y.Ready b}

lemma fare (e : ∀ i, Spin (x i) (y i) (f i) (g i)) (h : a.Fare b f) :
    (x.meter a s q).Fare (y.meter b s q') g :=
  x.fare_post y a b s e h

lemma seat (e : ∀ i, Spin (x i) (y i) (f i) (g i)) (h : a.HasSeat b f) :
    (x.meter a s q).HasSeat (y.meter b s q') g :=
  let ⟨_,m,w⟩ := h
  let k := y.spin x m.warrant
  ⟨_,fare k m, fun i => ((k i).comp (e i)).eq .id (w i)⟩

lemma ret (e : ∀ i, Spin (x i) (y i) (f i) (g i)) (h : a.HasRetract b f) :
    (x.meter a s q).HasRetract (y.meter b s q') g :=
  let ⟨_,m,w⟩ := h
  let k := y.spin x m.warrant
  ⟨_,fare k m, fun i => ((e i).comp (k i)).eq .id (w i)⟩

lemma idle (m : x.Marked) (size : SlimRaw u N) (h : Idle a) : Idle (x.meter a s q) :=
  ⟨post m (label _) (slim _ s) h.put (x.put_spin a),post (label _) m size h.run (x.run_spin a)⟩

end Thread
end Spindle

open Spindle

structure Decor (C : Context) (u : I → ℝ) (s : I → Set ℝ) (D : I → C.R.Rect)
    (X Y : I → Ribbon) : Prop where
  more (i) : Ribbon.More C (X i) (D i) (Y i)
  axes (i) : (X i).axes C ⊆ s i
  block (i) : C.Block (s i)
  apart (i) : Disjoint (s i) (D i).live
  trim : SlimRaw u (fun i => C.specs.obj (D i))

namespace Decor
variable {s : I → Set ℝ} {D : I → C.R.Rect} {X Y : I → Ribbon}
    (w : Decor C u s D X Y)
include w

lemma tag (z) : Decor C u s D (fun i => (X i).tag z) (fun i => (Y i).tag z) :=
  ⟨fun i => (w.more i).tag z,w.axes,w.block,w.apart,w.trim⟩

lemma prim (P : Primary) : Decor C u s D (coat P X) (coat P Y) :=
  w.tag _

lemma plain : Decor C u s D (undress X) (undress Y) :=
  w.tag _

@[reducible] def spindle (i : I) : Spindle C :=
  ⟨s i, (D i).live,C.specs.obj (D i),w.block i,(w.more i).plain.block,w.apart i,
   (w.more i).plain.valid.over⟩

lemma over (i) : ((X i).wide C).Over (C.inBlock (s i)) :=
  (w.more i).src.wide_over.mono (C.inBlock_mono (w.axes i))

@[reducible] def band (p k l) : Thread w.spindle (bands C X p k l) (bands C Y p k l) :=
  fun i => (w.spindle i).ball _ ((w.more i).tightB ..)
    (((w.more i).overB ..).mono (C.inBlock_mono (w.more i).tgt.subset))
    (((w.over i).band _).B _ _)

lemma mark (p k l) : (w.band p k l).Marked :=
  fun i => (w.spindle i).marked ((w.more i).label ..)

variable {K : ℝ} {p : I → Place ℚ} {k k' l l' : I → ℝ}
  {a : I → Capstone.Pole}

lemma spin_tr (e : k' ≤ k) (g : l' ≤ l) (i) :
    Spin (w.band p k l i) (w.band p k' l' i) (inc e g i) (inc e g i) :=
  .of_ball (((w.over i).band _).tr _ _) ((w.more i).laws.tr ..)

lemma high (h : Fresh C Y u K a) : Fresh C X u K a :=
  ⟨h.small,fun i => (w.more i).high_iff.mp (h.high i),h.width⟩

lemma low (h : Spent C Y u K a) : Spent C X u K a :=
  ⟨h.small,fun i => (w.more i).low_iff.mp (h.low i),h.width⟩

@[reducible] def leaf (h : Fresh C Y u K a) :
    Thread w.spindle (leaves C X a) (leaves C Y a) :=
  fun i => (w.spindle i).ball _ ((w.more i).tightE ((w.high h).high i))
    (((w.more i).overE ((w.high h).high i)).mono (C.inBlock_mono (w.more i).tgt.subset))
    ((w.over i).E ((w.high h).high i))

lemma spin_read (h : Fresh C Y u K a) (p l i) :
    Spin (w.leaf h i) (w.band p _ l i)
      ((w.high h).grab p l i) (h.grab p l i) :=
  .of_ball ((w.over i).read _ _ ((w.high h).high i) le_rfl)
    ((w.more i).laws.read ..)

section

variable (y : Ribbon.Ctrl C u Y)
include y

@[reducible] def bar (S : Shelf C X u K s)
    (mp : Near u p) (mk : ExpLin u k) (ml : ExpLin u l) :=
  (w.band p k l).meter (S.bar mp mk ml) w.trim
    (Thread.ready _ _ w.trim (w.mark _ _ _) (moderate_bands y mp mk ml))

lemma ready (S : Shelf C X u K s) (h : Fresh C Y u K a) :
    (w.leaf h).Ready (S.plinth (w.high h)) := by
  have mp := small u
  obtain ⟨b,r,le⟩ := h.lower y mp
  have mk := h.exp (p:=highPlace)
  have ml := r.exp (p:=highPlace)
  let x := w.leaf h
  let t := w.band highPlace (start highPlace a) (start highPlace b)
  obtain ⟨g,f,id⟩ := S.detect (w.high h) (w.low r) mp le
  have j := w.spin_read h highPlace (start highPlace b)
  have m := t.spin x f.warrant
  exact h.check y r mp le (w.bar y S mp mk ml) (t:=t.send x g)
    (fun i => ((j i).comp (m i)).eq .id (id i))
    (t.fare_post x _ _ w.trim m f)
    (x.fare_post t _ _ w.trim j (S.read _ mp ml))

@[reducible] def shelf (S : Shelf C X u K s) : Shelf C Y u K (globe C) where
  plinth h := (w.leaf h).meter _ w.trim (w.ready y S h)
  bar mp := w.bar y S mp
  tr mp _ _ _ _ mk ml mk' ml' e g :=
    Thread.fare (w.spin_tr e g) (S.tr mp mk ml mk' ml' e g)
  ret mp _ _ _ mk ml mk' e g :=
    Thread.ret (w.spin_tr e le_rfl) (S.ret mp mk ml mk' e g)
  read h _ mp _ ml :=
    Thread.fare (w.spin_read h _ _) (S.read (w.high h) mp ml)
  seat h r _ mp le :=
    Thread.seat (w.spin_read h _ _) (S.seat (w.high h) (w.high r) mp le)
  detect h r _ mp le :=
    Thread.ret (w.spin_read h _ _) (S.detect (w.high h) (w.low r) mp le)

def desk (d : Desk C X u K s)
    (size : ∀ {p}, Near u p → ∀ {k l}, ExpLin u k → ExpLin u l → SlimRaw u (bands C Y p k l)) :
    Desk C Y u K (globe C) :=
  ⟨w.shelf y d.toShelf,fun mp _ _ mk ml => by
    change Idle (w.bar y d.toShelf mp mk ml)
    unfold bar
    exact Thread.idle (w.mark _ _ _) (size mp mk ml) (d.idle mp mk ml)⟩

end

lemma src (i) : (X i).Valid C := (w.more i).src
lemma tgt (i) : (Y i).Valid C := (w.more i).tgt

variable {P : Primary}

lemma spin_color (j : P.obj.ι) (k l i) :
    Spin ((w.prim P).band highPlace k l i) (w.plain.band highPlace k l i)
      (shade w.src k l j i) (shade w.tgt k l j i) :=
  .of_ball (((Ribbon.betaRow_over (w.src i) P 0 j).mono
      (C.inBlock_mono (w.axes i))).app _ _) (((w.more i).betaRow P 0 j).app _ _)

lemma spin_β (h : Fresh C (coat P Y) u K a) (l j i) :
    Spin ((w.prim P).leaf h i) (w.plain.band highPlace _ l i)
      (((w.prim P).high h).β w.src l j i) (h.β w.tgt l j i) := by
  rw [← Fresh.grab_shade,← Fresh.grab_shade]
  exact ((w.prim P).spin_read h highPlace l i).comp (w.spin_color j _ l i)

def cabinet (y : Ribbon.Ctrl C u (coat P Y))
    (d : Cabinet C P w.src u K s)
    (size : ∀ {k l}, ExpLin u k → ExpLin u l → SlimRaw u (bare C Y k l)) :
    Cabinet C P w.tgt u K (globe C) where
  toShelf := (w.prim P).shelf y d.toShelf
  color {k l} mk ml j :=
    Thread.post (p:=(w.prim P).spindle)
      (Thread.label (p:=(w.prim P).spindle) (d.bar (small _) mk ml)) (w.plain.mark highPlace k l) (size mk ml) (d.color mk ml j)
      (fun i => (Thread.run_spin ((w.prim P).band highPlace k l) (d.bar (small _) mk ml) i).comp (w.spin_color j k l i))
  detector {a} h l ml long := by
    obtain ⟨g,q,e⟩ := d.detector ((w.prim P).high h) ml long
    let x := (w.prim P).leaf h
    let z : Thread (w.prim P).spindle _ _ := w.plain.band highPlace (start highPlace a) l
    let E := d.plinth ((w.prim P).high h)
    have post j : Warrant u s (g j) :=
      ((q j).warrant.comp E.run_ok).congr (fun i => by rw [Category.assoc,E.id,Category.comp_id])
    have back j := z.spin x (post j)
    exact ⟨fun j => z.send x (g j),
      fun j => Thread.post (x:=z) (w.plain.mark _ _ _) (Thread.label (p:=(w.prim P).spindle) E)
        (Thread.slim (p:=(w.prim P).spindle) E w.trim) (q j) (fun i => (back j i).comp (x.put_spin E i)),
      fun i => (Spin.sum Finset.univ (fun j => (w.spin_β h l j i).comp (back j i))).eq .id (e i)⟩

end Decor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
