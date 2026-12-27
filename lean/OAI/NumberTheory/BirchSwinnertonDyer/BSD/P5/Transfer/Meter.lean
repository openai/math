module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Solo

/-!
# Rational gauges for rectangle operations

These are presentations over the rational ring. Compare ordinary gauges via honest
retract displays; the supported entries of **all** display changes (including
retractions themselves) allow spectator tensoring with integral leaf idempotents.
On taking a trivial display (format permitting), one just prices the arrow
itself (archimedean on the projectives, plus entry support).

The unary seam is `Workshop`. The gauge-cost estimates below, like all the
sharp estimates here, are **family** statements. One cabinet works for all band
endpoints and high centers simultaneously (each exponentially-linear declaration
is on whole families), e.g. for several lengths at once with one gauge on sections;
the same band gauge works independently of the other poles. No functoriality of
choices in the family is required.

-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 _root_.CategoryTheory CategoryTheory BSD.Bound Log

variable {I J : Type} {C : Context} {u : I → ℝ}

open Spindle

abbrev RawSeq (C : Context) (I : Type) := I → Raw C.R.A
abbrev RawArrow (M N : RawSeq C I) := ∀ i, Arrow (M i) (N i)

def SlimRaw (u : I → ℝ) (M : RawSeq C I) :=
  ExpLin u (fun i => Fintype.card (M i).shape)

variable {M N L : RawSeq C I} {s : I → Set ℝ}

/-- Ordinary, supports obeyed. -/
structure Warrant (u : I → ℝ) (s : I → Set ℝ) (f : RawArrow M N) : Prop where
  over (i) : (f i).over (circle C (s i))
  ordinary : Ordinary u f

lemma Warrant.comp {f : RawArrow M N} {g : RawArrow N L} (h : Warrant u s f) (k : Warrant u s g) :
    Warrant u s (fun i => f i ≫ g i) :=
  ⟨fun i => (h.over i).comp (k.over i), h.ordinary.comp k.ordinary⟩

lemma Warrant.congr {f g : RawArrow M N} (h : Warrant u s f) (e : ∀ i, f i = g i) :
    Warrant u s g := funext e ▸ h

structure Stamp (u : I → ℝ) (s : I → Set ℝ) (f : RawArrow M N) : Prop where
  over (i) : (f i).over (circle C (s i))
  deal : Deal .subq u f

namespace Stamp
variable {f g : RawArrow M N}

lemma warrant (h : Stamp u s f) : Warrant u s f := ⟨h.over,h.deal.ordinary⟩

lemma comp {g : RawArrow N L} (h : Stamp u s f) (k : Stamp u s g) :
    Stamp u s (fun i => f i ≫ g i) :=
  ⟨fun i => (h.over i).comp (k.over i), h.deal.comp k.deal⟩

lemma id (h : ∀ i, (M i).over (C.inBlock (s i))) :
    Stamp u s (fun i => (𝟙 _ : Arrow (M i) (M i))) :=
  ⟨fun i => (silk_obj (h i) Set.Subset.rfl).id, .id _⟩

lemma congr (h : Stamp u s f) (e : ∀ i, f i = g i) : Stamp u s g := funext e ▸ h

end Stamp

/-- Retract of an integrally supported display disk at ordinary prices.
The disk idempotent forming this retract has SQ cost. -/
structure Meter (u : I → ℝ) (s : I → Set ℝ) (M : RawSeq C I) where
  disk : RawSeq C I
  put : RawArrow M disk
  run : RawArrow disk M
  id (i) : put i ≫ run i = 𝟙 _
  over (i) : (disk i).over (C.inBlock (s i))
  slim : SlimRaw u disk
  put_ok : Warrant u s put
  run_ok : Warrant u s run
  stamp : Stamp u s (fun i => run i ≫ put i)

attribute [reassoc] Meter.id

namespace Meter
variable (x : Meter u s M) (y : Meter u s N) {f : RawArrow M N}

def Fare (f : RawArrow M N) : Prop :=
  Stamp u s (fun i => x.run i ≫ f i ≫ y.put i)

def HasSeat (f : RawArrow M N) : Prop :=
  ∃ g : RawArrow N M, Fare y x g ∧ ∀ i, g i ≫ f i = 𝟙 _

def HasRetract (f : RawArrow M N) : Prop :=
  ∃ g : RawArrow N M, Fare y x g ∧ ∀ i, f i ≫ g i = 𝟙 _

lemma fare_id : Fare x x (fun _ => 𝟙 _) := x.stamp.congr (by intro; rw [Category.id_comp])

@[reducible] def raw (o : ∀ i, (M i).over (C.inBlock (s i))) (slim : SlimRaw u M) : Meter u s M :=
  ⟨M,fun _ => 𝟙 _,fun _ => 𝟙 _,fun _ => Category.id_comp _,o,slim,
    (Stamp.id o).warrant,(Stamp.id o).warrant,(Stamp.id o).comp (Stamp.id o)⟩

variable {x y}

lemma Fare.stamp (h : Fare x y f) : Stamp u s (fun i => x.run i ≫ f i ≫ y.put i) := h

lemma Fare.warrant (h : Fare x y f) : Warrant u s f :=
  (x.put_ok.comp (h.stamp.warrant.comp y.run_ok)).congr (by simp [Meter.id_assoc,Meter.id])

lemma Fare.comp {z : Meter u s L} {g : RawArrow N L} (h : Fare x y f) (j : Fare y z g) :
    Fare x z (fun i => f i ≫ g i) :=
  (h.stamp.comp j.stamp).congr (by simp [Meter.id_assoc])

lemma Fare.congr {g : RawArrow M N} (h : Fare x y f) (e : ∀ i, f i = g i) : Fare x y g :=
  funext e ▸ h

end Meter

open Capstone

def girth (C : Context) (a : Pole) := C.R.b + Wide.deg a

namespace Counter

abbrev Near (u : I → ℝ) (p : I → Place ℚ) :=
  ExpLin u (fun i => (p i).sizeR)

abbrev highPlace {I : Type} (_ : I) := v

lemma small (u : I → ℝ) : Near u highPlace :=
  ExpLin.const _ v.sizeR

abbrev bands (C : Context) (X : I → Ribbon) (p : I → Place ℚ)
    (k l : I → ℝ) (i) :=
  (((X i).wide C).band (p i)).B (k i) (l i)

abbrev leaves (C : Context) (X : I → Ribbon)
    (a : I → Pole) (i) :=
  ((X i).wide C).E (a i)

abbrev start (p : I → Place ℚ) (a : I → Pole) (i) := -a i (p i)

structure Fresh (C : Context) (X : I → Ribbon) (u : I → ℝ) (K : ℝ)
    (a : I → Pole) : Prop where
  small : Wide.PoleCtrl u a
  high (i) : ((X i).wide C).High (a i)
  width (i) : K ≤ girth C (a i)

structure Spent (C : Context) (X : I → Ribbon) (u : I → ℝ) (K : ℝ)
    (a : I → Pole) : Prop where
  small : Wide.PoleCtrl u a
  low (i) : ((X i).wide C).Low (a i)
  width (i) : girth C (a i) ≤ -K

variable {P : Primary} {X : I → Ribbon} {K : ℝ} {a : I → Pole}
  {k l k' l' : I → ℝ} {p : I → Place ℚ}

lemma Fresh.exp (h : Fresh C X u K a) : ExpLin u (start p a) :=
  (h.small.eval _).neg


lemma Spent.exp (h : Spent C X u K a) : ExpLin u (start p a) :=
  (h.small.eval _).neg

@[reducible] def Fresh.grab (h : Fresh C X u K a) (p) (l) :
    RawArrow (leaves C X a) (bands C X p (start p a) l) :=
  fun i => (silk C).map (((X i).wide C).read (p i) (l i) (h.high i) le_rfl)

@[reducible] def inc (e : k' ≤ k) (g : l' ≤ l) :
    RawArrow (bands C X p k l) (bands C X p k' l') :=
  fun i => (silk C).map ((((X i).wide C).band (p i)).tr (e i) (g i))

abbrev coat (P : Primary) (X : I → Ribbon) (i) := (X i).prim P 0
abbrev undress (X : I → Ribbon) (i) := (X i).tag 1

abbrev bare (C : Context) (X : I → Ribbon) :=
  bands C (undress X) highPlace

@[reducible] def shade (hx : ∀ i, (X i).Valid C) (k l) (j : P.obj.ι) :
    RawArrow (bands C (coat P X) highPlace k l) (bare C X k l) :=
  fun i =>
    let fit := Ribbon.betaRow_fits (hx i) P 0 j
    (silk C).map (((X i).betaRow C P 0 j).app (fit.refl _) (fit.refl _))

@[reducible] def Fresh.β (h : Fresh C (coat P X) u K a) (hx : ∀ i, (X i).Valid C) (l)
    (j : P.obj.ι) : RawArrow (leaves C (coat P X) a) (bare C X (start highPlace a) l) :=
  fun i => (silk C).map (read (hx i) (h.high i) (l i) j)

lemma Fresh.grab_shade (h : Fresh C (coat P X) u K a) (hx : ∀ i, (X i).Valid C) (l j i) :
    h.grab highPlace l i ≫ shade hx _ _ j i = h.β hx l j i :=
  ((silk C).map_comp _ _).symm

end Counter

open Counter

/-- Instruments on the high sections of rectangle ribbons and all bands.
`K` is a sufficient width reserve: restriction has a seat when removing the band
leaves a fresh pole; the display on a band is independent of such removals and works
also on band inclusions and projections. Vacant bands present no problem.
-/
structure Shelf (C : Context) (X : I → Ribbon)
    (u : I → ℝ) (K : ℝ) (s : I → Set ℝ) where
  plinth {a} : Fresh C X u K a → Meter u s (leaves C X a)
  bar {p} : Near u p → ∀ {k l}, ExpLin u k → ExpLin u l → Meter u s (bands C X p k l)
  tr {p} (mp : Near u p) {k l k' l'} (mk ml mk' ml') (e : k' ≤ k) (g : l' ≤ l) :
    (bar mp mk ml).Fare (bar mp mk' ml') (Counter.inc e g)
  ret {p} (mp : Near u p) {k l k'} (mk ml mk') (e : k' ≤ k) (g : k ≤ l) :
    (bar mp mk ml).HasRetract (bar mp mk' ml) (Counter.inc e (le_refl l))
  read {a} (h : Fresh C X u K a) {p} (mp : Near u p) {l} (ml) :
    (plinth h).Fare (bar mp h.exp ml) (h.grab p l)
  seat {a b} (h : Fresh C X u K a) (r : Fresh C X u K b)
    {p} (mp : Near u p) (bump : ∀ i, Wide.Bump (p i) (b i) (a i)) :
    (plinth h).HasSeat (bar mp h.exp r.exp) (h.grab p (start p b))
  detect {a b} (h : Fresh C X u K a) (r : Spent C X u K b)
    {p} (mp : Near u p) (bump : ∀ i, Wide.Bump (p i) (b i) (a i)) :
    (plinth h).HasRetract (bar mp h.exp r.exp) (h.grab p (start p b))

/-- The primary shelf: includes the Betti detector (needing length twice the width).
There is no muffling of costs at the scalar band in this estimate.
-/
structure Cabinet (C : Context) (P : Primary) {X : I → Ribbon} (hx : ∀ i, (X i).Valid C)
    (u : I → ℝ) (K : ℝ) (s : I → Set ℝ)
    extends Shelf C (coat P X) u K s where
  color {k l} (mk ml) (j) :
    Stamp u s (fun i => (bar (small _) mk ml).run i ≫ shade hx k l j i)
  detector {a} (h : Fresh C (coat P X) u K a) {l} (ml : ExpLin u l)
    (long : ∀ i, 2 * girth C (a i) ≤ l i - start highPlace a i) :
    ∃ g : P.obj.ι → RawArrow (Counter.bare C X (start highPlace a) l) (leaves C (coat P X) a),
      (∀ j, Stamp u s (fun i => g j i ≫ (plinth h).put i)) ∧
      ∀ i, ∑ j, h.β hx l j i ≫ g j i = 𝟙 _

/-- Support room: the root and five spare model axes, inside the requested support. -/
structure Arcade (C : Context) (X : Ribbon) (s : Set ℝ) : Prop where
  root : X.star.root ∈ s
  spares : ∃ f : Fin 5 ↪ ℝ, ∀ i, f i ∈ s ∧ X.star.root ≠ f i
  subset : s ⊆ C.model.axes

structure Workshop (C : Context) (P : Primary) (K : ℝ) : Prop where
  pos : 1 ≤ K
  makes {I : Type} [Nonempty I] {u} {X : I → Ribbon} {s : I → Set ℝ}
    (c : Ribbon.Ctrl C u X) (f : ∀ i, Capture.Solo C (X i)) (a : ∀ i, Arcade C (X i) (s i)) :
    Nonempty (Cabinet C P c.valid u K s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
