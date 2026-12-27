module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Tincture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Vitrine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Fuze

/-!
# Perfect rails from shelves

Take a width reserve suitable on both sides. Taking it positive
also at least all high/low thresholds allows using degree alone
to decide freshness. Thus we really get gauges all the way across,
independently of the poles at the other openings.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 OpenPort Invariant Wide _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log Panel Counter

variable {I J : Type} {C : Context} {u : I → ℝ}
    {d : I → Port} {r : Lin u (reach d)}
    {X : I → Braid C} {K : ℝ} {H : Cut u}
    {v : (sea d r).Channel} {x : Caps (sea d r)}
    {k j k' j' : Cut u}


/-! Rational endpoint respellings. -/
section
variable {Y : I → Ribbon} {s : I → Set ℝ}
  (m : Shelf C Y u K s) {a b : I → Capstone.Pole} (h : Fresh C Y u K a)
  {p : I → Place ℚ} (mp : Near u p) {l z : I → ℝ}

@[reducible] def listen (ha : ∀ i, ((Y i).wide C).High (a i))
    (e : l ≤ start p a) (z : I → ℝ) :
    RawArrow (leaves C Y a) (bands C Y p l z) :=
  fun i => (silk C).map (((Y i).wide C).read (p i) (z i) (ha i) (e i))

lemma Shelf.rides (e : l = start p a) (ml mz) :
    (m.plinth h).Fare (m.bar mp ml mz) (listen h.high e.le z) := by
  cases e
  exact m.read h mp mz

lemma Shelf.seat' (hb : Fresh C Y u K b)
    (bump : ∀ i, Bump (p i) (b i) (a i))
    (e : l = start p a) (f : z = start p b) (ml mz) :
    (m.plinth h).HasSeat (m.bar mp ml mz) (listen h.high e.le z) := by
  cases e; cases f
  exact m.seat h hb mp bump

lemma Shelf.detect' (hb : Spent C Y u K b)
    (bump : ∀ i, Bump (p i) (b i) (a i))
    (e : l = start p a) (f : z = start p b) (ml mz) :
    (m.plinth h).HasRetract (m.bar mp ml mz) (listen h.high e.le z) := by
  cases e; cases f
  exact m.detect h hb mp bump

lemma Cabinet.scout {P : Primary} {hx : ∀ i, (Y i).Valid C} (n : Cabinet C P hx u K s)
    (h : Fresh C (coat P Y) u K a)
    (e : l = start highPlace a) (mz : ExpLin u z)
    (long : ∀ i, 2*girth C (a i) ≤ z i - l i) :
    ∃ g : P.obj.ι → RawArrow (Counter.bare C Y l z) (leaves C (coat P Y) a),
      (∀ j, Stamp u s (fun i => g j i ≫ (n.plinth h).put i)) ∧
      ∀ i, ∑ j, (listen h.high e.le z i ≫ shade hx _ _ j i) ≫ g j i = 𝟙 _ := by
  cases e
  simpa only [← h.grab_shade] using n.detector h mz long

end

/-! Degree thresholds. -/

abbrev fibers (X : I → Braid C) (i) := (X i).X

/-- Reserve above all degree thresholds in use. -/
structure Roomy (K : ℝ) (X : I → Braid C) (H : I → ℤ) : Prop where
  top (i) : (fibers X i).ceil C ≤ H i
  bot (i) : -(H i : ℝ) ≤ (fibers X i).floor C
  girth (i) : K + |C.R.b| ≤ H i
  pos : 0 ≤ K

namespace Roomy
variable (w : Roomy K X H) {a : I → Capstone.Pole}
include w

lemma fresh (e : PoleCtrl u a) (h : ∀ i, (H i : ℝ) ≤ deg (a i)) :
    Fresh C (fibers X) u K a :=
  ⟨e,fun i => (w.top i).trans (h i),fun i => by
    unfold Transfer.girth
    linarith [h i,w.girth i,neg_le_abs (C.R.b)]⟩


lemma spent (e : PoleCtrl u a) (h : ∀ i, deg (a i) ≤ -(H i : ℝ)) :
    Spent C (fibers X) u K a :=
  ⟨e,fun i => (h i).trans (w.bot i),fun i => by
    unfold Transfer.girth
    linarith [h i,w.girth i,le_abs_self (C.R.b)]⟩

lemma tall (t : Tall H x) : Fresh C (fibers X) u K x.pole :=
  w.fresh x.bound t

lemma signal (e : Signal H x k j) (i) :
    2 * Transfer.girth C (x.pole i) ≤ (j i : ℝ) - k i := by
  unfold Transfer.girth
  linarith [e i,w.girth i,w.pos,le_abs_self C.R.b]

end Roomy

abbrev Cut.reals (k : Cut u) (i) := (k i : ℝ)
lemma Cut.reals_le (e : k ≤ j) : k.reals ≤ j.reals := fun i => Int.cast_le.mpr (e i)

abbrev atSea (v : (sea d r).Channel) (i) := (v i).val

lemma lowering (e : k ≤ j) (hk : ∀ i, (k i : ℝ) = -x.pole i (v i)) :
    ∃ b : I → Capstone.Pole, PoleCtrl u b ∧ (∀ i, Bump (atSea v i) (b i) (x.pole i)) ∧
      j.reals = start (atSea v) b ∧ ∀ i, deg (b i) = x.degree i + k i - j i := by
  refine ⟨_,PoleCtrl.update x.bound ((sea d r).place v) j.bound.neg,?_,?_,?_⟩
  · exact fun i => Bump.of_update (neg_le.mp (by rw [← hk]; exact Int.cast_le.mpr (e i)))
  · funext i; simp [Cut.reals,start,atSea, update_self_apply]
  · intro i; rw [deg_update,hk]; unfold Caps.degree; ring

namespace Firm
variable (f : Firm d X)

lemma inc (v : (sea d r).Channel) (e : k' ≤ k) (g : j' ≤ j) :
    Indigo (Counter.inc (C:=C) (X:=fibers X) (p:=atSea v)
      (Cut.reals_le e) (Cut.reals_le g)) ((f.sonar r).tr v e g) :=
  ⟨rfl,rfl,fun _ => .rfl⟩

lemma listens (h : (f.sonar r).High x)
    (hk : k.reals ≤ start (atSea v) x.pole) (j : Cut u) :
    Indigo (listen (C:=C) (Y:=fibers X) h hk j.reals) ((f.sonar r).read v j h hk) :=
  ⟨rfl,rfl,fun _ => .rfl⟩

variable (w : Roomy K X H)
  (m : Shelf C (fibers X) u K (skyAll C))
  (r)

/-- Perfect rail at this reserve. -/
@[reducible] def track : Rail (f.sonar r) H where
  high t := (w.tall t).high
  col t := (m.plinth (w.tall t)).casing rfl
  bar v k j := (m.bar ((sea d r).place v) k.bound j.bound).casing rfl
  perfect _ _ _ := Meter.perfect ..
  tr v _ _ _ _ e g := by
    exact Meter.fare (m.tr ..) (f.inc v e g)
  ret v _ _ _ e g := by
    exact Meter.retract (m.ret _ _ _ _ (Cut.reals_le e) (Cut.reals_le g))
      (f.inc v e le_rfl)
  read t v k hk j := by
    exact Meter.fare (m.rides (w.tall t) ((sea d r).place v) (funext hk) k.bound j.bound)
      (f.listens ..)
  seat t v k hk j e := by
    obtain ⟨_,b,h,jb,deg⟩ := lowering e.1 hk
    exact Meter.seat (m.seat' (w.tall t) ((sea d r).place v)
      (w.fresh b (fun i => by rw [deg]; exact e.2 i)) h (funext hk) jb k.bound j.bound)
      (f.listens ..)
  detect t v k hk j e := by
    obtain ⟨_,b,h,jb,deg⟩ := lowering e.1 hk
    exact Meter.detect (m.detect' (w.tall t) ((sea d r).place v)
      (w.spent b (fun i => by rw [deg]; exact e.2 i)) h (funext hk) jb k.bound j.bound)
      (f.listens ..)

lemma track_full : (f.track r w m).Full :=
  fun _ => Meter.perfect ..

end Firm

abbrev weave (X : I → Braid C) (P : Primary) (i) := (X i).prim P
abbrev plainX (X : I → Braid C) (i) := (X i).bare

namespace Firm
variable (f : Firm d X) (r) {P : Primary}
  (w : Roomy K (weave X P) H) (z : Roomy K (plainX X) H)
  (m : Cabinet C P f.valid u K (skyAll C))
  (n : Desk C (undress (fibers X)) u K (skyAll C))

lemma paint (b : P.obj.ι) (k j : Cut u) :
    Indigo (shade f.valid k.reals j.reals b) ((f.glass r P).color b k j) :=
  ⟨rfl,rfl,fun i => heq_of_eq (f.color r P b k j i)⟩

@[reducible] def mount : Mount (f.glass r P) H where
  prim := (f.prim P).track r w m.toShelf
  raw := f.bare.track r z n.toShelf
  mundane _ _ _ := Meter.mundane _ _ (n.idle ..)
  color k j b := Meter.fare_out (m.color k.bound j.bound b) (f.paint r b k j)
  decode {x} t j e := by
    have hk : (-x.a).reals = start highPlace x.pole := funext x.arch_neg
    obtain ⟨_,p,h⟩ := m.scout (w.tall t) hk j.bound (w.signal e)
    exact Meter.decode rfl _ p h (fun b =>
      ((f.prim P).listens (x:=x) (v:=(sea d r).arch) (k:= -x.a) (w.tall t).high hk.le j).comp (f.paint r b _ j))

end Firm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
