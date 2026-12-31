module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Canvas
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Basic
public import Mathlib.Order.Filter.AtTopBot.Prod

/-!
# Time coordinates on a canvas

A tag ticks according to its wire timeline if line arrows agree
asymptotically. A spell can then be read as a commutative square of
timelines.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)
  {L : Type} (tick : L → L → Type)

structure Track (u : L → K) where
  step {i j} (r : tick i j) : W.arr (u i) (u j)

namespace Track

variable {W tick} [Preorder L] {u v w : L → K}

def Square (t : Track W tick u) (q : Track W tick v)
    (s : ∀ i, W.arr (u i) (v i)) : Prop :=
  ∀ᶠ ij : L × L in atTop, ∀ r : tick ij.1 ij.2,
    t.step r ≫ₐ s ij.2 = s ij.1 ≫ₐ q.step r

theorem square_id (t : Track W tick u) :
    t.Square t (fun _ => aid _) :=
  Eventually.of_forall fun _ _ => by rw [Mor.seq_aid, Mor.aid_seq]

theorem Square.seq {t : Track W tick u} {q : Track W tick v} {p : Track W tick w}
    {s d} (h : t.Square q s) (k : q.Square p d) :
    t.Square p (fun i => s i ≫ₐ d i) := by
  filter_upwards [h, k] with ij hi ki r
  rw [← Mor.seq_assoc, hi, Mor.seq_assoc, ki, Mor.seq_assoc]

end Track

theorem high_left [Preorder L] {P : L → Prop} (h : ∀ᶠ i in atTop, P i) :
    ∀ᶠ ij : L × L in atTop, P ij.1 := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst.eventually h

theorem high_right [Preorder L] {P : L → Prop} (h : ∀ᶠ i in atTop, P i) :
    ∀ᶠ ij : L × L in atTop, P ij.2 := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd.eventually h

namespace Canvas

variable {W tick} {D : Type} [SmallCategory D] [Preadditive D]

structure Time (C : Canvas W L D) (tick : L → L → Type) where
  line {i j} (r : tick i j) : C.see i ⟶ C.see j

variable {C : Canvas W L D}

@[instance_reducible]
def Time.pre {B : Type} [SmallCategory B] [Preadditive B]
    (τ : C.Time tick) (F : B ⥤ D) [F.Additive] : (C.pre F).Time tick where
  line r := Functor.whiskerLeft F (τ.line r)

namespace Tag

variable [Preorder L] {X Y : D} {u v : L → K}

def Ticks (a : C.Tag X u) (τ : C.Time tick) (t : Track W tick u) : Prop :=
  ∀ᶠ ij : L × L in atTop, ∀ r : tick ij.1 ij.2,
    C.dye (t.step r) ≫ a.ink ij.2 = a.ink ij.1 ≫ (τ.line r).app X

variable {a : C.Tag X u} {b : C.Tag Y v} {τ : C.Time tick}
  {t : Track W tick u} {q : Track W tick v}

theorem Spells.square {f : X ⟶ Y} {s : ∀ i, W.arr (u i) (v i)}
    (h : a.Spells b f s) (ha : a.Ticks τ t) (hb : b.Ticks τ q)
    (inj : C.toPaint.Injects) : t.Square q s := by
  filter_upwards [high_left h, high_right h, ha, hb, high_right b.high] with ij hi hj ha hb _ r
  apply inj
  rw [← cancel_mono (b.ink ij.2), C.dye_seq, C.dye_seq, Category.assoc, Category.assoc,
    hj, hb, ← Category.assoc, ha, Category.assoc, ← (τ.line r).naturality,
    ← Category.assoc, ← hi, Category.assoc]

theorem Ticks.carry (ha : a.Ticks τ t) (f : X ≅ Y) : (a.carry f).Ticks τ t := by
  filter_upwards [ha] with ij ha r
  dsimp only [Tag.carry]
  rw [← Category.assoc, ha, Category.assoc, Category.assoc, (τ.line r).naturality]

theorem Ticks.repaint (hb : b.Ticks τ q) {s : ∀ i, W.arr (u i) (v i)}
    (h : t.Square q s) (hs) : (b.repaint s hs).Ticks τ t := by
  filter_upwards [h, hb] with ij h hb r
  dsimp only [Tag.repaint]
  rw [← Category.assoc, ← C.dye_seq, h, C.dye_seq, Category.assoc, hb, Category.assoc]

end Tag

/-- At ticking tags, every square of wire arrows can be interpreted by
a unique realized arrow; isomorphisms can be checked on wires. -/
structure Time.Reads [Preorder L] (τ : C.Time tick) : Prop where
  checks {X Y : D} {u v} (a : C.Tag X u) (b : C.Tag Y v) : C.Checks X Y
  reflects {X Y : D} : C.Reflects X Y
  lift {X Y : D} {u v} {a : C.Tag X u} {b : C.Tag Y v}
    {t : Track W tick u} {q : Track W tick v} :
    a.Ticks τ t → b.Ticks τ q → ∀ ⦃s⦄, t.Square q s → ∃ f, a.Spells b f s

end Canvas

variable {W tick} {Y : Type} {P : Plate K Y} {p : Print W P L}

@[instance_reducible]
def Print.Clock.track (c : p.Clock tick) (u : Cell K Y) :
    Track W tick (p.row u) where
  step r := W.F.map (c.row u r)

theorem Print.Clock.square [Preorder L] (c : p.Clock tick)
    (y) {X X'} (f : W.arr X X') :
    (c.track ⟨y, X⟩).Square (c.track ⟨y, X'⟩)
      (fun i => W.A.wr f (p.page y i)) :=
  Eventually.of_forall fun _ r => (W.A.wr_natural f (c.line y r)).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
