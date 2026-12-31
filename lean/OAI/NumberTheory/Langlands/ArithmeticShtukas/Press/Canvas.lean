module

public import OAI.NumberTheory.Langlands.Stock.Wired
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Footprint calculations

Generic algebra for looking at high positive evaluations of charts
(presses) over a stock. The canvas has two layers:

* ordinary objects and arrows, in the realization category D;
* coefficient wires and active arrows at each level.

Paint is how to go from wires to realized coefficients; pictures can be
examined at any height, but comparisons are made at all sufficiently high
levels (which can depend on the picture or calculation).

A tag on an object supplies a wire at each level and an identification
between its painting and the value of the object, which must be an isomorphism
high up. Given tags we can spell arrows and check equations via this
positive identification, without needing any preferred choices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

structure Paint where
  room : Type
  [cat : SmallCategory room]
  [preadd : Preadditive room]
  coat : K → room
  dye {u v} (f : W.arr u v) : coat u ⟶ coat v
  dye_aid (u) : dye (aid (W.F u)) = 𝟙 _
  dye_seq {u v w} (f : W.arr u v) (g : W.arr v w) :
    dye (f ≫ₐ g) = dye f ≫ dye g
  dye_add {u v} (f g : W.arr u v) : dye (f + g) = dye f + dye g

attribute [instance] Paint.cat Paint.preadd

structure Canvas (L : Type) (D : Type) [SmallCategory D] [Preadditive D]
    extends Paint W where
  see : L → D ⥤ room
  [add (i) : (see i).Additive]

attribute [instance] Canvas.add

namespace Paint

variable {W} (P : Paint W)

theorem dye_zero (u v) : P.dye (0 : W.arr u v) = 0 := by
  simpa only [add_zero, left_eq_add] using P.dye_add (0 : W.arr u v) 0

theorem isIso_dye {u v} {f : W.arr u v} (h : f.IsIso) : IsIso (P.dye f) := by
  obtain ⟨g, h₁, h₂⟩ := h
  exact ⟨P.dye g, by rw [← P.dye_seq, h₁, P.dye_aid], by rw [← P.dye_seq, h₂, P.dye_aid]⟩

def Injects : Prop :=
  ∀ ⦃u v⦄ {f g : W.arr u v}, P.dye f = P.dye g → f = g

end Paint

namespace Canvas

variable {W} {L : Type} [Preorder L] {D : Type} [SmallCategory D] [Preadditive D]
  (C : Canvas W L D)

structure Tag (X : D) (u : L → K) where
  ink (i : L) : C.coat (u i) ⟶ (C.see i).obj X
  high : ∀ᶠ i in atTop, IsIso (ink i)

/-- Detect equations from X to Y. -/
def Checks (X Y : D) : Prop :=
  ∀ ⦃f g : X ⟶ Y⦄, (∀ᶠ i in atTop, (C.see i).map f = (C.see i).map g) → f = g

/-- Detect isomorphisms from X to Y. -/
def Reflects (X Y : D) : Prop :=
  ∀ ⦃f : X ⟶ Y⦄, (∀ᶠ i in atTop, IsIso ((C.see i).map f)) → IsIso f

variable {C} {X Y Z : D} {u v w : L → K}

namespace Tag

variable (a : C.Tag X u) (b : C.Tag Y v) {c : C.Tag Z w}

/-- Spell an arrow using active arrows. -/
def Spells (f : X ⟶ Y) (s : ∀ i, W.arr (u i) (v i)) : Prop :=
  ∀ᶠ i in atTop, C.dye (s i) ≫ b.ink i = a.ink i ≫ (C.see i).map f

theorem spells_id : a.Spells a (𝟙 X) (fun _ => aid _) :=
  Eventually.of_forall fun i => by simp [C.dye_aid]

theorem spells_zero : a.Spells b 0 (fun _ => 0) :=
  Eventually.of_forall fun i => by
    simp [C.toPaint.dye_zero]

variable {a b}
  {f f' : X ⟶ Y} {g : Y ⟶ Z}
  {s s' : ∀ i, W.arr (u i) (v i)} {t : ∀ i, W.arr (v i) (w i)}

theorem Spells.congr (h : a.Spells b f s) (e : ∀ᶠ i in atTop, s i = s' i) :
    a.Spells b f s' := by
  filter_upwards [h, e] with i hi ei
  rw [← ei, hi]

theorem Spells.add (h : a.Spells b f s) (k : a.Spells b f' s') :
    a.Spells b (f + f') (fun i => s i + s' i) := by
  filter_upwards [h, k] with i hi ki
  rw [C.dye_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hi, ki]

theorem Spells.comp (h : a.Spells b f s) (k : b.Spells c g t) :
    a.Spells c (f ≫ g) (fun i => s i ≫ₐ t i) := by
  filter_upwards [h, k] with i hi ki
  rw [C.dye_seq, Functor.map_comp, Category.assoc, ki, ← Category.assoc, hi, Category.assoc]

theorem Spells.eq (h : a.Spells b f s) (k : a.Spells b f' s) (check : C.Checks X Y) :
    f = f' := by
  apply check
  filter_upwards [h, k, a.high] with i hi ki ha
  exact (cancel_epi (a.ink i)).mp (hi.symm.trans ki)

theorem Spells.iso (h : a.Spells b f s) (hs : ∀ᶠ i in atTop, (s i).IsIso)
    (check : C.Reflects X Y) : IsIso f := by
  apply check
  filter_upwards [h, hs, a.high, b.high] with i hi hs ha hb
  have := C.toPaint.isIso_dye hs
  have : IsIso (a.ink i ≫ (C.see i).map f) := by rw [← hi]; infer_instance
  exact IsIso.of_isIso_comp_left (a.ink i) _

theorem Spells.unique (h : a.Spells b f s) (k : a.Spells b f s')
    (inj : C.toPaint.Injects) : ∀ᶠ i in atTop, s i = s' i := by
  filter_upwards [h, k, b.high] with i hi ki hb
  exact inj ((cancel_mono (b.ink i)).mp (hi.trans ki.symm))

theorem Spells.inv {f : X ≅ Y} (h : a.Spells b f.hom s) {r : ∀ i, W.arr (v i) (u i)}
    (hr : ∀ᶠ i in atTop, r i ≫ₐ s i = aid _) :
    b.Spells a f.inv r := by
  filter_upwards [h, hr] with i hi hr
  rw [← cancel_mono ((C.see i).map f.hom), Category.assoc, Category.assoc, ← hi,
    ← Category.assoc, ← C.dye_seq, hr, C.dye_aid, Category.id_comp, ← Functor.map_comp]
  simp

def carry (a : C.Tag X u) (f : X ≅ Y) : C.Tag Y u where
  ink i := a.ink i ≫ (C.see i).map f.hom
  high := by filter_upwards [a.high] with i hi; infer_instance

theorem spells_carry (a : C.Tag X u) (f : X ≅ Y) :
    a.Spells (a.carry f) f.hom (fun _ => aid _) :=
  Eventually.of_forall fun i => by rw [C.dye_aid, Category.id_comp]; rfl

/-- Substitute raws identified with the tags at high levels. -/
def repaint (b : C.Tag Y v) (s : ∀ i, W.arr (u i) (v i))
    (hs : ∀ᶠ i in atTop, (s i).IsIso) : C.Tag Y u where
  ink i := C.dye (s i) ≫ b.ink i
  high := by
    filter_upwards [hs, b.high] with i hs hb
    have := C.toPaint.isIso_dye hs
    infer_instance

theorem spells_repaint (b : C.Tag Y v) (s : ∀ i, W.arr (u i) (v i)) (hs) :
    (b.repaint s hs).Spells b (𝟙 _) s :=
  Eventually.of_forall fun i => by rw [(C.see i).map_id, Category.comp_id]; rfl

end Tag

section pre

variable (C)
variable {B : Type} [SmallCategory B] [Preadditive B] (F : B ⥤ D) [F.Additive]

omit [Preorder L] in
/-- Pull back a canvas. -/
@[instance_reducible]
def pre : Canvas W L B where
  toPaint := C.toPaint
  see i := F ⋙ C.see i

variable {C} {x y : B}

/-- Regard a tag in the pulled back canvas. -/
@[instance_reducible]
def Tag.pre (a : C.Tag (F.obj x) u) : (C.pre F).Tag x u :=
  ⟨a.ink, a.high⟩

theorem Tag.Spells.pre {a : C.Tag (F.obj x) u} {b : C.Tag (F.obj y) v}
    {f : x ⟶ y} {s : ∀ i, W.arr (u i) (v i)} (h : a.Spells b (F.map f) s) :
    (a.pre F).Spells (b.pre F) f s := h

variable {F}

@[instance_reducible]
def Tag.ofPre (a : (C.pre F).Tag x u) : C.Tag (F.obj x) u :=
  ⟨a.ink, a.high⟩

theorem Tag.Spells.ofPre {a : (C.pre F).Tag x u} {b : (C.pre F).Tag y v}
    {f : x ⟶ y} {s : ∀ i, W.arr (u i) (v i)} (h : a.Spells b f s) :
    a.ofPre.Spells b.ofPre (F.map f) s := h

end pre

end Canvas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
