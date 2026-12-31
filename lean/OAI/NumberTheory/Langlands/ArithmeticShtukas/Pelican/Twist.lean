module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Octave

/-!
# Duplicated labels

To acquire the action at a joint kernel we index the raw designs
redundantly; this is convenient for redirecting from the changed
year (the counterpart of a label retains its pair address, choice
of root designation etc.; several design choices can meet at one
joint label). The trick is to play on the ordinary crate using a
*section* of these labels, and extend play to any two addresses
by composing along identity raw arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
open _root_.CategoryTheory DG Brand Probe

set_option backward.isDefEq.lazyProjDelta false

namespace Dial

variable {J Z Y C : DGCat.{0}} {I B r : Type} {R : Rail C Y}
    {m : I → Enh Y Z}

def select {s : Type} (d : Dial J Z B I r) (χ : s → r) :
    Dial J Z B I s where
  scan := d.scan
  word i t y := d.word i t (χ y)

lemma Plays.comp {d : Dial J Z R.shape.Obj I r} {a : r → J.Obj} {f : r → C.Obj}
    {x y z : r} {u : a x ⟶ a y} {v : a y ⟶ a z}
    (p : d.Plays R m a f u) (q : d.Plays R m a f v) :
    d.Plays R m a f (u ≫ v) := by
  intro i
  obtain ⟨g,a⟩ := p i
  obtain ⟨h,b⟩ := q i
  exact ⟨g ≫ h,fun _ => by rw [Functor.map_comp,Functor.map_comp]; exact (a _).comp (b _)⟩

end Dial

abbrev Sect {r : Type} (l : r → Type) := (i : r) → l i

abbrev take {r : Type} {l : r → Type} (p : Sect l) (x : r) : Sigma l :=
  ⟨x,p x⟩

namespace Octave

variable {X U Y J : DGCat.{0}} [Stable X] [Stable U] [Stable Y] [Stable J]
variable {r : Type} [SmallCategory r] {l : r → Type}

structure Twist (o : Octave X U Y) (p : Price J.triCat) (a : r ⥤ J.Obj)
    (d : o.Score J (Sigma l)) (F : Sigma l → Enh X U) : Prop where
  clear : ∀ x, o.Clear (F x)
  hum : d.Hums o.rail o.tuner.read (a.obj ∘ Sigma.fst) F
  bounded : d.Bounded p o.tuner.price
  plays {x y : Sigma l} (u : x.1 ⟶ y.1) :
    d.Plays o.rail o.tuner.read (a.obj ∘ Sigma.fst) F (x := x) (y := y) (a.map u)

variable {o : Octave X U Y} {p : Price J.triCat} {a : r ⥤ J.Obj}
    {d : o.Score J (Sigma l)} {F : Sigma l → Enh X U}

lemma Twist.plays_select (h : o.Twist p a d F) (s : Sect l) :
    o.Plays p a (F ∘ take s) (d.select (take s)) where
  clear _ := h.clear _
  bounded := h.bounded
  responds := {
    hum := {
      fits x := h.hum.fits (take s x)
      step e t := let ⟨_,u⟩ := h.hum.step e t; ⟨_,fun x => u (take s x)⟩
    }
    plays := fun {x y} => h.plays (x := take s x) (y := take s y)
  }

variable [Preadditive r] [Linear ℚ r]
    [RoofLaw] [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI] [PricingAPI]

lemma Twist.all (h : o.Twist p a d F) (s : Sect l)
    (t : o.Tuned) (rep : Repertoire p a)
    {x y} (u) :
    d.Plays o.rail o.tuner.read (a.obj ∘ Sigma.fst) F (x := x) (y := y) u := by
  let plays (x y) (u) := d.Plays o.rail o.tuner.read (a.obj ∘ Sigma.fst)
    F (x := x) (y := y) u
  have k : plays (take s x.1) (take s y.1) u := by
    have w := h.plays_select s
    exact w.responds.plays_all (separated t w.clear) w.bounded rep t.live.beacon t.yp
      t.live.good.metal.complete.direct (x := x.1) (y := y.1) u
  have a₁ : plays x (take s x.1) (𝟙 (a.obj x.1)) := by rw [← a.map_id]; exact h.plays _
  have a₂ : plays (take s y.1) y (𝟙 (a.obj y.1)) := by rw [← a.map_id]; exact h.plays _
  rw [← Category.id_comp u, ← Category.comp_id (𝟙 _ ≫ u)]
  exact Dial.Plays.comp (y := take s y.1) (Dial.Plays.comp (y := take s x.1) a₁ k) a₂

lemma Twist.redirect {J' : DGCat.{0}} [Stable J'] {p' : Price J'.triCat} {G : Enh J' J}
    {r' : Type} [SmallCategory r'] {a' : r' ⥤ J'.Obj} {χ : r' → Sigma l} {w : r' → Brand J.Obj}
    (h : o.Twist p a d F) (s : Sect l)
    (t : o.Tuned) (rep : Repertoire p a) (g : p'.MapBounded p G.h)
    (start : ∀ x, Fits (w x) (G.ob (a'.obj x)) (a.obj (χ x).1)) :
    o.Plays p' a' (F ∘ χ) (d.redirect G χ w) where
  clear x := h.clear (χ x)
  bounded := h.bounded.redirect g χ w
  responds :=
    ⟨h.hum.redirect start,fun f => Dial.plays_redirect (a := a.obj ∘ Sigma.fst) start (a'.map f) (h.all s t rep)⟩

end Octave
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
