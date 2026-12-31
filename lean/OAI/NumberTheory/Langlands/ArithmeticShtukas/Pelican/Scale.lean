module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Encore

/-!
# Detecting comparisons out of an octave

Test commutative squares by stops and meters. We will apply this
after taking readings from one year to another.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG DG.Brand

set_option backward.isDefEq.lazyProjDelta false

section

variable {C D : Type} [SmallCategory C] [SmallCategory D]
  {x y x' y' : C} {u v : Brand C} {f : x ⟶ y} {g : x' ⟶ y'}

lemma across_reflect {I : Type} (F : I → C ⥤ D)
    (sep : ∀ a b : x' ⟶ y', (∀ i, (F i).map a = (F i).map b) → a = b)
    (hu : Fits u x x') (hv : Fits v y y')
    (p : ∀ i, Across (Brand.map (F i) u) (Brand.map (F i) v) ((F i).map f) ((F i).map g)) :
    Across u v f g := by
  obtain ⟨a,h⟩ := hu.reach hv f
  have := sep a g fun i => (h.map (F i)).unique (p i)
  exact this ▸ h

lemma across_strip {z w : C} {k : z ⟶ w} {a b}
    (head : Across u v f g) (both : Across (u * a) (v * b) f k) : Across a b g k := by
  simpa only [inv_mul_cancel_left] using head.symm.trans both

lemma across_strip' {z w : C} {k : z ⟶ w} {a b}
    (tail : Across a b g k) (both : Across (u * a) (v * b) f k) : Across u v f g := by
  simpa using both.trans tail.symm

end

namespace Octave

variable {X U Y : DGCat.{0}} [Stable X] [Stable U] [Stable Y] (o : Octave X U Y)

/-- Test on U at a stop and a meter setting. -/
abbrev note (p : o.stops.Pos) (t : o.tuner.Label) : U.Obj ⥤ o.tuner.Z.Obj :=
  o.stops.rail.see p ⋙ (o.tuner.read t).h

def Rings (e : U.Obj) : Prop :=
  ∀ p, o.tuner.Pure (o.stops.rail.spot e p)

variable {o} {x y x' y' : U.Obj}

lemma Clear.rings {F : Enh X U} (h : o.Clear F) (i) :
    o.Rings (F.ob (o.vv i)) :=
  fun p => h.pure (i,p)

lemma Rings.focus (hx : o.Rings x) (hy : o.Rings y) (t : Tuned o) :
    o.stops.rail.Focus x y :=
  t.clear x y fun i j => t.live.neg (hx i) (hy j)

lemma note_reflect {u v} {f : x ⟶ y} {g : x' ⟶ y'}
    (t : Tuned o) (hx : o.Rings x') (hy : o.Rings y') (l : Fits u x x') (r : Fits v y y')
    (h : ∀ p i, Across (Brand.map (o.note p i) u) (Brand.map (o.note p i) v)
      ((o.note p i).map f) ((o.note p i).map g)) :
    Across u v f g :=
  across_reflect (Function.uncurry o.note) (fun _ _ e =>
    (hx.focus hy t).ext fun p => t.live.sep (hx p) (hy p) _ _ fun i => e (p,i))
    l r (fun ⟨p,i⟩ => h p i)

lemma Dial_reads_note {J : DGCat.{0}} {r : Type}
    {a : r → J.Obj} {d : o.Score J r} {F : r → Enh X U}
    {q r' : r} {u : a q ⟶ a r'} {f : F q ⟶ F r'} {i p}

    (h : d.Reads o.rail o.tuner.read a F (i,p) u ((o.rail.see (i,p)).map f))
    (t) :
    Across (d.word (i,p) t q) (d.word (i,p) t r') ((o.note p t).map (atV f (o.vv i)))
      ((d.scan (i,p) t).h.map u) :=
  h t

end Octave

section Reindex

variable {X U X' U' : DGCat.{0}}
    {A B : Enh X U} {C D : Enh X' U'}

private lemma of_ties {I : Type} [SmallCategory I] {s : I ⥤ X.Obj} {A' B' : Enh X U} {u v}
    (ties : Ties s A' B') (l : Fits u A A') (r : Fits v B B')
    {f : A ⟶ B} {g : A' ⟶ B'}
    (h : ∀ i, Across (vertex (s.obj i) u) (vertex (s.obj i) v)
      (atV f (s.obj i)) (atV g (s.obj i))) :
    Across u v f g :=
  across_reflect (fun i => (vert U (K := X.bar) (s.obj i)).h)
    (fun _ _ fe => ties.ext fe) l r h

lemma post_pre_reflect {I : Type} [SmallCategory I] {s : I ⥤ X.Obj}
    {e : Enh X X'} {p : Enh U U'} {u v}
    (ties : Ties s (C.comp e) (D.comp e))
    (l : Fits u (p.comp A) (C.comp e)) (r : Fits v (p.comp B) (D.comp e))
    (f : A ⟶ B) (g : C ⟶ D)
    (h : ∀ i : I, ∃ z w, Fits w (e.ob (s.obj i)) z ∧
      Across (vertex (s.obj i) u * push C w) (vertex (s.obj i) v * push D w)
        (p.h.map (atV f (s.obj i))) (atV g z)) :
    Across u v (postMap p f) (preMap e g) := by
  refine of_ties ties l r fun i => ?_
  obtain ⟨_,_,k,hw⟩ := h i
  rw [atV_postMap,atV_preMap]
  exact across_strip' (natural_vertex g k) hw

end Reindex
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
