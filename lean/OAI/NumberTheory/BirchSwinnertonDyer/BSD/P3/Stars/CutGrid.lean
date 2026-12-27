module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Snip

/-!
# Commuting subdivisions

A uniform snip applies simultaneously to the four positions
of an arbitrary cut, producing a square of squares. Thus if
a system respects subdivisions by snips, we can reduce
verification of arbitrary subdivision to short stars.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

/-- Positions in a pullback square. -/
inductive Pane | P | L | R | M

namespace Pane

variable {I : Type u'} [Preorder I] {X : I ⥤ C} {i j k i' : I} {T : C}

/-- Point condition. -/
def Cart (X : I ⥤ C) (a : Pane → I)
    (l : a P ≤ a L) (r : a P ≤ a R) (u : a L ≤ a M) (v : a R ≤ a M) : Prop :=
  IsPullback (X.map (homOfLE l)) (X.map (homOfLE r))
    (X.map (homOfLE u)) (X.map (homOfLE v))

/-- Square is commutative cartesian. -/
structure Glued (X : I ⥤ C) (a : Pane → I) : Prop where
  l : a P ≤ a L
  r : a P ≤ a R
  u : a L ≤ a M
  v : a R ≤ a M
  cart : Cart X a l r u v

private structure Match (k : I) (x : T ⟶ X.obj i) (y : T ⟶ X.obj j) : Prop where
  l : i ≤ k
  r : j ≤ k
  eq : x ≫ X.map (homOfLE l) = y ≫ X.map (homOfLE r)


namespace Match
variable {x : T ⟶ X.obj i} {y : T ⟶ X.obj j}

private lemma mono (h : Match k x y) (f : k ≤ i') : Match i' x y := by
  refine ⟨h.l.trans f,h.r.trans f,?_⟩
  have e := congrArg (fun z => z ≫ X.map (homOfLE f)) h.eq
  simp only [Category.assoc, ← Functor.map_comp] at e
  exact e

private lemma symm (h : Match k x y) : Match k y x := ⟨h.r,h.l,h.eq.symm⟩

private lemma trans (h : Match k x y) {z : T ⟶ X.obj i'} (g : Match k y z) : Match k x z :=
  ⟨h.l,g.r,h.eq.trans g.eq⟩

private lemma push (h : Match j x y) : x ≫ X.map (homOfLE h.l) = y := by
  simpa using h.eq

end Match

namespace Glued
variable {a : Pane → I}

private lemma test (h : Glued X a) {x : T ⟶ X.obj i} {y : T ⟶ X.obj j}
    (l : i ≤ a P) (r : j ≤ a P) (f : Match (a L) x y) (g : Match (a R) x y) :
    Match (a P) x y := by
  refine ⟨l,r,IsPullback.hom_ext h.cart ?_ ?_⟩ <;>
    rw [Category.assoc, Category.assoc, ← X.map_comp, ← X.map_comp]
  · exact f.eq
  · exact g.eq

private lemma lift (h : Glued X a) {x : T ⟶ X.obj i} {y : T ⟶ X.obj j}
    (l : i ≤ a L) (r : j ≤ a R) (f : Match (a M) x y) :
    ∃ z : T ⟶ X.obj (a P), Match (a L) z x ∧ Match (a R) z y := by
  obtain ⟨z,L,R⟩ := IsPullback.exists_lift h.cart
    (x ≫ X.map (homOfLE l)) (y ≫ X.map (homOfLE r)) (by
      rw [Category.assoc, Category.assoc, ← X.map_comp, ← X.map_comp]
      exact f.eq)
  exact ⟨z,⟨h.l,l,L⟩,h.r,r,R⟩

end Glued

lemma grid (a : Pane → Pane → I) (h : ∀ i, Glued X (a i))
    (f : Glued X (a · L)) (g : Glued X (a · R)) (m : Glued X (a · M))
    (l : a P P ≤ a L P) (r : a P P ≤ a R P)
    (u : a L P ≤ a M P) (v : a R P ≤ a M P) :
    Cart X (a · P) l r u v := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [← X.map_comp, ← X.map_comp]; rfl
  · intro T x y e e'
    have b : Match (a L P) x y := ⟨l,l,e⟩
    have c : Match (a R P) x y := ⟨r,r,e'⟩
    simpa using ((h P).test le_rfl le_rfl
      (f.test (h P).l (h P).l (b.mono (h L).l) (c.mono (h R).l))
      (g.test (h P).r (h P).r (b.mono (h L).r) (c.mono (h R).r))).push
  · intro T x y e
    have c : Match (a M P) x y := ⟨u,v,e⟩
    obtain ⟨z₁,x₁,y₁⟩ := f.lift (h L).l (h R).l (c.mono (h M).l)
    obtain ⟨z₂,x₂,y₂⟩ := g.lift (h L).r (h R).r (c.mono (h M).r)
    have zz := m.test (h P).u (h P).v
      ((x₁.mono (h L).u).trans (x₂.mono (h L).v).symm)
      ((y₁.mono (h R).u).trans (y₂.mono (h R).v).symm)
    obtain ⟨z,zl,zr⟩ := (h P).lift le_rfl le_rfl zz
    exact ⟨z,
      ((h L).test l le_rfl ((zl.mono f.l).trans x₁) ((zr.mono g.l).trans x₂)).push,
      ((h R).test r le_rfl ((zl.mono f.r).trans y₁) ((zr.mono g.r).trans y₂)).push⟩

end Pane

open Pane

namespace BinaryCut

def pane (c : BinaryCut ι G) : Pane → Aster ι G
  | P => c.parent
  | L => c.left
  | R => c.right
  | M => c.meet

omit [Group G] in
section

lemma within_pane {c : BinaryCut ι G} (h : c.Within p) (j) : p (c.pane j) := by
  cases j
  · exact h.parent
  · exact h.left
  · exact h.right
  · exact h.meet

lemma pane_within {c : BinaryCut ι G} (h : ∀ j, p (c.pane j)) : c.Within p :=
  ⟨h P,h L,h R,h M⟩

lemma pane_leaf {c : BinaryCut ι G} {i} (h : c.parent.Leaf i) (j) : (c.pane j).Leaf i := by
  cases j <;> exact h

end

def paned {c : BinaryCut ι G} (h : c.Within p) (j : Pane) : Subtype p := ⟨_,within_pane h j⟩

/-- Subdivision for this square. -/
def Cart (X : Subtype p ⥤ C) {c : BinaryCut ι G} (h : c.Within p) : Prop :=
  Pane.Cart X (paned h) c.toLeft c.toRight c.leftMeet c.rightMeet

lemma Cart.glued {X : Subtype p ⥤ C} {c : BinaryCut ι G} {h : c.Within p}
    (k : BinaryCut.Cart X h) : Glued X (paned h) :=
  ⟨_,_,_,_,k⟩

end BinaryCut

omit [Group G] in
section

namespace Veil

variable (a : Veil) (A : Aster ι G)

lemma set_self (i w) :
    (a.star A i).setWind i (a.cast w) = a.star (A.setWind i w) i := by
  classical
  unfold star
  rw [A.setWind_wind_self]
  simp [Aster.setWind]

lemma set_other {i j} (n : i ≠ j) (w) :
    (a.star A i).setWind j w = a.star (A.setWind j w) i := by
  classical
  unfold star
  rw [A.setWind_wind_of_ne n]
  exact Aster.ext rfl rfl (Function.update_comm n ..)

lemma sep {u v : G → Window} (h : Separated u v) : Separated (a.cast u) (a.cast v) := by
  obtain ⟨d,pos,k⟩ := h
  exact ⟨d,pos,fun g t s x y => k g t s
    (lt_of_mul_lt_mul_left x (a.nonneg _)) (lt_of_mul_lt_mul_left y (a.nonneg _))⟩

lemma square (c : BinaryCut ι G) (i) :
    ∃ e : BinaryCut ι G, ∀ j, e.pane j = a.star (c.pane j) i := by
  obtain rfl|n := eq_or_ne i c.i
  · refine ⟨⟨a.star c.parent c.i,c.i,c.leaf,
        a.cast c.u,a.cast c.v,a.cast c.both,?_,?_,a.sep c.sep⟩,?_⟩
    · intro g t
      rw [star, Aster.setWind_wind_self, cast_apply, c.hi]
      exact mul_max_of_nonneg _ _ (a.nonneg _)
    · intro g t
      rw [cast_apply, c.lo]
      exact mul_min_of_nonneg _ _ (a.nonneg _)
    · intro j
      cases j
      · rfl
      · exact a.set_self _ c.i c.u
      · exact a.set_self _ c.i c.v
      · exact a.set_self _ c.i c.both
  · refine ⟨⟨a.star c.parent i,c.i,c.leaf,c.u,c.v,c.both,?_,c.lo,c.sep⟩,?_⟩
    · intro g t
      rw [star, Aster.setWind_wind_of_ne _ n.symm, c.hi]
    · intro j
      cases j
      · rfl
      · exact a.set_other _ n c.u
      · exact a.set_other _ n c.v
      · exact a.set_other _ n c.both

end Veil

end

namespace BinaryCut

def Over (X : Subtype p ⥤ C) (A : Aster ι G) : Prop :=
  ∀ (c : BinaryCut ι G) (h : c.Within p), c.parent = A → BinaryCut.Cart X h

variable {X : Subtype p ⥤ C}

private lemma veil (a : Veil) (c : BinaryCut ι G) (i) (h : Over X (a.star c.parent i))
    (f : Pane → Subtype p) (k : ∀ j, (f j).val = a.star (c.pane j) i) :
    Glued X f := by
  obtain ⟨e,w⟩ := a.square c i
  have z j := (k j).trans (w j).symm
  have m : e.Within p := pane_within (fun j => z j ▸ (f j).property)
  rw [show f = paned m from funext fun j => Subtype.ext (z j)]
  exact (h e m (w P)).glued

lemma step (hp : Habitat b p)
    (hx : ∀ (c : BinaryCut ι G) (h : c.Within p), c.Uniform → BinaryCut.Cart X h)
    (i) : Habitat.Step (fun A : Subtype p => Over X A.val) i := by
  rintro ⟨A,_⟩ hi v _ l r m c h e
  change c.parent = A at e
  subst A
  let t j := v.within hp (within_pane h j) (pane_leaf hi j)
  let f j := paned (t j)
  exact grid f
    (fun j => (hx _ (t j) (v.uniform _ _)).glued)
    (veil v.l c i l _ (fun _ => rfl))
    (veil v.r c i r _ (fun _ => rfl))
    (veil v.m c i m _ (fun _ => rfl))
    c.toLeft c.toRight c.leftMeet c.rightMeet

end BinaryCut

lemma Span.of_uniform {d} (h : Span b p q d) {Y : Subtype q ⥤ C}
    (k : Subdivision ((restrict h.incl).obj Y))
    (y : ∀ (c : BinaryCut ι G) (t : c.Within q), c.Uniform → BinaryCut.Cart Y t) :
    Subdivision Y where
  empty := by
    refine h.large.uniform h.pos _ (fun A s => k.empty ⟨_,h.cover A.property s⟩) ?_
    intro c t _ l _ _ e
    have f : c.left.mask = ∅ := Set.subset_empty_iff.mp (c.toLeft.2.trans e.le)
    have r : c.left ≤ c.parent := ⟨le_rfl,e.le.trans f.ge⟩
    exact (l f).of_iso (Y.mapIso ⟨homOfLE c.toLeft,homOfLE r,rfl,rfl⟩)
  pullback := by
    suffices ∀ A : Subtype q, BinaryCut.Over Y A.val from fun c t => this ⟨_,t.parent⟩ c t rfl
    refine h.large.snip h.pos _ ?_ (BinaryCut.step h.large y)
    intro A s c t e
    have m : p c.parent := e.symm ▸ h.cover A.property s
    exact k.pullback c (h.small.cut_of_valid (t.mono h.large.valid) m)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
