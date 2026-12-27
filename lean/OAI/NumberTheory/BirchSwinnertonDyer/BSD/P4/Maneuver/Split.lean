module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Coinc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

/-!
# Externality of bundles

A split \(A,B \rightsquigarrow C\): a bifunctor to D and an exact
functor C ⟶ D, and a specification of the incidence of twists.
When either argument is held fixed and “thin enough”, get a pair of
exact `Pull`s.

`Expo`: a bundle in C is external product of two others, on separated
twists. Then a `Coinc` for these pulls when either component thin enough.
Pass to slots and formulate externality of transport maps (`Keeps`).
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake
open scoped Cut ZeroObject

noncomputable section

namespace BSD.P4.Maneuver

variable {ι T A B C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  {S : Scene ι T} {I J : Finset ι} {R : List (Edge ι)}

/-- Projection incidence for exterior twists. -/
structure Forker (T : Type*) [AddCommGroup T] [Preorder T] where
  a : T →+o T
  b : T →+o T
  c : T →+o T

namespace Forker

section
omit [IsOrderedAddMonoid T]

abbrev flip (r : Forker T) : Forker T := ⟨r.b, r.a, r.c⟩

/-- A compatible triple of twists. -/
structure Spot (r : Forker T) (t x y z : T) : Prop where
  left : r.a t = x
  right : r.b t = y
  joint : r.c t = z

namespace Spot

variable {r : Forker T}

lemma native {t : T} : r.Spot t (r.a t) (r.b t) (r.c t) := ⟨rfl, rfl, rfl⟩
lemma zero : r.Spot 0 0 0 0 := ⟨map_zero _, map_zero _, map_zero _⟩
lemma flip {t x y z : T} (h : r.Spot t x y z) : r.flip.Spot t y x z :=
  ⟨h.right, h.left, h.joint⟩

end Spot

/-- A cut is wholly on the first branch. -/
def Active (r : Forker T) (p : Cut T) : Prop := r.Spot p p 0 p

end

def ActiveSlot (r : Forker T) (S : Scene ι T) (R : List (Edge ι)) : Prop :=
  ∀ e ∈ R, r.Active (S.cut e)

def ActiveOn (r : Forker T) (S : Scene ι T) [LT ι] (I : Finset ι) : Prop :=
  ∀ ⦃i j⦄, i ∈ I → j ∈ I → i < j → r.Active (S.cut (i,j))


def ActiveTo (r : Forker T) (S : Scene ι T) (I J : Finset ι) : Prop :=
  ∀ ⦃i j⦄, i ∈ I → j ∈ J → r.Active (S.cut (i,j))

variable {r : Forker T} {i j : ι}

lemma ActiveSlot.one {e} (h : r.Active (S.cut e)) : r.ActiveSlot S [e] := by
  simpa [ActiveSlot]

lemma ActiveSlot.nil : r.ActiveSlot S [] := by simp [ActiveSlot]

lemma ActiveOn.slot [LT ι] (h : r.ActiveOn S I)
    (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) : r.ActiveSlot S [(i,j)] :=
  .one (h hi hj lt)

lemma ActiveOn.sub [LT ι] (h : r.ActiveOn S I) (s : J ⊆ I) :
    r.ActiveOn S J :=
  fun _ _ hi hj => h (s hi) (s hj)

end Forker

variable (A) in
/-- Suitable objects to freeze as spectators, e.g. flat. -/
structure Temper where
  good : A → Prop
  null {x} : IsZero x → good x
  middle {x y z : A} {f : x ⟶ y} {g : y ⟶ z} :
    IsSES f g → good x → good z → good y

def Temper.Calm (U : Temper A) (X : T ⥤ A) : Prop := ∀ t, U.good (X.obj t)

structure Split (T A B C D : Type*) [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* A] [Abelian A] [Category* B] [Abelian B]
    [Category* C] [Abelian C] [Category* D] [Abelian D] extends Forker T where
  F : BiAdd A B D
  H : C ⥤ D
  lim : PreservesFiniteLimits H
  colim : PreservesFiniteColimits H
  U : Temper A
  V : Temper B
  exact₁ {y} : V.good y →
    PreservesFiniteLimits (F.right y) ∧ PreservesFiniteColimits (F.right y)

  exact₂ {x} : U.good x →
    PreservesFiniteLimits (F.left x) ∧ PreservesFiniteColimits (F.left x)

namespace Split

attribute [instance] lim colim

variable (p : Split T A B C D) {Y : T ⥤ B}

abbrev flip : Split T B A C D where
  toForker := p.toForker.flip
  F := p.F.flip
  H := p.H
  lim := p.lim
  colim := p.colim
  U := p.V
  V := p.U
  exact₁ := p.exact₂
  exact₂ := p.exact₁

def Q : Pull T C D := Pull.const (.ofHom p.c) p.H

def P (n : p.V.Calm Y) : Pull T A D where
  τ := .ofHom p.a
  F := (TMap.ofHom p.b).functor ⋙ Y ⋙ p.F.flip.toFunctor
  left t := (p.exact₁ (n (p.b t))).1
  right t := (p.exact₁ (n (p.b t))).2

lemma fixesP (n : p.V.Calm Y) {x} (h : p.Active x) : (p.P n).Fixes x := by
  refine ⟨h.left, fun t => ?_⟩
  have e : p.b t = p.b (t + x) := by rw [map_add, h.right, add_zero]
  have := isIso_homOfLE e
  exact inferInstanceAs (IsIso ((Y ⋙ p.F.flip.toFunctor).map (homOfLE e.le)))

lemma fixesQ {x : Cut T} (h : p.c x = x) : p.Q.Fixes x := Pull.const_fixes _ _ h

lemma slotP (n : p.V.Calm Y) (h : p.ActiveSlot S R) : (p.P n).Slot S R :=
  fun _ he => p.fixesP n (h _ he)

lemma slotQ (h : p.ActiveSlot S R) : p.Q.Slot S R :=
  fun _ he => p.fixesQ (h _ he).joint

lemma rigidP [LinearOrder ι] (n : p.V.Calm Y) (h : p.ActiveOn S I) :
    (p.P n).Rigid S I :=
  fun _ _ hi hj lt => p.fixesP n (h hi hj lt)

lemma rigidQ [LinearOrder ι] (h : p.ActiveOn S I) :
    p.Q.Rigid S I :=
  fun _ _ hi hj lt => p.fixesQ (h hi hj lt).joint

lemma pinsP (n : p.V.Calm Y) (h : p.ActiveTo S I J) {j} (hj : j ∈ J) :
    (p.P n).Pins S I j :=
  fun _ hi => p.fixesP n (h hi hj)

lemma pinsQ (h : p.ActiveTo S I J) {j} (hj : j ∈ J) :
    p.Q.Pins S I j :=
  fun _ hi => p.fixesQ (h hi hj).joint

lemma P_move (n : p.V.Calm Y) (X : T ⥤ A) {s t} (f : s ⟶ t) :
    ((p.P n).u.obj X).map f =
      p.F.map (X.map (homOfLE (p.a.monotone' f.le))) (Y.map (homOfLE (p.b.monotone' f.le))) := by
  change p.F.map (𝟙 _) (Y.map (homOfLE (p.b.monotone' f.le))) ≫
    p.F.map (X.map (homOfLE (p.a.monotone' f.le))) (𝟙 _) = _
  simp [BiAdd.comp_map]

lemma Q_move (Z : T ⥤ C) {s t} (f : s ⟶ t) :
    (p.Q.u.obj Z).map f = p.H.map (Z.map (homOfLE (p.c.monotone' f.le))) :=
  Category.id_comp _

/-- Exterior product identification on diagrams. -/
structure Expo (X : T ⥤ A) (Y : T ⥤ B) (Z : T ⥤ C) where
  app (t : T) : p.F.obj (X.obj (p.a t)) (Y.obj (p.b t)) ≅ p.H.obj (Z.obj (p.c t))
  naturality {s t : T} (h : s ≤ t) :
    p.F.map (X.map (homOfLE (p.a.monotone' h))) (Y.map (homOfLE (p.b.monotone' h))) ≫
        (app t).hom = (app s).hom ≫ p.H.map (Z.map (homOfLE (p.c.monotone' h)))

/-- Exterior product identification on bundles. -/
abbrev Exb (X : Bundle S A) (Y : Bundle S B) (Z : Bundle S C) :=
  p.Expo X.obj Y.obj Z.obj

namespace Expo

attribute [reassoc] naturality
variable {p}

section

variable {X X' : T ⥤ A} {Y' : T ⥤ B} {Z Z' : T ⥤ C}
  (e : p.Expo X Y Z)

abbrev flip : p.flip.Expo Y X Z where
  app := e.app
  naturality := e.naturality

def spot {t x y z : T} (s : p.Spot t x y z) :
    p.F.obj (X.obj x) (Y.obj y) ≅ p.H.obj (Z.obj z) := by
  let h : (p.F.obj (X.obj (p.a t)) (Y.obj (p.b t)) ≅ p.H.obj (Z.obj (p.c t))) =
      (p.F.obj (X.obj x) (Y.obj y) ≅ p.H.obj (Z.obj z)) := by rw [s.left, s.right, s.joint]
  exact cast h (e.app t)

@[simp]
lemma spot_native (t : T) :
    e.spot (.native (t := t)) = e.app t := rfl

lemma flip_spot {t x y z : T} (s : p.Spot t x y z) : e.flip.spot s.flip = e.spot s := rfl

@[reassoc]
lemma spot_naturality {t t' x y z x' y' z' : T}
    (s : p.Spot t x y z) (s' : p.Spot t' x' y' z') (h : t ≤ t')
    (i : x ⟶ x') (j : y ⟶ y') (k : z ⟶ z') :
    p.F.map (X.map i) (Y.map j) ≫ (e.spot s').hom =
      (e.spot s).hom ≫ p.H.map (Z.map k) := by
  obtain ⟨rfl,rfl,rfl⟩ := s
  obtain ⟨rfl,rfl,rfl⟩ := s'
  exact e.naturality h


def iso (n : p.V.Calm Y) : (p.P n).u.obj X ≅ p.Q.u.obj Z :=
  NatIso.ofComponents e.app fun f => by
    rw [P_move, Q_move]
    exact e.naturality f.le

def ofIso {n : p.V.Calm Y} (i : (p.P n).u.obj X ≅ p.Q.u.obj Z) : p.Expo X Y Z where
  app := i.app
  naturality h := by
    have k := i.hom.naturality (homOfLE h)
    rw [P_move, Q_move] at k
    exact k

/-- Exteriority of a map. -/
def Square (d : p.Expo X' Y' Z') (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') : Prop :=
  ∀ t, p.F.map (f.app (p.a t)) (g.app (p.b t)) ≫ (d.app t).hom =
    (e.app t).hom ≫ p.H.map (h.app (p.c t))

/-- A leg (on the first branch, leaving spectator unchanged). -/
abbrev Leg (d : p.Expo X' Y Z') (f : X ⟶ X') (h : Z ⟶ Z') :=
  e.Square d f (𝟙 _) h


lemma leg_iff (d : p.Expo X' Y Z') (n : p.V.Calm Y) {f : X ⟶ X'} {h : Z ⟶ Z'} :
    e.Leg d f h ↔ (p.P n).u.map f ≫ (d.iso n).hom = (e.iso n).hom ≫ p.Q.u.map h :=
  ⟨fun k => by ext t; exact k t, fun k t => NatTrans.congr_app k t⟩

namespace Square

variable {e} {d : p.Expo X' Y' Z'} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
  (k : e.Square d f g h)
include k

lemma flip : e.flip.Square d.flip g f h := k

@[reassoc]
lemma app (t : T) : p.F.map (f.app (p.a t)) (g.app (p.b t)) ≫ (d.app t).hom =
    (e.app t).hom ≫ p.H.map (h.app (p.c t)) := k t

@[reassoc]
lemma spot {t x y z} (s : p.Spot t x y z) :
    p.F.map (f.app x) (g.app y) ≫ (d.spot s).hom =
      (e.spot s).hom ≫ p.H.map (h.app z) := by
  obtain ⟨rfl,rfl,rfl⟩ := s
  exact k t

lemma comp {X'' Y'' Z''} {d' : p.Expo X'' Y'' Z''} {f' g' h'}
    (k' : d.Square d' f' g' h') :
    e.Square d' (f ≫ f') (g ≫ g') (h ≫ h') := by
  intro t
  simp only [NatTrans.comp_app, BiAdd.map_comp, Category.assoc, k'.app,
    k.app_assoc, Functor.map_comp]

end Square
end

section

variable {X X' : Bundle S A} {V₀ : Bundle S B} {Z Z' : Bundle S C}
  (e : p.Exb X V₀ Z) (d : p.Exb X' V₀ Z') (n : p.V.Calm V₀.obj)

def coinc : Coinc (p.P n) p.Q X Z := ⟨e.iso n⟩

def ofCoinc {n : p.V.Calm V₀.obj} (i : Coinc (p.P n) p.Q X Z) : p.Exb X V₀ Z :=
  ofIso i.toIso

lemma coinc_ofCoinc {n : p.V.Calm V₀.obj} (i : Coinc (p.P n) p.Q X Z) :
    (ofCoinc i).coinc n = i := rfl

def slot (a : p.ActiveSlot S R) : p.Expo (X.slot R) V₀.obj (Z.slot R) :=
  ofIso ((e.coinc n).slot (p.slotP n a) (p.slotQ a))

lemma π_slot (a : p.ActiveSlot S R) :
    e.Leg (e.slot n a) (X.π R) (Z.π R) :=
  (e.leg_iff _ n).mpr ((e.coinc n).π_slot (p.slotP n a) (p.slotQ a))

/-- An exterior arrow on slot `R`. -/
def Keeps (f : On R X X') (h : On R Z Z') : Prop :=
  ∀ (n : p.V.Calm V₀.obj) (a : p.ActiveSlot S R),
    (p.P n).u.map (f.ar R .refl) ≫
        ((d.coinc n).slot (p.slotP n a) (p.slotQ a)).hom =
      ((e.coinc n).slot (p.slotP n a) (p.slotQ a)).hom ≫ p.Q.u.map (h.ar R .refl)


lemma keeps_iff (a : p.ActiveSlot S R) (f : On R X X') (h : On R Z Z') :
    e.Keeps d f h ↔ (e.slot n a).Leg (d.slot n a) (f.ar R .refl) (h.ar R .refl) :=
  (show _ ↔ (p.P n).u.map (f.ar R .refl) ≫ ((d.slot n a).iso n).hom =
      ((e.slot n a).iso n).hom ≫ p.Q.u.map (h.ar R .refl)
    from ⟨fun k => k n a, fun k _ _ => k⟩).trans ((e.slot n a).leg_iff _ n).symm

end

end Expo
end Split
end BSD.P4.Maneuver

end
end OAI.NumberTheory.BirchSwinnertonDyer
