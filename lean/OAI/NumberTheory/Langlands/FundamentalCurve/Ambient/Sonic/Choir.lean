module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Sonic.Voice
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens.LensRoof

/-!
The joint site of a family of voices and action of matched shifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

namespace Sonic

open Function Opposite Limits

variable {k l : Type} [Field k] [Field l]
variable {D : Display k} {E : Display l}
variable {C : Type 2} [Category.{1} C]

variable {q : C ⥤ E.Sh}

/-- A family of voices. -/
structure Choir (q : C ⥤ E.Sh) where
  I : Type
  b : I → Voice q

namespace Choir

variable (N : Choir q)

/-- All tests of all voices, labeled by base. -/
inductive Slot : Aff l → Type 1 where
  | mk (i : N.I) (X : (N.b i).D.Test) : Slot ((N.b i).e.obj X.base)

def tag {P} : N.Slot P → Pulse q P
  | .mk i X => (N.b i).pulse X

/-- Union with all ambient arrows. -/
def site : Display l where
  Obj := N.Slot
  Arr x y := ((N.tag x).obj ⟶ (N.tag y).obj)
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  proj := Pulse.raw
  proj_id _ := Pulse.raw_id _
  proj_comp := Pulse.raw_comp

abbrev mark (X : N.site.Test) := N.tag X.data

/-- Realization of a choir test. -/
abbrev obj (X : N.site.Test) := (N.mark X).obj

/-- Inclusion of one voice. -/
abbrev add (i : N.I) : View (N.b i).e (N.b i).D N.site where
  data X := .mk i X
  map' := (N.b i).c.map
  id' := (N.b i).c.map_id
  comp' := (N.b i).c.map_comp
  base' := (N.b i).beat_map

lemma cases {P : N.site.Test → Prop}
    (h : ∀ (i : N.I) X, P ((N.add i).obj X)) : ∀ X, P X := by
  rintro ⟨_,⟨i,X⟩⟩; exact h i X

/-- An arrow, seen explicitly as an ambient arrow. -/
def arr {X Y : N.site.Test} (f : X ⟶ Y) : N.obj X ⟶ N.obj Y := f

lemma cart (i : N.I) {X Y : (N.b i).D.Test} {f : X ⟶ Y} (h : Cartesian f) :
    Cartesian ((N.add i).map f) := by
  intro Z g p e
  rw [(N.add i).base_map] at e
  exact (N.b i).cart (N.mark Z) h g p e

instance : IsSite N.site where
  hasLift := by
    refine N.cases ?_
    intro i X P
    obtain ⟨P,rfl⟩ := (N.b i).e.obj_bijective.2 P
    intro p hp
    obtain ⟨y,f,hf,e⟩ := IsSite.hasLift X ((N.b i).e.pull p) hp
    exact ⟨_, (N.add i).map f,N.cart i hf,by rw [(N.add i).base_map,e,(N.b i).e.map_pull]⟩

instance (i : N.I) : IsSiteView (N.add i) where
  vflat h := ⟨N.cart i h.cartesian,by rw [(N.add i).base_map]; exact h.flat⟩

instance (i : N.I) : IsDenseView (N.add i) where
  cover := by
    refine N.cases ?_
    intro j Y
    refine (N.add j).mapLocally ((N.b j).c.lift_roof ((N.b i).c.probes _) (𝟙 _)) ?_
    rintro _ f ⟨⟨X,p⟩,h,e⟩ Z g
    refine ⟨X,N.arr g ≫ h,p,?_⟩
    change (N.arr g ≫ h) ≫ p = N.arr g ≫ (N.b j).c.map f
    erw [Category.assoc]
    exact congrArg _ (e.trans (Category.comp_id _))
  full f := (N.b i).c.full f
  faithful _ _ h := (N.b i).c.faithful h

/-- Matched actions on all voices. -/
structure Conductor where
  F : C ⥤ C
  turn (i : N.I) : DisplayMap (N.b i).D (N.b i).D
  run (i : N.I) : Run (N.b i).p (turn i) F
  wave {A} : notes (q.obj A) → notes (q.obj (F.obj A))
  lock (i) {A} a :
    (N.b i).w.ring (F.obj A) ((run i).start a) = wave ((N.b i).w.ring A a)

namespace Conductor

variable {N} (s : N.Conductor) {A B : C}

def moved {P} : N.Slot P → N.Slot P
  | .mk i X => .mk i ((s.turn i).obj X)

abbrev up (X : N.site.Test) : N.site.Test := ⟨_,s.moved X.data⟩

def mate : (X : N.site.Test) → (N.obj X ⟶ s.F.obj A) → (N.obj (s.up X) ⟶ A)
  | ⟨_,.mk i _⟩ => (N.b i).c.mate (s.run i)

lemma bij (X : N.site.Test) : Bijective (s.mate (A := A) X) := by
  obtain ⟨_,i,_⟩ := X
  exact (N.b i).c.mate_bij (s.run i)

lemma nat (X) (a : N.obj X ⟶ s.F.obj A) (f : A ⟶ B) :
    s.mate X (a ≫ s.F.map f) = s.mate X a ≫ f := by
  obtain ⟨_,i,_⟩ := X
  exact (N.b i).c.mate_nat _ _ _

lemma hear (X) (a : N.obj X ⟶ s.F.obj A) (x : notes (q.obj A)) :
    (N.mark (s.up X)).hear (sub (q.map (s.mate X a)) x) =
    (N.mark X).hear (sub (q.map a) (s.wave x)) := by
  obtain ⟨_,i,Z⟩ := X
  obtain ⟨y,rfl⟩ := ((N.b i).w.ring A).surjective x
  change (N.b i).ring (𝟙 ((N.b i).c.obj ((s.turn i).obj Z))) (sub _ _) =
    (N.b i).ring (𝟙 ((N.b i).c.obj Z)) (sub _ _)
  erw [← s.lock i, ← (N.b i).ring_post, ← (N.b i).ring_post,
    Category.id_comp, Category.id_comp, (N.b i).ring_note,(N.b i).ring_note]
  exact (N.b i).c.val_start (s.run i) a y

def raise (X : N.site.Test) : N.obj X ⟶ s.F.obj (N.obj (s.up X)) :=
  ((s.bij X).2 (𝟙 _)).choose

lemma mate_raise (X) : s.mate X (s.raise X) = 𝟙 _ :=
  ((s.bij X).2 _).choose_spec

lemma hear_raise (X) x :
    (N.mark (s.up X)).hear x =
      (N.mark X).hear (sub (q.map (s.raise X)) (s.wave x)) := by
  rw [← s.hear,s.mate_raise,q.map_id,sub_id]

variable {X Y : N.site.Test}

def send (f : X ⟶ Y) : N.obj (s.up X) ⟶ N.obj (s.up Y) :=
  s.mate X (N.arr f ≫ s.raise Y)

lemma raise_send (f : X ⟶ Y) :
    s.raise X ≫ s.F.map (s.send f) = N.arr f ≫ s.raise Y :=
  (s.bij X).1 (by rw [s.nat,s.mate_raise,Category.id_comp]; rfl)

abbrev map : DisplayMap N.site N.site where
  data X := (s.up X).data
  map' := s.send
  map_id' X := by
    change s.mate X (𝟙 (N.obj X) ≫ _) = 𝟙 _
    rw [Category.id_comp,s.mate_raise]
  map_comp' {X Y Z} f g := by
    change s.mate X ((N.arr f ≫ N.arr g) ≫ _) = s.send f ≫ s.send g
    rw [Category.assoc,← s.raise_send g,← Category.assoc,s.nat]
    rfl
  base_map' {X Y} f := by
    apply Pulse.raw_eq
    intro b
    change (N.mark (s.up X)).hear (sub (q.map (s.send f)) b) =
      coeff (Pulse.raw (N.arr f)) ((N.mark (s.up Y)).hear b)
    rw [send,s.hear,q.map_comp,sub_comp,Pulse.raw_acts,← s.hear_raise]
