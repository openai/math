module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Mono
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Short sequences in categories

An `Aces` structure singles out pairs of composable arrows as short sequences.
An `OK` functor preserves the chosen pairs.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark

/-- Predicate of short exactness. No axioms. -/
structure Aces (C : Type 1) [Category.{0} C] where
  short {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop

namespace Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}

/-- Functor preserving shorts. -/
def OK (A : Aces C) (B : Aces D) (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃i : X ⟶ Y⦄ ⦃p : Y ⟶ Z⦄, A.short i p → B.short (F.map i) (F.map p)

theorem ok_id (A : Aces C) : A.OK A (𝟭 C) := fun _ _ _ _ _ h => h

theorem OK.comp {F : C ⥤ D} {G : D ⥤ E} (hf : A.OK B F) (hg : B.OK S G) :
    A.OK S (F ⋙ G) := fun _ _ _ _ _ h => hg (hf h)

def pull (B : Aces D) (F : C ⥤ D) : Aces C where
  short i p := B.short (F.map i) (F.map p)

inductive Peg | L | M | R deriving DecidableEq

export Peg (L M R)

namespace Peg

def idx : Peg → ℕ | L => 0 | M => 1 | R => 2

instance : Preorder Peg := .lift idx

def lm : L ⟶ M := homOfLE (show 0 ≤ 1 by decide)
def mr : M ⟶ R := homOfLE (show 1 ≤ 2 by decide)


instance : Finite Peg := Finite.of_injective
  (fun a => (⟨idx a, by cases a <;> decide⟩ : Fin 3))
  (by rintro (_|_|_) (_|_|_) <;> simp [idx])

@[elab_as_elim] theorem paths {motive : ∀ a b : Peg, (a ⟶ b) → Prop} {a b} (f : a ⟶ b)
    (id : ∀ i, motive _ _ (𝟙 i)) (lm : motive _ _ lm) (mr : motive _ _ mr)
    (long : motive _ _ (Peg.lm ≫ Peg.mr)) :
    motive a b f := by
  cases a <;> cases b
  exacts [id _, lm, long, (Nat.not_succ_le_zero _ f.le).elim, id _, mr,
    (Nat.not_succ_le_zero _ f.le).elim, (Nat.not_succ_le_self 1 f.le).elim, id _]

def choose {T : Type*} (x y z : T) : Peg → T
  | L => x
  | M => y
  | R => z

variable {T : Type*} [Category* T] {X Y Z : T}

def send (i : X ⟶ Y) (p : Y ⟶ Z) : (a b : Peg) → (a ⟶ b) →
    (choose X Y Z a ⟶ choose X Y Z b)
  | L, L, _ => 𝟙 X
  | L, M, _ => i
  | L, R, _ => i ≫ p
  | M, M, _ => 𝟙 Y
  | M, R, _ => p
  | R, R, _ => 𝟙 Z
  | M, L, f => (Nat.not_succ_le_zero _ f.le).elim
  | R, L, f => (Nat.not_succ_le_zero _ f.le).elim
  | R, M, f => (Nat.not_succ_le_self 1 f.le).elim

def walk (i : X ⟶ Y) (p : Y ⟶ Z) : Peg ⥤ T where
  obj := choose X Y Z
  map := send i p _ _
  map_id := by rintro (_|_|_) <;> rfl
  map_comp := by
    intro a b c f g
    have h : idx a ≤ idx b := f.le
    have k : idx b ≤ idx c := g.le
    cases a <;> cases b <;> simp [idx] at h <;> cases c <;> simp [idx] at k <;>
      simp [send, choose]

theorem walk_eta (f : Peg ⥤ T) : walk (f.map lm) (f.map mr) = f := by
  apply Functor.hext
  · rintro (_|_|_) <;> rfl
  · intro a b g
    cases g using paths with
    | id => simp only [CategoryTheory.Functor.map_id]; cases a <;> rfl
    | lm => rfl
    | mr => rfl
    | long => rw [Functor.map_comp, Functor.map_comp]; rfl

theorem walk_comp {S : Type*} [Category* S] (F : T ⥤ S) (i : X ⟶ Y) (p : Y ⟶ Z) :
    walk i p ⋙ F = walk (F.map i) (F.map p) :=
  (walk_eta (walk i p ⋙ F)).symm

/-- Give a map of triples from a component family; only two squares needed. -/
def lift {f g : Peg ⥤ T} (h : ∀ a, f.obj a ⟶ g.obj a)
    (hl : f.map lm ≫ h M = h L ≫ g.map lm)
    (hr : f.map mr ≫ h R = h M ≫ g.map mr) :
    f ⟶ g where
  app := h
  naturality := by
    intro a b i
    cases i using paths with
    | id => simp
    | lm => exact hl
    | mr => exact hr
    | long => rw [Functor.map_comp, Functor.map_comp, Category.assoc, hr,
        ← Category.assoc, hl, Category.assoc]

end Peg

/-- Shortness viewed on Peg diagrams. -/
def Trail (A : Aces C) (p : Peg ⥤ C) : Prop := A.short (p.map Peg.lm) (p.map Peg.mr)

theorem OK.trail {F : C ⥤ D} (hf : A.OK B F) {p} (hp : A.Trail p) :
    B.Trail (p ⋙ F) := hf hp

theorem ok_of_trail {F : C ⥤ D} (h : ∀ p, A.Trail p → B.Trail (p ⋙ F)) : A.OK B F :=
  fun _ _ _ i p => h (Peg.walk i p)

def ofTrail (P : (Peg ⥤ C) → Prop) : Aces C where
  short i p := P (Peg.walk i p)

@[simp] theorem ofTrail_iff (P : (Peg ⥤ C) → Prop) (p) :
    (ofTrail P).Trail p ↔ P p := by
  simp [Trail, ofTrail, Peg.walk_eta]

/-- Finitely many objects and shorts. No limit on number of arrows. -/
def Few (A : Aces C) : Prop := Finite C ∧ { p | A.Trail p }.Finite

/-- Product, with minimal shorts to make sections OK each way. -/
def duo (A : Aces C) (B : Aces D) : Aces (C × D) :=
  ofTrail fun p =>
    (∃ q Y, A.Trail q ∧ q ⋙ Prod.sectL C Y = p) ∨
    (∃ q X, B.Trail q ∧ q ⋙ Prod.sectR X D = p)

theorem sectL (A : Aces C) (B : Aces D) (Y) :
    A.OK (A.duo B) (Prod.sectL C Y) :=
  ok_of_trail fun p hp => (ofTrail_iff _ _).mpr (.inl ⟨p,Y,hp,rfl⟩)

theorem sectR (A : Aces C) (B : Aces D) (X) :
    B.OK (A.duo B) (Prod.sectR X D) :=
  ok_of_trail fun p hp => (ofTrail_iff _ _).mpr (.inr ⟨p,X,hp,rfl⟩)

theorem ok_duo {F : C × D ⥤ E} (hl : ∀ Y, A.OK S (Prod.sectL C Y ⋙ F))
    (hr : ∀ X, B.OK S (Prod.sectR X D ⋙ F)) :
    (A.duo B).OK S F := by
  apply ok_of_trail
  intro p hp
  rcases (ofTrail_iff _ _).mp hp with ⟨q,Y,hq,rfl⟩|⟨q,X,hq,rfl⟩
  · exact (hl Y).trail hq
  · exact (hr X).trail hq

variable {W : Type 1} [Category.{0} W] {H : Aces W}

open scoped CategoryTheory.Prod

theorem sectL_prod (F : C ⥤ E) (G : D ⥤ W) (Y) :
    Prod.sectL C Y ⋙ F.prod G = F ⋙ Prod.sectL E (G.obj Y) := by
  refine Functor.hext (fun _ => rfl) ?_
  intro x y f
  change (F.map f ×ₘ G.map (𝟙 Y)) ≍ (F.map f ×ₘ 𝟙 (G.obj Y))
  rw [G.map_id]

theorem sectR_prod (F : C ⥤ E) (G : D ⥤ W) (X) :
    Prod.sectR X D ⋙ F.prod G = G ⋙ Prod.sectR (F.obj X) W := by
  refine Functor.hext (fun _ => rfl) ?_
  intro x y f
  change (F.map (𝟙 X) ×ₘ G.map f) ≍ (𝟙 (F.obj X) ×ₘ G.map f)
  rw [F.map_id]

theorem OK.prod {F : C ⥤ E} {G : D ⥤ W} (hf : A.OK S F) (hg : B.OK H G) :
    (A.duo B).OK (S.duo H) (F.prod G) := by
  apply ok_duo
  · intro Y; rw [sectL_prod]; exact hf.comp (sectL ..)
  · intro X; rw [sectR_prod]; exact hg.comp (sectR ..)

end Aces
end BSD.P6.PathMark
end
end

/-!
# Exact cubes

A `Tube` is a diagram whose coordinates take the values L, M and R. The two
arrows on each axis-parallel line must form a short sequence.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}

abbrev Tri := Grid Peg

variable {m n k : ℕ}

/-- Axis-parallel line. -/
structure Line (i : Fin k) (f : Peg ⥤ Tri k) : Prop where
  here (a) : (f.obj a).c i = a
  there (j) (h : j ≠ i) (a b) : (f.obj a).c j = (f.obj b).c j

theorem Line.pin {j : Fin k} {f} (h : Line j f) (i : Fin (k+1)) (p : Peg) :
    Line (i.succAbove j) (f ⋙ pin i p) where
  here _ := by simp [h.here]
  there z hz a b := by
    cases z using i.succAboveCases
    · simp
    · rename_i z
      simpa only [Functor.comp_obj, pin_there] using
        h.there z (fun e => hz (congrArg _ e)) a b

/-- Through a point on remaining axes. -/
def rail (i : Fin (k+1)) (x : Tri k) : Peg ⥤ Tri (k+1) :=
  Monotone.functor (f := fun a => (pin i a).obj x) (by
    intro a b h j; cases j using i.succAboveCases
    · simpa
    · simp)

theorem rail_line (i : Fin (k+1)) (x) : Line i (rail i x) where
  here a := pin_here ..
  there j h a b := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    exact (pin_there ..).trans (pin_there ..).symm


theorem Line.rail {i : Fin (k+1)} {f} (h : Line i f) : ∃ x, f = rail i x := by
  refine ⟨(project i.succAbove).obj (f.obj L), gridExt ?_⟩
  intro a j
  cases j using i.succAboveCases
  · exact (h.here a).trans (pin_here ..).symm
  · exact (h.there _ (Fin.succAbove_ne _ _) a L).trans
      (pin_there i a ((project i.succAbove).obj (f.obj L)) _).symm

/-- Exactness of a cube. -/
def Sharp (A : Aces C) (p : Tri k ⥤ C) : Prop :=
  ∀ ⦃i : Fin k⦄ ⦃f⦄, Line i f → A.Trail (f ⋙ p)

theorem Sharp.pin {p : Tri (k+1) ⥤ C} (h : A.Sharp p) (i a) : A.Sharp (pin i a ⋙ p) :=
  fun _ _ hf => h (hf.pin i a)

theorem Sharp.map {p : Tri k ⥤ C} (h : A.Sharp p) {F} (hF : A.OK B F) :
    B.Sharp (p ⋙ F) := fun _ _ hf => hF.trail (h hf)

/-- Category of exact cubes. Hom: natural transformations of the diagrams. -/
@[ext] structure Tube (A : Aces C) (k : ℕ) where
  val : Tri k ⥤ C
  sharp : A.Sharp val

instance : Category (A.Tube k) where
  Hom X Y := X.val ⟶ Y.val
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

def exposeTube (A : Aces C) (k) : A.Tube k ⥤ (Tri k ⥤ C) where
  obj x := x.val
  map f := f

theorem tubeEmb : Emb (exposeTube A k) where
  obj _ _ := Tube.ext
  arr h := h

variable {I : Type*} [Category* I]

/-- Land in exact cubes. -/
def mount (A : Aces C) (F : I ⥤ (Tri k ⥤ C)) (h : ∀ x, A.Sharp (F.obj x)) :
    I ⥤ A.Tube k where
  obj x := ⟨_,h x⟩
  map f := F.map f
  map_id x := F.map_id x
  map_comp f g := F.map_comp f g

def tubeEval (A : Aces C) (x : Tri k) : A.Tube k ⥤ C :=
  exposeTube A k ⋙ (evaluation ..).obj x

/-- Push exact cubes. -/
def OK.on {F} (h : A.OK B F) (k) : A.Tube k ⥤ B.Tube k :=
  mount B (exposeTube A k ⋙ (Functor.whiskeringRight ..).obj F)
    (fun x => x.sharp.map h)

/-- Face restriction. -/
def face (A : Aces C) (i : Fin (k+1)) (a : Peg) : A.Tube (k+1) ⥤ A.Tube k :=
  mount A (exposeTube A (k+1) ⋙ (Functor.whiskeringLeft ..).obj (pin i a))
    (fun x => x.sharp.pin i a)

theorem on_id (A : Aces C) (k) : (ok_id A).on k = 𝟭 _ := rfl

theorem OK.on_comp {F G} (hf : A.OK B F) (hg : B.OK S G) (k) :
    (hf.comp hg).on k = hf.on k ⋙ hg.on k := rfl

theorem OK.on_face {F} (hf : A.OK B F) (i : Fin (k+1)) (a) :
    hf.on _ ⋙ B.face i a = A.face i a ⋙ hf.on _ := rfl

@[simp] theorem on_val {F} (hf : A.OK B F) (X : A.Tube k) :
    ((hf.on _).obj X).val = X.val ⋙ F := rfl

@[simp] theorem face_val (i a) (X : A.Tube (k+1)) :
    ((A.face i a).obj X).val = pin i a ⋙ X.val := rfl

theorem face_face (A : Aces C) (i : Fin (k+2)) (j : Fin (k+1)) (a b) :
    A.face i a ⋙ A.face j b =
    A.face (i.succAbove j) b ⋙ A.face (j.predAbove i) a :=
  tubeEmb.ext (congrArg
    (fun f => exposeTube A (k+2) ⋙ (Functor.whiskeringLeft ..).obj f)
    (pin_swap i j a b))

def plan (F : I ⥤ A.Tube k) : Tri k ⥤ I ⥤ C := (F ⋙ exposeTube A k).flip

theorem plan_ext {F G : I ⥤ A.Tube k} (e : plan F = plan G) : F = G :=
  tubeEmb.ext (congrArg (fun f => f.flip) e)

theorem face_plan (F : I ⥤ A.Tube (k+1)) (i a) :
    plan (F ⋙ A.face i a) = pin i a ⋙ plan F := rfl

/-! ### Zeroth axis -/

def bare (A : Aces C) : C ⥤ A.Tube 0 :=
  mount A (Functor.const _) (fun _ i => Fin.elim0 i)

def peel (A : Aces C) : A.Tube 0 ⥤ C := tubeEval A default

@[simp] theorem bare_peel (A : Aces C) : A.bare ⋙ A.peel = 𝟭 _ := rfl

theorem tri0ext {T : Type*} [Category* T] {F G : Tri 0 ⥤ T}
    (e : F.obj default = G.obj default) : F = G := by
  apply Functor.hext
  · intro x; rwa [Subsingleton.elim x default]
  · intro x y f
    obtain rfl : x = default := Subsingleton.elim ..
    obtain rfl : y = default := Subsingleton.elim ..
    rw [show f = 𝟙 _ from rfl, F.map_id, G.map_id, e]

theorem peel_ext {F G : I ⥤ A.Tube 0} (e : F ⋙ A.peel = G ⋙ A.peel) : F = G :=
  plan_ext (tri0ext e)

@[simp] theorem peel_bare (A : Aces C) : A.peel ⋙ A.bare = 𝟭 _ := peel_ext rfl

theorem OK.bare_on {F} (hf : A.OK B F) : A.bare ⋙ hf.on 0 = F ⋙ B.bare :=
  peel_ext rfl

end BSD.P6.PathMark.Aces
end
end

end OAI.NumberTheory.BirchSwinnertonDyer
