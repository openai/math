module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Canvas
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Unroll a cube at one axis

Fixing the first coordinate at L, M and R gives a diagram of cubes on one
fewer axis. We can also assemble such a diagram into a cube with one more
axis.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}
variable {k : ℕ}

def widen (i : Fin (k+1)) : Peg × Tri k ⥤ Tri (k+1) where
  obj p := (pin i p.1).obj p.2
  map f := homOfLE (by
    intro j; cases j using i.succAboveCases
    · simpa using f.1.le
    · rename_i j; simpa using f.2.le j)
  map_id _ := rfl
  map_comp _ _ := rfl

def narrow (i : Fin (k+1)) : Tri (k+1) ⥤ Peg × Tri k :=
  (Monotone.functor (f := fun x : Tri (k+1) => x.c i) (by intro x y h; exact h i)).prod' (project i.succAbove)

theorem widen_narrow (i : Fin (k+1)) : widen i ⋙ narrow i = 𝟭 _ := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨a,x⟩
    exact Prod.ext (pin_here i a x) (Grid.ext (funext (pin_there i a x)))
  · intros; rfl

theorem narrow_widen (i : Fin (k+1)) : narrow i ⋙ widen i = 𝟭 _ := by
  apply gridExt; intro x j
  change ((pin i (x.c i)).obj ((project _).obj x)).c j = x.c j
  cases j using i.succAboveCases <;> simp


variable {T : Type*} [Category* T]

def unwind (i : Fin (k+1)) (p : Tri (k+1) ⥤ T) : Peg ⥤ Tri k ⥤ T :=
  Functor.curry.obj (widen i ⋙ p)

def wind (i : Fin (k+1)) (q : Peg ⥤ Tri k ⥤ T) : Tri (k+1) ⥤ T :=
  narrow i ⋙ Functor.uncurry.obj q

@[simp] theorem unwind_wind (i : Fin (k+1)) (q : Peg ⥤ Tri k ⥤ T) :
    unwind i (wind i q) = q := by
  rw [unwind, wind, ← Functor.assoc, widen_narrow, Functor.id_comp,
    Functor.curry_obj_uncurry_obj]

@[simp] theorem wind_unwind (i : Fin (k+1)) (p : Tri (k+1) ⥤ T) :
    wind i (unwind i p) = p := by
  rw [wind, unwind, Functor.uncurry_obj_curry_obj, ← Functor.assoc,
    narrow_widen, Functor.id_comp]

theorem unwind_inj (i : Fin (k+1)) : Function.Injective (unwind (T := T) i) :=
  Function.LeftInverse.injective (wind_unwind i)

theorem unwind_obj (i : Fin (k+1)) (p : Tri (k+1) ⥤ T) (a) :
    (unwind i p).obj a = pin i a ⋙ p := rfl

theorem unwind_face (i : Fin (k+2)) (j : Fin (k+1)) (p : Tri (k+2) ⥤ T) (a) :
    unwind (j.predAbove i) (pin (i.succAbove j) a ⋙ p) =
      unwind i p ⋙ (Functor.whiskeringLeft ..).obj (pin j a) := by
  have e : widen (j.predAbove i) ⋙ pin (i.succAbove j) a =
      (𝟭 Peg).prod (pin j a) ⋙ widen i := by
    apply gridExt
    rintro ⟨b,x⟩ z
    exact congrArg (fun w => w.c z) (Functor.congr_obj (pin_swap i j b a) x).symm
  rw [unwind, ← Functor.assoc, e]; rfl

theorem sharp_of_unwind (i : Fin (k+1)) {p : Tri (k+1) ⥤ C}
    (hb : ∀ a, A.Sharp ((unwind i p).obj a))
    (hs : ∀ x, A.Trail ((unwind i p).flip.obj x)) :
    A.Sharp p := by
  intro j f h
  cases j using i.succAboveCases
  · obtain ⟨x,rfl⟩ := h.rail
    exact hs x
  · rename_i j
    let g := f ⋙ project i.succAbove
    have hg : Line j g := {
      here := h.here
      there := fun z hz => h.there (i.succAbove z) (fun e => hz (Fin.succAbove_right_injective e))
    }
    have e : f = g ⋙ pin i ((f.obj L).c i) := by
      apply gridExt
      intro a z
      cases z using i.succAboveCases
      · simp; exact h.there _ (Fin.ne_succAbove i j) a L
      · simp [g]
    rw [e]; exact hb _ hg

/-! ### Prism for a natural short sequence -/

structure Braid (A : Aces C) (B : Aces D) where
  q : Peg ⥤ C ⥤ D
  ok (a : Peg) : A.OK B (q.obj a)
  trail (x : C) : B.Trail (q.flip.obj x)

namespace Braid

variable (b : Braid A B)

/-- Prism plan before winding. -/
def board (k) : Peg ⥤ Tri k ⥤ A.Tube k ⥤ D :=
  b.q ⋙ Functor.whiskeringRight (A.Tube k) C D ⋙
    (Functor.whiskeringLeft ..).obj (plan (𝟭 (A.Tube k)))

/-- Plan eval commutes with unwind. -/
def focus {I : Type*} [Category* I] (Q : Peg ⥤ Tri k ⥤ I ⥤ D) (x : I) : Peg ⥤ Tri k ⥤ D :=
  Q ⋙ (Functor.whiskeringRight ..).obj ((evaluation ..).obj x)

theorem sharp_plan {I : Type*} [Category* I] (i : Fin (k+1))
    (Q : Peg ⥤ Tri k ⥤ I ⥤ D) (x : I)
    (hb : ∀ a, B.Sharp ((focus Q x).obj a))
    (hs : ∀ v, B.Trail ((focus Q x).flip.obj v)) :
    B.Sharp ((wind i Q).flip.obj x) := by
  have e : unwind i ((wind i Q).flip.obj x) = focus Q x := by
    change focus (unwind i (wind i Q)) x = _
    rw [unwind_wind]
  apply sharp_of_unwind i
  · rwa [e]
  · rwa [e]

/-- Add an axis given by a natural short sequence. -/
def box (i : Fin (k+1)) : A.Tube k ⥤ B.Tube (k+1) :=
  mount B (wind i (b.board k)).flip fun x =>
    sharp_plan i _ x (fun a => x.sharp.map (b.ok a)) (fun v => b.trail (x.val.obj v))

theorem plan_box (i : Fin (k+1)) : unwind i (plan (b.box i)) = b.board k :=
  unwind_wind i (b.board k)

theorem face_here (i : Fin (k+1)) (a) :
    b.box i ⋙ B.face i a = (b.ok a).on k := by
  apply plan_ext
  rw [face_plan, ← unwind_obj, plan_box]; rfl

theorem prep {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J) (i : Fin (k+1))
    (G : J ⥤ B.Tube (k+1)) :
    unwind i (plan (F ⋙ G)) =
    unwind i (plan G) ⋙ (Functor.whiskeringRight ..).obj
      ((Functor.whiskeringLeft ..).obj F) := rfl

theorem face_there (i : Fin (k+2)) (j : Fin (k+1)) (a) :
    b.box i ⋙ B.face (i.succAbove j) a =
    A.face j a ⋙ b.box (j.predAbove i) := by
  apply plan_ext; apply unwind_inj (j.predAbove i)
  rw [face_plan, unwind_face, prep, plan_box, plan_box]; rfl

theorem face_succ (j : Fin (k+1)) (a) :
    b.box 0 ⋙ B.face j.succ a = A.face j a ⋙ b.box 0 := by
  simpa using b.face_there 0 j a

def walk {F G H : C ⥤ D} (hf : A.OK B F) (hg : A.OK B G) (hh : A.OK B H)
    (i : F ⟶ G) (p : G ⟶ H) (he : ∀ x, B.short (i.app x) (p.app x)) : Braid A B where
  q := Peg.walk i p
  ok := by
    rintro (_|_|_)
    · exact hf
    · exact hg
    · exact hh
  trail := he

end BSD.P6.PathMark.Aces.Braid
end
end

/-!
# Additivity in rational cube K-theory

A pointwise short sequence of functors gives the prism an extra horizontal
axis. Subtracting degeneracies at its two outer faces normalizes the prism and
yields `additivity`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}
open CategoryTheory.Limits
variable {k : ℕ} {d : ℤ}

/-- Chosen zero with degenerate shorts. -/
structure Null (B : Aces D) where
  obj : D
  zero : IsZero obj
  lhs (x) : B.short (𝟙 x) (zero.from_ x)
  rhs (x) : B.short (zero.to_ x) (𝟙 x)

namespace Null

variable (o : Null B)

theorem short : B.short (𝟙 o.obj) (𝟙 o.obj) := by
  have h := o.lhs o.obj
  rw [o.zero.from_eq (𝟙 _)] at h; exact h

theorem ok (A : Aces C) : A.OK B ((Functor.const C).obj o.obj) :=
  fun _ _ _ _ _ _ => o.short

def tube (k) : B.Tube k := ⟨(Functor.const _).obj o.obj, fun _ _ _ => o.short⟩

theorem on_ok : (o.ok A).on k = (Functor.const _).obj (o.tube k) := rfl

theorem push_ok {x} (hx : Nice d x) : push ((o.ok A).on k) x = 0 := by
  rw [on_ok, hx.grade.push_const, hx.cured.1, zero_smul]

@[simp] theorem map_ok (x : A.K d) : (o.ok A).map x = 0 := by
  obtain ⟨x,rfl⟩ := ink_rep x
  rw [OK.map_ink, ← map_zero (ink (A := B) (d := d))]
  congr 1; apply Subtype.ext; funext
  exact o.push_ok (x.property.1 _)


def left {F} (hf : A.OK B F) : Braid A B :=
  Braid.walk hf hf (o.ok A) (𝟙 _)
    { app := fun _ => o.zero.from_ _, naturality := fun _ _ _ => o.zero.eq_of_tgt _ _ }
    (fun _ => o.lhs _)

def right {F} (hf : A.OK B F) : Braid A B :=
  Braid.walk (o.ok A) hf hf
    { app := fun _ => o.zero.to_ _, naturality := fun _ _ _ => o.zero.eq_of_src _ _ }
    (𝟙 _) (fun _ => o.rhs _)

end Null

namespace Braid

variable (b : Braid A B)

def prism (x : A.Canvas) : B.Canvas
  | 0 => 0
  | k+1 => push (b.box 0) (x k)

theorem bottom (x : A.Canvas) (a k) :
    push (B.face 0 a) (b.prism x (k+1)) = (b.ok a).draft x k := by
  rw [prism, push_push, face_here]; rfl

theorem side {x} (hx : x ∈ A.tone d) (i : Fin k) (a) (ha : a ≠ M) :
    push (B.face i.succ a) (b.prism x (k+1)) = 0 := by
  cases k
  · exact Fin.elim0 i
  · rw [prism, push_push, face_succ, ← push_push, (hx (_+1)).side i a ha, map_zero]

theorem grade {x} (hx : x ∈ A.tone d) (k : ℕ) :
    At (d+1-k) (b.prism x k) := by
  cases k
  · exact At.zero
  · simp; exact (hx _).grade.push _

theorem cured {x} (hx : x ∈ A.tone d) (k) : Cured (b.prism x k) := by
  cases k
  · exact Cured.zero
  · exact (hx _).cured.push _

theorem cut_prism (x : A.Canvas) (k) :
    cut (b.prism x (k+2)) =
    (b.ok M).draft x (k+1) - push (b.box 0) (cut (x (k+1))) := by
  rw [cut_apply, Fin.sum_univ_succ, bottom, cut_apply, map_sum]
  simp [prism, push_push, face_succ, sub_eq_add_neg]

theorem δ_prism (x : A.lap d) : δ (b.prism x) = (b.ok M).draft x := by
  funext k; rw [δ_apply]
  cases k with
  | zero =>
    rw [cut_apply, Fin.sum_univ_succ, bottom]
    simp [prism]
  | succ k =>
    have h : δ x.val = 0 := x.property.2
    have e := congrFun h k
    rw [δ_apply, Pi.zero_apply, add_comm, add_eq_zero_iff_eq_neg] at e
    rw [cut_prism, e, prism, ← push_bd]
    simp

/-- Additivity along a natural short exact sequence. -/
theorem additivity (o : Null B) (x : A.K d) :
    (b.ok M).map x = (b.ok L).map x + (b.ok R).map x := by
  obtain ⟨x,rfl⟩ := ink_rep x
  rw [OK.map_ink, OK.map_ink, OK.map_ink, ← map_add, ink_eq]
  let l := o.left (b.ok L)
  let r := o.right (b.ok R)
  refine ⟨b.prism x - (l.prism x + r.prism x), ?_, ?_⟩
  · have hx := x.property.1
    intro k; rw [Pi.sub_apply, Pi.add_apply]
    refine ⟨(b.grade hx k).sub ((l.grade hx k).add (r.grade hx k)),
      (b.cured hx k).sub ((l.cured hx k).add (r.cured hx k)), ?_⟩
    cases k
    · trivial
    · rename_i k; intro i a ha
      rw [map_sub, map_add]
      cases i using Fin.cases with
      | succ i => simp [side _ hx i a ha]
      | zero =>
        rw [bottom, bottom, bottom]
        cases a
        · have h : (r.ok L).draft x k = 0 := o.push_ok (hx k)
          rw [h, add_zero]; exact sub_self _
        · contradiction
        · have h : (l.ok R).draft x k = 0 := o.push_ok (hx k)
          rw [h, zero_add]; exact sub_self _
  · rw [map_sub, map_add, δ_prism, δ_prism, δ_prism]
    rfl

end Braid

theorem additivity (o : Null B) {F G H} (hf : A.OK B F) (hg : A.OK B G) (hh : A.OK B H)
    (i : F ⟶ G) (p : G ⟶ H) (he : ∀ x, B.short (i.app x) (p.app x)) (x : A.K d) :
    hg.map x = hf.map x + hh.map x :=
  (Braid.walk hf hg hh i p he).additivity o x

end BSD.P6.PathMark.Aces
end
end

end OAI.NumberTheory.BirchSwinnertonDyer
