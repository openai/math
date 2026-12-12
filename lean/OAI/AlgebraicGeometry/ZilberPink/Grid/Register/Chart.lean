module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Pack
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

def ChartCompatibility (A B C : DigitWindows.PairedData) (e : B.X ≃ A.X × C.X) (i : A.W →+ B.W) (p : B.W →+ C.W) :=
  ∃ h : GoodChart e, A.tr B i = h.proj ∧ B.tr C p = h.incl

@[implicit_reducible] def Chart [M : World] (A B C : Wire) := ★ (B.X ≃ A.X × C.X)

namespace Chart

variable [M : World] {a : ★ Arena} {A B C : Wire}

@[implicit_reducible] def Honest (e : Chart A B C) (i : Hom A B) (p : Hom B C) : Prop :=
  ☆(ChartCompatibility A B C e i p)

@[implicit_reducible] def left (e : Chart A B C) (x : B.Register a) : A.Register a :=
  ☆(Arena.gradeQ e x)
@[implicit_reducible] def right (e : Chart A B C) (x : B.Register a) : C.Register a :=
  ☆(Arena.gradeK e x)

end Chart

class ChartKit (M : World) : Prop extends PackKit M where
  honest {A : Wire} {B : Wire} {C : Wire} {i : Hom A B} {p : Hom B C} : i.SES p → ∃ e : Chart A B C, e.Honest i p
  sum {a : ★ Arena} {A : Wire} {B : Wire} {C : Wire} (t : Temp) (e : Chart A B C) (x : B.Register a) :
    temp t (e.left x) + temp t (e.right x) = temp t x
  caps_split {a : ★ Arena} {A : Wire} {B : Wire} {C : Wire} {t : Temp}
    {e : Chart A B C} {i : Hom A B} {p : Hom B C} (h : e.Honest i p)
    (x : B.Register a) :
    x.Caps t → (e.left x).Caps t ∧ (e.right x).Caps t
  fee_left {a : ★ Arena} {A : Wire} {B : Wire} {C : Wire} {t : Temp}
    {e : Chart A B C} {i : Hom A B} {p : Hom B C} (h : e.Honest i p)
    (x : B.Register a) :
    x.Caps t → fee i (e.left x) x ≤ fee (.id B) x x
  fee_right {a : ★ Arena} {A : Wire} {B : Wire} {C : Wire} {t : Temp}
    {e : Chart A B C} {i : Hom A B} {p : Hom B C} (h : e.Honest i p)
    (x : B.Register a) :
    x.Caps t → fee p x (e.right x) ≤ fee (.id B) x x
  pull {a : ★ Arena} {A : Wire} {B : Wire} {C : Wire} {E : Wire}
    {e : Chart A B C} {i : Hom A B} {p : Hom B C} (h : e.Honest i p)
    (f : Hom E A) (x : B.Register a) (y : E.Register a) :
    fee f y (e.left x) ≤ fee (i.comp f) y x
  push {a : ★ Arena} {A : Wire} {B : Wire} {C : Wire} {E : Wire}
    {e : Chart A B C} {i : Hom A B} {p : Hom B C} (h : e.Honest i p)
    (f : Hom C E) (x : B.Register a) (y : E.Register a) :
    fee f (e.right x) y ≤ fee (f.comp p) x y

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Arena DigitWindows.PairedData in
theorem ChartKit.event : ∀ᵂ M, ChartKit M := by
  eventually M =>
  refine' { toPackKit := ‡PackKit.event, .. }
  all_goals transfer

  · intro A B C i p h
    obtain ⟨e,k,u,v⟩ := exists_goodChart_of_exact (B.tr C p) (A.tr B i)
      ((injective_tr ..).mpr h.2.2) ((surjective_tr ..).mpr h.1) (exact_tr _ _ _ h.2.1)
    exact ⟨e,k,v.symm,u.symm⟩
  · intro a A B C t e x
    rw [width_congr e,width_prod]
    linarith [grade_length e x]
  · intros a A B C t e i p h x hx
    obtain ⟨g,_,_⟩ := h
    exact ⟨hx.gradeQ g,hx.gradeK g⟩
  · intros a A B C t e i p h x hx
    obtain ⟨g,l,_⟩ := h
    rw [l,tr_id]; exact defect_gradeQ_in g hx
  · intros a A B C t e i p h x hx
    obtain ⟨g,_,r⟩ := h
    rw [r,tr_id]; exact defect_gradeK_out g hx

  · intro a A B C E e i p h f x y
    obtain ⟨g,l,_⟩ := h
    rw [tr_comp,l]
    exact defect_gradeQ_out e x y (E.tr A f)
  · intro a A B C E e i p h f x y
    obtain ⟨g,_,r⟩ := h
    rw [tr_comp,r]
    exact defect_gradeK_in g y x (C.tr E f)

variable [M : World] [Arith M] [ChartKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire}
variable {e : Chart A B C} {i : Hom A B} {p : Hom B C} {x : B.Register a}

namespace Live
variable {E : Wire} {y : E.Register a}

lemma free_left (l : Live ρ t x) (h : e.Honest i p) : Free ρ i (e.left x) x :=
  .of_le (ChartKit.fee_left h x l.caps) l.free

lemma free_right (l : Live ρ t x) (h : e.Honest i p) : Free ρ p x (e.right x) :=
  .of_le (ChartKit.fee_right h x l.caps) l.free

lemma free_to_left (l : Live ρ t x) (h : e.Honest i p) (f : Hom E A) :
    Free ρ f y (e.left x) ↔ Free ρ (i.comp f) y x :=
  ⟨(l.free_left h).comp,.of_le (ChartKit.pull h f x y)⟩

lemma free_from_right (l : Live ρ t x) (h : e.Honest i p) (f : Hom C E) :
    Free ρ f (e.right x) y ↔ Free ρ (f.comp p) x y :=
  ⟨fun q => q.comp (l.free_right h), .of_le (ChartKit.push h f x y)⟩

lemma left (l : Live ρ t x) (h : e.Honest i p) : Live ρ t (e.left x) := by
  refine ⟨(ChartKit.caps_split h _ l.caps).1, ?_, ?_⟩ <;> rw [l.free_to_left h]
  · simpa using l.free_left h
  · simpa using l.free_neg.comp (l.free_left h)

lemma right (l : Live ρ t x) (h : e.Honest i p) : Live ρ t (e.right x) := by
  refine ⟨(ChartKit.caps_split h _ l.caps).2, ?_, ?_⟩ <;> rw [l.free_from_right h]
  · simpa using l.free_right h
  · simpa using (l.free_right h).comp l.free_neg

end Live

namespace RegisterModel.Rep
open ValuedLattice

variable {b : RegisterModel ρ a t} {X : b.Obj B}

lemma left (l : b.Rep x X) (h : e.Honest i p) : b.Rep (e.left x) (pull i X) := by
  have m := b.rep_obj (l.live.left h)
  refine ⟨m.live,eq_of_forall_le_iff fun Y => ?_⟩
  obtain ⟨y,k⟩ := exists_rep Y
  rw [le_pull,← arr_id,k.arr m,k.arr l,l.live.free_to_left h,Hom.comp_id]

lemma right (l : b.Rep x X) (h : e.Honest i p) : b.Rep (e.right x) (push p X) := by
  have m := b.rep_obj (l.live.right h)
  refine ⟨m.live,eq_of_forall_ge_iff fun Y => ?_⟩
  obtain ⟨y,k⟩ := exists_rep Y
  rw [push_le,← arr_id,m.arr k,l.arr k,l.live.free_from_right h,Hom.id_comp]

end RegisterModel.Rep

end OAI.AlgebraicGeometry.ZilberPink.Grid
