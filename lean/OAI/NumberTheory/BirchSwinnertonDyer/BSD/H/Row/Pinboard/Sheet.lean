module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pulse

/-!
# Matchings with old coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open scoped Classical
open Pulse Mat

/-- Finite auxiliary positions at each endpoint. -/
structure Slot where
  place : Type
  [finite : Fintype place]

attribute [instance] Slot.finite
instance : CoeSort Slot Type := ⟨Slot.place⟩

instance : Zero Slot := ⟨⟨Empty⟩⟩
instance : One Slot := ⟨⟨Unit⟩⟩
instance : Add Slot := ⟨fun P Q => ⟨P ⊕ Q⟩⟩

instance : IsEmpty (0 : Slot) := inferInstanceAs (IsEmpty Empty)
instance : Unique (1 : Slot) := inferInstanceAs (Unique Unit)

/-- Coloured perfect matching: the row position a is joined to
the column position wire(a), with edge label color(a). -/
@[ext]
structure Stitch (I : Type) (P : Slot) where
  wire : P ≃ P
  color : P → I

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}

namespace Stitch

instance [Finite I] : Finite (Stitch I P) :=
  Finite.of_injective (fun s => (s.wire,s.color)) (by simp [Function.Injective,Stitch.ext_iff])

def line (f : P → I) : Stitch I P := ⟨.refl _,f⟩

instance : Unique (Stitch I 0) :=
  ⟨⟨line (isEmptyElim)⟩,by intro; ext a <;> exact isEmptyElim a⟩

/-- Pull back independently on rows and columns. -/
def via (s : Stitch I Q) (α β : P ≃ Q) : Stitch I P :=
  ⟨α.trans (s.wire.trans β.symm),s.color ∘ α⟩

@[simp] theorem via_refl (s : Stitch I P) : s.via (.refl _) (.refl _) = s := rfl

theorem via_via (s : Stitch I R) (a b : Q ≃ R) (c d : P ≃ Q) :
    (s.via a b).via c d = s.via (c.trans a) (d.trans b) := rfl

@[simp] theorem via_symm (s : Stitch I Q) (a b : P ≃ Q) :
    (s.via a b).via a.symm b.symm = s := by rw [via_via]; simp

@[simp] theorem via_symm_via (s : Stitch I P) (a b : P ≃ Q) :
    (s.via a.symm b.symm).via a b = s := via_symm ..

theorem via_eq (s : Stitch I Q) (a b : P ≃ Q) (t) :
    s.via a b = t ↔ s = t.via a.symm b.symm := by
  constructor <;> rintro rfl <;> simp

/-- Disjoint union -/
def cat (s : Stitch I P) (t : Stitch I Q) : Stitch I (P+Q) :=
  ⟨s.wire.sumCongr t.wire,Sum.elim s.color t.color⟩

@[simp] theorem cat_inj (s s' : Stitch I P) (t t' : Stitch I Q) :
    s.cat t = s'.cat t' ↔ s = s' ∧ t = t' := by
  constructor; swap
  · rintro ⟨rfl,rfl⟩; rfl
  intro e; constructor <;> ext a
  · exact Sum.inl.inj (congrArg (fun k => k.wire (.inl a)) e)
  · exact congrArg (fun k => k.color (.inl a)) e
  · exact Sum.inr.inj (congrArg (fun k => k.wire (.inr a)) e)
  · exact congrArg (fun k => k.color (.inr a)) e

end Stitch

namespace Slot

abbrev plus (a : P ≃ P') (b : Q ≃ Q') : (P+Q : Slot) ≃ (P'+Q' : Slot) := a.sumCongr b

abbrev swap (P Q : Slot) : (P+Q : Slot) ≃ (Q+P : Slot) := Equiv.sumComm ..

abbrev assoc (P Q R : Slot) : (P+Q+R : Slot) ≃ (P+(Q+R) : Slot) := Equiv.sumAssoc ..

abbrev erase (P : Slot) : (0+P : Slot) ≃ P := Equiv.emptySum _ _

end Slot

namespace Stitch

@[simp] theorem cat_via (s : Stitch I P') (t : Stitch I Q') (a b : P ≃ P') (c d : Q ≃ Q') :
    (s.cat t).via (Slot.plus a c) (Slot.plus b d) = (s.via a b).cat (t.via c d) := by
  ext (x|y) <;> rfl

theorem cat_swap (s : Stitch I P) (t : Stitch I Q) :
    (t.cat s).via (Slot.swap P Q) (Slot.swap P Q) = s.cat t := by
  ext (x|y) <;> rfl

theorem cat_assoc (s : Stitch I P) (t : Stitch I Q) (u : Stitch I R) :
    (s.cat (t.cat u)).via (Slot.assoc P Q R) (Slot.assoc P Q R) = (s.cat t).cat u := by
  ext ((x|y)|z) <;> rfl

theorem cat_zero (s : Stitch I P) :
    s.via (Slot.erase P) (Slot.erase P) = cat default s := by
  ext (x|y)
  all_goals first | rfl | exact isEmptyElim x

end Stitch

/-- Homogeneous matching tensor. -/
structure Sheet (r : Pulse m) (I : Type) (P : Slot) where
  {a : Shape J}
  {b : Shape J}
  F : Col m a
  G : Col m b
  atSt : Stitch I P → Mat a b K
  sound : r.Sound F G atSt

namespace Sheet

instance : CoeFun (Sheet r I P) (fun x => Stitch I P → Mat x.a x.b K) := ⟨atSt⟩

abbrev old {F : Col m A} {G : Col m B} {x} (h : r.FiniteBid F G x) : Sheet r I 0 :=
  ⟨F,G,fun _ => x,⟨fun _ => h⟩⟩

instance : One (Sheet r I 0) := ⟨old r.finite_unit⟩

abbrev null (F : Col m A) (G : Col m B) : Sheet r I P :=
  ⟨F,G,0,r.sound_zero ..⟩

abbrev pair (x y : Sheet r I P) : Sheet r I P :=
  ⟨_,_,fun s => bidi (x s) (y s),x.sound.bidi y.sound⟩

def joinFn (x : Sheet r I P) (y : Sheet r I Q) :
    Stitch I (P+Q) → Mat (x.a*y.a) (x.b*y.b) K :=
  Function.extend (Function.uncurry Stitch.cat) (fun p => x p.1 ⍟ y p.2) 0

variable (x : Sheet r I P) (y : Sheet r I Q)


@[simp] theorem lin_cat (s t) : joinFn x y (Stitch.cat s t) = x s ⍟ y t :=
  Function.Injective.extend_apply (f:=Function.uncurry Stitch.cat)
    (by simp [Function.Injective]) _ _ (s,t)

private theorem lin_zero {u} (h : ¬∃ s t, Stitch.cat s t = u) :
    joinFn x y u = 0 :=
  Function.extend_apply' _ _ u (by rintro ⟨⟨s,t⟩,e⟩; exact h ⟨s,t,e⟩)

/-- Product by disjoint union. -/
abbrev join : Sheet r I (P+Q) :=
  ⟨x.F.prod y.F,x.G.prod y.G,joinFn x y,⟨by
    intro u
    by_cases h : ∃ s t, Stitch.cat s t = u
    · obtain ⟨s,t,rfl⟩ := h
      rw [lin_cat]; exact (x.sound.at_i _).kron (y.sound.at_i _)
    · rw [lin_zero x y h]; exact r.finite_zero ..⟩⟩

theorem join_cat (s t) : x.join y (Stitch.cat s t) = x s ⍟ y t := lin_cat ..

theorem join_zero {u} (h : ¬∃ s t, Stitch.cat s t = u) :
    x.join y u = 0 := lin_zero x y h

theorem support {u} (h : x.join y u ≠ 0) :
    ∃ s t, Stitch.cat s t = u ∧ x s ≠ 0 ∧ y t ≠ 0 := by
  obtain ⟨s,t,rfl⟩ := not_not.mp (mt (join_zero x y) h)
  exact ⟨s,t,rfl,by rintro e; simp [e] at h,by rintro e; simp [e] at h⟩

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
