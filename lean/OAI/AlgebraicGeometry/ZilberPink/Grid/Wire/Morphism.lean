/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Algebra.Module.LinearMap.Defs
Copyright (c) 2020 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro, Anne Baanen,
  Frédéric Dupuis, Heather Macbeth

Mathlib.LinearAlgebra.QuadraticForm.Isometry
Copyright (c) 2023 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser

Mathlib.RepresentationTheory.Continuous.Basic
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Digit
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.WireLabels
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main

/-!
Wire types. Use these wrappers around ★ for defeq stability.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard
open scoped Alphabet

instance instDuets : Nonempty DigitWindows.PairedData := ⟨.ofW Unit⟩

section
variable [M : World]

abbrev Wire := ★ DigitWindows.PairedData

@[implicit_reducible] def Wire.E (A : Wire) := ★ (A.W)
@[implicit_reducible] def Hom (A B : Wire) := ★ (A.W →+ B.W)

@[implicit_reducible] def Wire.prod (A B : Wire) : Wire := ☆(A.prod B)
@[implicit_reducible] def Wire.cost (A : Wire) : ★ ℝ := ☆(width A.W)

variable {A B C : Wire}

instance : Zero A.E := ⟨☆(0 : A.W)⟩
instance : Add A.E := ⟨fun x y => ☆(x+y)⟩
instance : Neg A.E := ⟨fun x => ☆(-x)⟩

instance : Zero (Hom A B) := ⟨☆(0 : A.W →+ B.W)⟩
instance : Add (Hom A B) := ⟨fun f g => ☆(f+g)⟩
instance : Neg (Hom A B) := ⟨fun f => ☆(-f)⟩

@[coe, implicit_reducible] def Hom.apply (f : Hom A B) (x : A.E) : B.E := ☆(f x)
instance : CoeFun (Hom A B) (fun _ => (A.E → B.E)) := ⟨Hom.apply⟩

@[implicit_reducible] def Hom.id (A : Wire) : Hom A A := ☆(AddMonoidHom.id A.W)
@[implicit_reducible] def Hom.comp (g : Hom B C) (f : Hom A B) : Hom A C := ☆(g.comp f)

end

class WireKit (M : World) : Prop where
  zadd {A : Wire} (x : A.E) : 0 + x = x
  assoc {A : Wire} (x y z : A.E) : x + y + z = x + (y + z)
  comm {A : Wire} (x y : A.E) : x + y = y + x
  nadd {A : Wire} (x : A.E) : -x + x = 0
  ext {A B : Wire} {f g : Hom A B} : (∀ x, f x = g x) → f = g
  zero_apply {A B : Wire} (x : A.E) : (0 : Hom A B) x = 0
  add_apply {A B : Wire} (f g : Hom A B) (x) : (f+g) x = f x + g x
  neg_apply {A B : Wire} (f : Hom A B) (x) : (-f) x = -(f x)
  map_add {A B : Wire} (f : Hom A B) (x y) : f (x+y) = f x + f y
  map_zero {A B : Wire} (f : Hom A B) : f 0 = 0
  id_apply {A : Wire} (x) : Hom.id A x = x
  comp_apply {A B C : Wire} (g : Hom B C) (f : Hom A B) (x) : (g.comp f) x = g (f x)

theorem WireKit.event : ∀ᵂ M, WireKit M := by
  eventually M =>
  constructor
  · transfer; intros; exact zero_add _
  · transfer; intros; exact add_assoc ..
  · transfer; intros; exact add_comm ..
  · transfer; intros; exact neg_add_cancel _
  · transfer; exact fun h => AddMonoidHom.ext h
  · transfer; intros; rfl
  · transfer; intros; rfl
  · transfer; intros; rfl
  · transfer; intros; exact _root_.map_add ..
  · transfer; intros; exact _root_.map_zero ..
  · transfer; intros; rfl
  · transfer; intros; rfl

variable [M : World] [WireKit M]
variable {A B C D : Wire}

instance : AddCommGroup A.E where
  zero_add := WireKit.zadd
  add_zero x := (WireKit.comm ..).trans (WireKit.zadd x)
  add_assoc := WireKit.assoc
  add_comm := WireKit.comm
  neg_add_cancel := WireKit.nadd
  nsmul := nsmulRec
  zsmul := zsmulRec

attribute [ext] WireKit.ext
attribute [simp] WireKit.zero_apply WireKit.add_apply WireKit.neg_apply WireKit.comp_apply WireKit.id_apply
namespace Hom
export WireKit (ext zero_apply add_apply neg_apply id_apply comp_apply)

instance : AddCommGroup (Hom A B) where
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[implicit_reducible] def toAddHom (f : Hom A B) : A.E →+ B.E where
  toFun := f
  map_zero' := WireKit.map_zero f
  map_add' := WireKit.map_add f

@[simp] theorem toAddHom_apply (f : Hom A B) (x) : f.toAddHom x = f x := rfl

attribute [simp] WireKit.map_add WireKit.map_zero
export WireKit (map_add map_zero)

@[simp] theorem map_neg (f : Hom A B) (x) : f (-x) = -(f x) :=
  _root_.map_neg f.toAddHom _

@[simp] theorem map_sub (f : Hom A B) (x y) : f (x-y) = f x - f y :=
  _root_.map_sub f.toAddHom ..

@[simp] theorem sub_apply (f g : Hom A B) (x) : (f-g) x = f x - g x := by simp [sub_eq_add_neg]

theorem comp_assoc (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; simp

@[simp] theorem id_comp (f : Hom A B) : (id B).comp f = f := by ext; simp
@[simp] theorem comp_id (f : Hom A B) : f.comp (id A) = f := by ext; simp
@[simp] theorem zero_comp (f : Hom A B) : (0 : Hom B C).comp f = 0 := by ext; simp
@[simp] theorem comp_zero (g : Hom B C) : g.comp (0 : Hom A B) = 0 := by ext; simp

theorem add_comp (g h : Hom B C) (f : Hom A B) : (g+h).comp f = g.comp f + h.comp f := by ext; simp
theorem comp_add (h : Hom B C) (f g : Hom A B) : h.comp (f+g) = h.comp f + h.comp g := by ext; simp

@[simp] theorem comp_neg (g : Hom B C) (f : Hom A B) : g.comp (-f) = -(g.comp f) := by ext; simp
@[simp] theorem neg_comp (g : Hom B C) (f : Hom A B) : (-g).comp f = -(g.comp f) := by ext; simp

omit [WireKit M]

/-- Definitionally Function.Injective (external). -/
@[implicit_reducible] def Inj (f : Hom A B) : Prop := ∀ ⦃x y⦄, f x = f y → x = y
/-- Definitionally Function.Surjective (external). -/
@[implicit_reducible] def Surj (f : Hom A B) : Prop := ∀ y, ∃ x, f x = y
@[implicit_reducible] def Bij (f : Hom A B) := Inj f ∧ Surj f
/-- Definitionally Function.Exact (external). -/
@[implicit_reducible] def Exact (f : Hom A B) (g : Hom B C) := ∀ x, g x = 0 ↔ ∃ y, f y = x
@[implicit_reducible] def SES (f : Hom A B) (g : Hom B C) := Inj f ∧ Exact f g ∧ Surj g

end Hom

namespace Hom
section
omit [WireKit M]

theorem Bij.inj {f : Hom A B} (h : Bij f) : Inj f := h.1
theorem Bij.surj {f : Hom A B} (h : Bij f) : Surj f := h.2

theorem SES.inj {f : Hom A B} {g : Hom B C} (h : SES f g) : Inj f := h.1
theorem SES.exact {f : Hom A B} {g : Hom B C} (h : SES f g) : Exact f g := h.2.1
theorem SES.surj {f : Hom A B} {g : Hom B C} (h : SES f g) : Surj g := h.2.2

end

theorem Exact.comp {f : Hom A B} {g : Hom B C} (h : Exact f g) : g.comp f = 0 := by
  ext x
  simpa using (h (f x)).2 ⟨x,rfl⟩

theorem Inj.comp {g : Hom B C} {f : Hom A B} (h : Inj g) (p : Inj f) : Inj (g.comp f) := by
  intro x y e; simp only [comp_apply] at e; exact p (h e)

theorem Surj.comp {g : Hom B C} {f : Hom A B} (h : Surj g) (p : Surj f) : Surj (g.comp f) := by
  intro z; obtain ⟨y,rfl⟩ := h z; obtain ⟨x,rfl⟩ := p y; exact ⟨x,comp_apply ..⟩

theorem Bij.comp {g : Hom B C} {f : Hom A B} (h : Bij g) (p : Bij f) : Bij (g.comp f) :=
  ⟨h.inj.comp p.inj,h.surj.comp p.surj⟩

theorem inj_of_leftInverse {f : Hom A B} {g : Hom B A} (h : g.comp f = id A) : Inj f := by

  intro x y eq
  rw [← id_apply x, ← id_apply y, ← h, comp_apply, comp_apply,eq]

theorem surj_of_rightInverse {f : Hom A B} {g : Hom B A} (h : f.comp g = id B) : Surj f := by
  intro x; use g x; rw [← comp_apply,h,id_apply]

theorem bij_of_inverse {f : Hom A B} {g : Hom B A} (h : g.comp f = id A)
    (p : f.comp g = id B) : Bij f :=
  ⟨inj_of_leftInverse h,surj_of_rightInverse p⟩

theorem bij_id (A : Wire) : Bij (id A) := bij_of_inverse (comp_id _) (comp_id _)

end Hom

end OAI.AlgebraicGeometry.ZilberPink.Grid
