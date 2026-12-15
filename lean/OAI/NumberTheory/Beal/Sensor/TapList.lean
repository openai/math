module

public import OAI.NumberTheory.Beal.Sensor.Multiplexing
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

/-! Bare vertical taps as views. -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis

variable {X Y Z : Type}

def pull (f : Y → X) : TapList X →+ TapList Y :=
  Multiset.mapAddMonoidHom fun t => { t with f := t.f ∘ f }

@[simp] theorem pull_ask (f : Y → X) (g : X → Z) (h : ℝ) :
    (ask g h).pull f = ask (g ∘ f) h := by simp [pull, ask]

def shift (a : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := t.h + a }

@[simp] theorem shift_ask (a : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).shift a = ask f (h+a) := by simp [shift, ask]

/-- Raise all taps by a constant, and include a full tap at that height. -/
def raise (t : TapList X) (a : ℝ) : TapList X := ask id a + t.shift a

theorem scale_shift (t : TapList X) (a g : ℝ) :
    (t.shift a).scale g = (t.scale g).shift (g*a) := by
  induction t using induct <;> simp_all [mul_add]

theorem scale_raise (t : TapList X) (a g : ℝ) :
    (t.raise a).scale g = (t.scale g).raise (g*a) := by simp [raise, scale_shift]

theorem scale_pull (t : TapList X) (f : Y → X) (g : ℝ) :
    (t.pull f).scale g = (t.scale g).pull f := by
  induction t using induct <;> simp_all

def view (t : TapList X) : View Plane X :=
  (t.map fun b => View.copy (up b.h) b.f).sup

@[simp] theorem view_zero : (0 : TapList X).view = ⊥ := by simp [view]

@[simp] theorem view_add (s t : TapList X) :
    (s+t).view = s.view ⊔ t.view := by simp [view]

@[simp] theorem view_ask (f : X → Y) (h : ℝ) :
    (ask f h).view = View.copy (up h) f := by simp [view, ask]

theorem view_scale (t : TapList X) (g : ℝ) :
    (t.scale g).view = t.view.map (g • ·) := by
  induction t using induct <;> simp_all [View.map_sup, View.map_copy, up_mul]

end OAI.NumberTheory.Beal.WindowPrice.TapList
