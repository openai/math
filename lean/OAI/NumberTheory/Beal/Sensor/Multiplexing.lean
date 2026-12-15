module

public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Beal.Sensor.Slots

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice

open Cone

/-- A tap at a vertical site, without masks or cost adjustments. -/
structure BareTap (X : Type) where
  Y : Type
  f : X → Y
  h : ℝ

abbrev TapList (X : Type) := Multiset (BareTap X)

namespace TapList
variable {X Y : Type}

def ask (f : X → Y) (h : ℝ) : TapList X := {⟨Y, f, h⟩}

def scale (g : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := g * t.h }

@[simp] theorem scale_ask (g : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).scale g = ask f (g*h) := by simp [ask, scale]

@[elab_as_elim]
theorem induct {P : TapList X → Prop} (t : TapList X)
    (zero : P 0)
    (ask : ∀ {Y : Type} (f : X → Y) (h : ℝ), P (ask f h))
    (add : ∀ s t, P s → P t → P (s+t)) : P t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons b t ih =>
    rw [← Multiset.singleton_add]
    exact add _ _ (ask b.f b.h) ih

end TapList

/--
A protocol for multiplexed sensors.

`J` indexes the sheets, each carrying taps.
`D` indexes sensors. Each sensor has `N` slots for windows on different
bands; `page` says which sheet gets which slot. The alignment
condition on `off` ensures that along each sensor we can shift the
sheets vertically by successive large negative increments.
-/
structure Mux (K : Type) [Field K] {X : Type} (A : Env X) (J D : Type) (N : ℕ) where
  off : J → ℝ
  off_pos : ∀ s, 0 < off s
  tap : J → TapList X
  win : D → Win K A
  base : D → Band
  start : D → ℝ
  start_gt : ∀ i, (N:ℝ) < start i
  page : D → Fin N → J
  page_off : ∀ i j, off (page i j) = start i - j.val
  top : D → Fin N → ℝ

namespace Mux

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

/-- Band for the given slot. -/
def band (i : D) (j : Fin N) : Band := Sensor.bandAt (P.base i) j.val

/-- Fee factor for a sensor. -/
def weight (i : D) : ℝ := (P.win i).cut.I.mass / (P.base i).lo

/-- Multiply vertical coordinates by `g`, frequencies by `d`. -/
@[implicit_reducible]
def scale (g d : ℝ) (hd : 0 < d) : Mux K A J D N :=
  { P with tap := fun s => (P.tap s).scale g
           base := fun i => (P.base i).scale d hd
           top := fun i j => g * P.top i j }

variable (g d : ℝ) (hd : 0 < d)

@[simp] theorem off_scale : (P.scale g d hd).off = P.off := rfl
@[simp] theorem tap_scale (s : J) :
    (P.scale g d hd).tap s = (P.tap s).scale g := rfl
@[simp] theorem win_scale : (P.scale g d hd).win = P.win := rfl
@[simp] theorem base_scale (i : D) :
    (P.scale g d hd).base i = (P.base i).scale d hd := rfl
@[simp] theorem start_scale : (P.scale g d hd).start = P.start := rfl
@[simp] theorem page_scale : (P.scale g d hd).page = P.page := rfl
@[simp] theorem top_scale (i : D) (j : Fin N) :
    (P.scale g d hd).top i j = g * P.top i j := rfl

@[simp] theorem band_scale (i : D) (j : Fin N) :
    (P.scale g d hd).band i j = (P.band i j).scale d hd := by simp [band]

@[simp] theorem weight_scale (i : D) :
    (P.scale g d hd).weight i = P.weight i / d := by simp [weight, div_mul_eq_div_div_swap]

end Mux

end OAI.NumberTheory.Beal.WindowPrice
