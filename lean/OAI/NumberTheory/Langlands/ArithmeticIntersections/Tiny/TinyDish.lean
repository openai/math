module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyLoeb
public import OAI.NumberTheory.Langlands.LMS.Generation

/-!
# Menus of measurable raw calculations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny


open MeasureTheory Filter LMS
open scoped Topology Classical

variable {C : Ac.{0}} [Tensor C] [Rows C] {Ω : Type}
variable (S : Ω → LMS C)

structure Dish where
  σ : MeasurableSpace Ω
  small (ω) : (S ω).Subsys
  cooks : LMS.Family S
  in_small {A : Row C} {x : ∀ ω, S ω A} :
    cooks.has x → ∀ ω, (small ω).has (x ω)
  meas {A : Row C} {x y : ∀ ω, S ω A} : cooks.has x → cooks.has y →
    Measurable[σ] (fun ω => dist (x ω) (y ω))


variable {S}

structure Plump (d : Dish S) : Prop where
  full : d.cooks.Full
  closed {A : Row C} {x : ℕ → ∀ ω, S ω A} {y : ∀ ω, S ω A}
    (hx : ∀ n, d.cooks.has (x n))
    (h : ∀ ω, Tendsto (fun n => x n ω) atTop (𝓝 (y ω))) : d.cooks.has y
  ite {A : Row C} {x y : ∀ ω, S ω A} {s : Set Ω}
    (hx : d.cooks.has x) (hy : d.cooks.has y)
    (h : MeasurableSet[d.σ] s) : d.cooks.has (fun ω => if ω ∈ s then x ω else y ω)


  spice {A : Row C} {x y : ∀ ω, S ω A} (hx : d.cooks.has x)
    (hy : ∀ ω, (d.small ω).has (y ω))
    (h : ∀ t ⊆ {ω | x ω ≠ y ω}, MeasurableSet[d.σ] t) : d.cooks.has y

class Cooking : Prop where
  plump {C : Ac.{0}} [Tensor C] [Rows C] {Ω : Type} {S : Ω → LMS C}
    (d : Dish S) :
    ∃ d' : Dish S, Plump d' ∧ d'.σ = d.σ ∧ d'.small = d.small ∧ d.cooks ≤ d'.cooks

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
