module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-! 
# Finite independent pads

Auxiliary group of fresh oscillators for strip/catalyst arguments.
Each is a zero-transition oscillator with one full request at a common interior
time. `tax` shifts endpoint and request intercepts together.
 -/

@[expose] public section
noncomputable section

open Filter
open scoped NNRat

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC Oscillator
namespace Vertical

@[ext] structure Pad (J : Type) where
  name : J ↪ Var
  port : J → Port
  time : ℝ
  center : J → ℝ

namespace Pad

variable {I J : Type} (P : Pad J)

structure Good : Prop where
  portGood : ∀ j, (P.port j).Good
  active : ∀ j, (P.port j).Active P.time
  row : ∀ j, (P.port j).bPower < (P.port j).bRow
  center : ∀ j, P.center j < (P.port j).bRow

/-- Tax shift by `d`, increasing all three intercepts by `d`. -/
def tax (d : ℝ) : Pad J where
  name := P.name
  time := P.time
  port j := { P.port j with
    bRow := (P.port j).bRow + d
    bPower := (P.port j).bPower + d
    base := (P.port j).base + d }
  center j := P.center j + d

/-- Subfamily. -/
def sub (i : I ↪ J) : Pad I :=
  ⟨i.trans P.name, P.port ∘ i, P.time, P.center ∘ i⟩

def rename (e : Equiv.Perm Var) : Pad J :=
  { P with name := P.name.trans e.toEmbedding }

variable [Finite J]

def dom : Finset Var := (Set.finite_range P.name).toFinset

def osc (p : ℕ) [Fact p.Prime] (L : Type) : Osc p L :=
  Osc.make P.dom (Function.extend P.name P.port (fun _ ↦ .blank)) (fun _ ↦ 0)

variable {p : ℕ} [Fact p.Prime] {N L : Type} (c : LocalScene p N)

def Fresh {s : Scale} (K : Kit s p N L) : Prop :=
  Disjoint K.osc.dom P.dom

def kit (L : Type) : Kit c.s p N L :=
  ⟨P.osc p L,
    ⋃ j, full c.frame (0, P.time) (fun _ ↦ .X (P.name j)) (P.center j)⟩

/-- Append the pad to an existing kit, on fresh variables. -/
def over (K : Kit c.s p N L) : Kit c.s p N L :=
  K.union (P.kit c L)

/-- Independent price. -/
def cost : ℝ := (bill c (P.kit c Unit) .one).price.toReal

/-- Degree in pad variables of a monomial. -/
def deg (d : Var →₀ ℕ) : ℕ := ∑ o ∈ P.dom, d o

/-- Cost shift lower bound permitted by tax on every supporting monomial. -/
def Rescore (x : ℝ) (a : Offer c.s p N L) (b : ℝ) : Prop :=
  ∀ᶠ i in c.s.U, ∀ l, ∀ d ∈ (a.val l i).support, (a.score - b) * c.frame.k i ≤ x * P.deg d

end Pad

end Vertical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
