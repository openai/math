module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room.Printer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Rebar

/-!
# License for running the two-slot trial
Pairs the price desk at two rooms and records the geometry earned by
the actual in-room allocations (no synchronization of collars between
rooms required).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open Mountain Clearance
open MeasureTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}

variable [Db.Law] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}

variable (μ) in
structure Author (e : Link a o) (x y : Panel) (d : ℕ) (c : TariffCard) (τ : Mountain.Task (Jordan μ))
    (gA : a.Allowance (Jordan μ)) (gO : o.Allowance (Jordan μ)) : Prop where
  left : a.Dispatch x y d c τ gA
  right : o.Dispatch x y d c τ gO
  ticket : Dace.Ticket e (x.strait y d c τ) gA.recipe gO.recipe
  printer : a.Printer μ x y d c τ gA

variable {x y : Panel} {d : ℕ} {c : TariffCard} {τ : Mountain.Task (Jordan μ)}
    {gA : a.Allowance (Jordan μ)} {gO : o.Allowance (Jordan μ)}

theorem Author.rebar (h : Author μ e x y d c τ gA gO) (z : ℚ) :
    Author μ e x y d (rebar c z) τ gA gO :=
  ⟨h.left, h.right, h.ticket, h.printer⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
