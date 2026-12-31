module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arch

/-! Width license for a two-slot booking -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

open Cuisine Tide

namespace Booking

abbrev rate (x : Panel) (s : ℕ → ℕ) (d : ℕ) (t : Unit ⊕ x.F → ℚ) : Qty :=
  x.F.extend (((x.day s d).stencil x.F).label t)

variable (b : Booking M e x y) (s d)

/-- Width entitlement with a buffer of size ε on each slot. -/
structure Reserve (σ : Strait (x.twin y)) (ε : ℚ) : Prop where
  pos : 0 < ε
  left (w) : b.crate.Core w →
    ∀ δ, x.F.supports δ → (∀ i, |δ i| ≤ ε) → ∀ t ≥ b.xstop,
    let l := w + δ + rate x s d t
    σ.left.Wide l ∧ b.left.lx l ∧ b.right.lx l
  right (δ) : y.F.supports δ → (∀ i, |δ i| ≤ ε) → ∀ t ≥ b.ystop,
    let l := b.moon.width + δ + rate y s d t
    σ.right.Wide l ∧ b.left.ly l ∧ b.right.ly l

structure License (σ : Strait (x.twin y)) : Prop where
  beside : e.Beside s d x y
  one : Bill.Issued b.one
  two : Bill.Issued b.two
  reserve : ∃ ε, b.Reserve s d σ ε

end Booking
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
