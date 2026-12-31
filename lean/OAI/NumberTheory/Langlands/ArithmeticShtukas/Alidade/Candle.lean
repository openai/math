module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Aim

/-!
# One slot, one donor, one width
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] {R : RGov g K L}
  {d : Donor K} {Q : Service g.setup L d.p}

namespace Alidade
open AbsPlan _root_.CategoryTheory

variable {p p' : AbsPlan g K} {x y : Palette g.clock mainU}
    {n : ℕ} {i j : R.Pad mainU} {X : Col → g.clock.Color}

variable [Serre.Available.{0}] {D : Depot L} {Ξ : Galaxy g K}
    {hd : d.p ∉ g.S₀}


/-- Candidate cap wages through a particular choice of colors and width. -/
structure Candle (D : Depot L) (R : RGov g K L) (Ξ : Galaxy g K)
    (d : Donor K) (hd : d.p ∉ g.S₀) where
  wage (v : Vista g K) (f : Fold g.d.Leg) (X : Col → g.clock.Color)
      (x : Palette g.clock mainU) (i : R.Pad mainU) :
    (Ξ.orbit d hd).V →ₗ[ℂ] ((R.hub D x.shape i).C.Obj → ℂ)

/-- Compatibility tests only using one fixed color assignment at a time
(except for the off-palette colors test). -/
structure Candle.Steady (s : Candle D R Ξ d hd) (n : ℕ) : Prop where
  charge {p f x i X} : Aim d f f X p R n x i → ∀ z,
    IsCharge (C := (R.hub D x.shape i).C.triCat) (s.wage p.vista f X x i z)
  off {p f x i X Y} : Aim d f f X p R n x i → Aim d f f Y p R n x i → ∀ z,
    s.wage p.vista f X x i z = s.wage p.vista f Y x i z
  rise {p f x y i j X} : Aim d f f X p R n x i → Aim d f f X p R n y j → x ≤ y → ∀ z,
    (R.absInc D p x y i j).pull (s.wage p.vista f X y j z) = s.wage p.vista f X x i z
  turn {v : Vista g K} {l r x i X} : Aim d l l X (v.cut d l) R n x i →
    Aim d r r X (v.cut d r) R n x i → l.Rotate r → ∀ z,
    s.wage v l X x i z = s.wage v r X x i z
  through {v : Vista g K} {l r x y w i j k X} :
    Aim d l l X (v.cut d l) R n x i → Aim d r r X (v.cut d r) R n y j →
    Aim d l r X (v.wall d l r) R n x i → Aim d l r X (v.wall d l r) R n y j →
    Aim d l r X (v.wall d l r) R n w k → l.Wall r → x ≤ w → y ≤ w →
    ∀ M N, Nonempty ((R.absInc D (v.wall d l r) x w i k).h.obj M ≅
      (R.absInc D (v.wall d l r) y w j k).h.obj N) → ∀ z,
    s.wage v l X x i z M = s.wage v r X y j z N

structure Lantern (D : Depot L) (R : RGov g K L) (Ξ : Galaxy g K) where
  candle (d : Donor K) (hd : d.p ∉ g.S₀) (m : Multiplier) (n : ℕ) : Candle D R Ξ d hd

def Lantern.cap (lamp : Lantern D R Ξ) : CapPrint D R Ξ where
  stamp v d hd f m x i :=
    (lamp.candle d hd m (slot x)).wage v f (colors x.toRamp mainU) x i

def Lantern.Lit (lamp : Lantern D R Ξ) : Prop :=
  ∀ d hd m n, (lamp.candle d hd m n).Steady n

end Alidade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
