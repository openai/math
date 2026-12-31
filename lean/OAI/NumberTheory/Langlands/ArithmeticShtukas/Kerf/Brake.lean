module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Press
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip

/-!
# Running the final arrow through the press

This file specifies the effective-coefficient inputs at the
**one fixed** width w of the chosen station, and final narrowing
conclusion at w. It is independent of sleeve syntax.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

namespace Spindle
open Bench Thread

variable [Brew] [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

abbrev cx (w : Win) := (d.X w).triCat
abbrev cy (w : Win) := (d.Y w).triCat
abbrev ce (w : Win) := (Eff d.U d.R.P w).triCat

variable {d} {w : Win}

/-- Effective presentation of the source of the row above positive X. -/
structure CY (l : d.Reel w) where
  C : TriCat.{0}
  i : C ⥤ d.cx w
  V : C
  seed : i.obj V ≅ d.seedX w
  Γ : C ⥤ d.ce w
  L : d.ce w ⥤ d.cy w
  spot : Γ.obj V ≅ full d.U d.R.P w d.box
  window (a : d.wr) : L.obj (full d.U d.R.P w a) ≅ d.sk w a
  fuse : Γ ⋙ L ≅ i ⋙ l.s.src.h

namespace CY

variable {l : d.Reel w} (z : CY l)

structure Valid : Prop where
  include_exact : TriCat.Exact z.i
  full_i : z.i.Full
  faithful_i : z.i.Faithful
  exact_Γ : TriCat.Exact z.Γ
  exact_L : TriCat.Exact z.L
  opens (a b : d.wr) (f : d.U.Shaft d.R.P a b) :
    ∃ g : Arr a b, ∃ h : Supported d.r g,
      z.L.map (fullMap d.U d.R.P w a b f) ≫ (z.window b).hom =
        (z.window a).hom ≫ d.skim w a b g h
  rent :
    z.L.map z.spot.hom ≫ (z.window d.box).hom =
      z.fuse.hom.app z.V ≫ l.s.src.h.map z.seed.hom ≫ l.rent.hom

abbrev β (Z : z.C) :
    z.L.obj (z.Γ.obj Z) ⟶ l.s.tgt.h.obj (z.i.obj Z) :=
  z.fuse.hom.app Z ≫ (l.s.eval _).cash d.Ω

/-- The needed estimate. Positive sign; for the other sign,
apply to a stock with negated real discrepancies. -/
def Brake (a : d.wr) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in small,
    ∀ (Z : z.C) (_ : z.i.obj Z ≅ (d.widenX h w).h.obj (d.seedX h))
      (r : Win) (k : r ≤ w)
      (f : tip d.U d.R.P w k a ⟶ z.Γ.obj Z)
      (B : d.cy w) (g : _ ⟶ B),
        (d.cy w).tri (z.L.map f ≫ z.β Z) g →
          ∃ b ∈ Set.Icc (0.71 : ℝ) 0.73,
            l.yy ((d.price w).lower b B) ≤ ε * h

end CY
end Spindle

/-- Closure interface: a commissioned press and washed badge
give braking at any width with an effective presentation. -/
def BrakeLaw : Prop :=
  ∀ [Brew] {M : Type} [GeneralizedBooleanAlgebra M]
    {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    (d : Spindle K S M)
    (l : d.Stock), d.Press l →
    ∀ (a : d.wr), Washed (fun w => (l w).badge a) →
      ∀ (w : Win) (z : Spindle.CY (l w)), z.Valid → z.Brake a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
