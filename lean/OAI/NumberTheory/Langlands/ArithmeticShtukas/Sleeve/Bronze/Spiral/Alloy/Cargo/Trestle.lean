module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Rivet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Inlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly.Apiece.Booster

/-! # Cargo launcher and boost -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

namespace Alloy

open Supply PIT DG Probe

variable {a : b.Spiral} {p : b.Socket} (r : a.Alloy p) (w : Width)

namespace Cargo
variable {r w} (c : r.Cargo w)

open Bench

omit [WaterLaw] [MintLaw] [RoofLaw] [PricingAPI] in
lemma pin_flip {C D : Type} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) {x y z w : C} {i : x ≅ z} {j : y ≅ w}
    {f : x ⟶ y} {g : z ⟶ w} (h : f ≫ j.hom = i.hom ≫ g) :
    F.map g ≫ (F.mapIso j.symm).hom = (F.mapIso i.symm).hom ≫ F.map f :=
  ((CommSq.mk h).vert_inv.map F).w

def launch :
    Trolley.Launcher (R := (⟨A⟩ : River ι)) (r.eligible w) c.k c.pontoon.lower where
  lit := c.pontoon.hatch
  edge m n f := pin_flip c.pontoon.dvt.enter (c.pontoon.fed.stream_nat m n f)

abbrev leg (u : ℚ) := r.DX.Γ w u ⋙ c.pontoon.lower

def boost {u} {f : r.friend w u} (e : r.Piece w u f) :
    f.Likeness (inlay (p := p) w) (c.leg u) :=
  e.boost c.launch c.fixed (p.Y.ship.flotilla w).rivet
