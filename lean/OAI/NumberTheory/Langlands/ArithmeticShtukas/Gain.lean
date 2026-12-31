module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galaxy

/-!
# Absolute chamber raw charges

This interface is for Paper 5, `caps` and recutting. A `Gain` presents
the cap charges in **raw** units. These are the folded scalar-claim
values (before multiplying by the gauge amplitude; see `Config/Amp`).
We only require charges in the determinant orbit.

There is one reading at each (donor, fold, palette, full pad, multiplier).
Not indexed by plan. It will come directly from the chosen recut angle
using a lens fixed for the donor (not depending on plan, reference or
station poses).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

structure Gain (D : Depot L) (R : RGov g K L) (G : Galaxy g K) where
  raw {I : Type} {U : UFrame I} (d : Donor K) (hd : d.p ∉ g.S₀)
    (f : Fold g.d.Leg) (c : I → Multiplier)
    (x : Palette g.clock U) (i : R.Pad U) :
    (G.orbit d hd).V →ₗ[ℂ] ((R.hub D x.shape i).C.Obj → ℂ)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
