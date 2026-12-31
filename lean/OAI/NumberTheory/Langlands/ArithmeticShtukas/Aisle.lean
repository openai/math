module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Auditorium
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Doors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam.Chroma

/-!
# Regular-day economics
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I : Type} {U : UFrame I}
    {L : Ac.{0}} [Tensor L]
    [Serre.Available.{0}]
    {R : RGov g K L}

structure Aisle (R : RGov g K L) (q : Fuel) (D : Depot L) : Prop where
  up : RUp R q
  rad {p : AbsPlan g K} (ok : p.OK) {I : Type} (U : UFrame I) :
    R.Radiant D U (County.absolute p).district
  law : D.Law
  plus : D.Plus

namespace Aisle

variable {q : Fuel} {D : Depot L} {p : AbsPlan g K}
    {x y : Swatch g} {n : ℕ}

lemma matinee (d : Aisle R q D) (ok : p.OK) (U : UFrame I) :
    R.Matinee D U q (County.absolute p).district :=
  (d.rad ok U).matinee d.law.toBasicLaw (d.up.sun ok U)

lemma nominal (d : Aisle R q D) {i : R.Pad mainU} (hi : R.Seat p n y i) :
    (R.hub D y.shape i).P.Nominal y.polar := by
  let u := d.up.sun hi.ok mainU
  have paints : Paints mainU (County.absolute p).district.r (y.ramp _)
      (fun a => g.clock.shift (-p.vista.r) (y.color a)) := fun _ _ => tendsto_const_nhds
  refine Swatch.Beam.nominal_shifted (-p.vista.r) ?_
  refine (d.rad hi.ok mainU).nominal hi.canvas
    ((((u.full hi.canvas).era.under hi.apt.toLayout).mono hi.apt.pal.2).toUnder)
    hi.apt.works hi.pal Ramp.LE.refl ?_ paints
  intro a ha
  obtain ⟨b,hb,_,e⟩ := hi.apt.small a ha
  rw [← e]
  exact hb.1

lemma window (d : Aisle R q D) {i j}
    (hi : R.Seat p n x i) (hj : R.Seat p n y j) (le : x ≤ y) :
    Window mainU (fun _ => R.hub D y.shape j)
      (orth x.shape) (x.shape.route y.shape) :=
  Window.of_span (g := fun _ => y.polar) (Face.safe_route ..)
    (Swatch.Glow.span hi.pal le) (fun _ => tendsto_const_nhds)
    (.of_forall fun _ => d.nominal hj)

end Aisle
end OAI.NumberTheory.Langlands.ArithmeticShtukas
