module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StarPower
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Seller
import OAI.NumberTheory.Langlands.ArcRYScale

/-!
Geometry auxiliaries used in clearance.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance

open LatticeModifications Supply Filter

lemma painted_basis {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    [DecidableEq c.Panel] (s : Schedule c) (G : Face)
    (h : Function.Surjective (StarPower.polar s.color G)) :
    ∃ B : ℝ, ∀ j, ∃ x,
      c.span (c.bleed (s.paint G x)) = Pi.single j 1 ∧ ∀ a, |x a| ≤ B := by
  obtain ⟨B, hx⟩ :=
    ArcRY.uniform_axes c h
      (tendsto_const_nhds (x := fun a : G => s.color a) (f := (pure () : Filter Unit)))
  refine ⟨B, ?_⟩
  simp only [Schedule.paint, ClockData.bleed_tint]
  exact mem_pure.mp hx

lemma incoming {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes} {X : g.clock.Color}
    (s : g.d.Range g.clock (Real.log p - 1) X) (r : g.clock.RatLen X) :
    Filigree.Iris p X := by
  refine ⟨s.regular, r, fun j => ?_⟩
  simpa [FieldSetup.shutter, Digit.logP, sub_eq_add_neg, add_comm] using (s.lt j).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance
