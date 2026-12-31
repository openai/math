module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.Subdivisions
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraAPI
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ring
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitImpl.RingProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitImpl.LiftStep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.Glue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Guard
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Idem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Closure of digit algebra

The conclusion `digitLaws` assembles the proof of the API. Here the final step of lifting cell projections:
coordinatewise projection preserves W by LiftStep; cell axioms follow by ghosts.
-/


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open DigitRing DigitImpl
attribute [local instance] DigitImpl.ring_laws

section
variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)

local notation "R" => DigitRing p A

lemma exists_lift (c : Cell E) (x : R) :
    ∃ y : R, ∀ i, ghost i y = S.cuts.proj (c.dilate ((p : ℝ)^i)) (ghost i x) :=
  lift_one S c x

def projD (c : Cell E) : R →+ R where
  toFun x := (exists_lift S c x).choose
  map_zero' := ghost_ext (fun i => by
    rw [(exists_lift S c 0).choose_spec i, map_zero, map_zero])
  map_add' x y := ghost_ext (fun i => by
    rw [(exists_lift S c (x+y)).choose_spec i, map_add, map_add, map_add,
      (exists_lift S c x).choose_spec i, (exists_lift S c y).choose_spec i])

lemma projD_apply (c : Cell E) (x : R) (i : ℤ) :
    ghost i (projD S c x) = S.cuts.proj (c.dilate ((p : ℝ)^i)) (ghost i x) :=
  (exists_lift S c x).choose_spec i

def liftD : CellCuts E R where
  proj := projD S
  proj_top x := ghost_ext (fun _ => by simp [projD_apply])
  proj_bot x := ghost_ext (fun _ => by simp [projD_apply])
  proj_proj c d x := ghost_ext (fun _ => by simp [projD_apply, S.cuts.proj_proj, Cell.dilate_inf])
  sum_proj h x := ghost_ext (fun i => by
    simp only [map_sum, projD_apply]
    exact S.cuts.sum_proj (h.dilate _) _)
  prod_disjoint s _ _ _ hx h := ghost_ext (fun i => by
    rw [projD_apply, map_zero, map_prod]
    have he := fun j hj => (projD_apply S _ _ i).symm.trans (congrArg (ghost i) (hx j hj))
    refine S.cuts.prod_disjoint s he (fun z hz => ?_)
    rw [Cell.mem_dilate, Finset.smul_sum]
    exact h _ (fun j hj => Cell.mem_dilate.mp (hz j hj)))

lemma cuts_law : S.CutsLaws where
  ghost_proj c i x := by
    have h : ∃ cuts : CellCuts E R, ∀ w c i, ghost i (cuts.proj c w) =
        S.cuts.proj (c.dilate ((p : ℝ)^i)) (ghost i w) :=
      ⟨liftD S, fun x c i => projD_apply S c x i⟩
    rw [DigitCutData.digitCuts, dite_eq_left h]
    exact h.choose_spec x c i

lemma cut_laws : S.Laws := by
  have hc := cuts_law S
  have hl := S.prove_local
  have hg := S.prove_guard
  have hi := S.prove_idem
  exact .mk

end

attribute [local instance] cut_laws

lemma spectrum_laws {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
    (S : Spectrum p holds) : S.Laws where
  digit_transport := S.profile_transport_iff
  digit_copy := fun a _ _ hu => S.bit_copy_iff a hu

/-- The digit algebra and spectrum laws. -/
public theorem digitLaws : DigitLaws where
  scalarGhostTest := DigitImpl.scalar_test
  ring := DigitImpl.ring_laws
  cuts := cut_laws
  spectrum := spectrum_laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
