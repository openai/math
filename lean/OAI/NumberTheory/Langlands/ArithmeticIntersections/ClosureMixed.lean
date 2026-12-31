module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MixedCentral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands _root_.OAI.MeasureTheory

open Arith Set TimeGroup

variable {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

/-- `transfer:mixed`, including averaged claim. -/
public theorem Tape.Label.Phase.transfer_mixed (h : l.Phase m) :
    HasMixed (kappa G) l.energy (rawCross m.retainedᶜ m.law) ∧
    HasMixed (kappa G) l.energy (rawCross m.retainedᶜ (fun p => Langlands.centralize (m.law p))) ∧
    HasEnergyCap l.energy := by
  have := HaveTapeTransfer.proved
  have e := h.spectral_energy
  have := e.prob
  exact ⟨e.mixed, e.mixed.centralize e.mul_right, e.cap⟩


omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] in
public theorem capSignal_side (u : ℝ) :
    let f : TimeGroup G → ℝ :=
      fun z => (Icc 0 u).indicator (fun x => Real.exp (x / 2)) z.1.toAdd
    IsSignal f ∧ 0 ≤ f := by
  classical
  let S : Set (TimeGroup G) := Icc (Multiplicative.ofAdd 0) (Multiplicative.ofAdd u) ×ˢ univ
  let : CompactIccSpace (Multiplicative ℝ) := inferInstanceAs (CompactIccSpace ℝ)
  have k : IsCompact S := isCompact_Icc.prod isCompact_univ
  constructor
  · have v := (IsSignal.indicator_const (1 : ℝ) k.measurableSet k.closure).mul_continuous
      (show Continuous (fun z : TimeGroup G => Real.exp (z.1.toAdd / 2)) from by fun_prop)
    convert v using 1; try rfl
    funext z
    have e : z ∈ S ↔ z.1.toAdd ∈ Icc 0 u := ⟨fun h => h.1,fun h => ⟨h,mem_univ _⟩⟩
    simp [indicator,e]
  · intro z
    exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _


open _root_.MeasureTheory

omit [T2Space G] in
public theorem mixedCentral_law (μ : Measure G) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Langlands.centralize μ) :=
  inferInstance

end OAI.NumberTheory.Langlands.ArithmeticIntersections
