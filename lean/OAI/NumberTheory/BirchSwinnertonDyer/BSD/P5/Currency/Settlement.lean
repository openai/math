module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency.Exchange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Records
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency.Range
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity

/-!
# Global scaling identity on invariant coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory
open Common P4 Invariant Relative OpenPort P3 Germ
open scoped TensorProduct

open Potential

variable {S : Finset Nat.Primes} {X : Primary} {b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)}
  {E : Euler Nat.Primes} {σ : ℝ} {B : Basin} (g : Grant S X b E σ)

namespace Grant
include g

theorem statute (d : Datum B) : Statute S E σ d.degree (d.phi X b) := by
  have p := d.plots g.guarded g.entry g.idem default
  obtain ⟨ha,hsub⟩ := (P6.DiskTest.of_plots d S g.guarded ⟨X,g.entry⟩ _ p).1
  exact ⟨g.good,g.increment d,(decay d g.low g.idem).rapid S,p.normalized, ha,
    ((P6.DiskTest.sparse B S g.guarded ⟨X,g.entry⟩).mono hsub).chart⟩

/-- Comparison on absolute half-plane (via vanishing of discrepancy
on a right subchart, then harmonic identity with the atomicity result). -/
theorem right (d : Datum B) :
    AEOn (d.phi X b S) (fun z => 2 * d.degree * Real.log ‖(E.without S).L z‖)
      {z | σ + 1 < z.re} :=
  (g.statute d).right

/-- Global scaling, via harmonic identity from comparison twice. -/
theorem plane (d : Datum B) :
    d.phi X b S =ᵐ[volume] d.degree • (Datum.trivial B).phi X b S :=
  (g.statute d).plane (by simpa using g.statute (Datum.trivial B))

end Grant

theorem trivial_whole (B : Basin) (hs : Guarded S) (hx : Entry S X) :
    (Datum.trivial B).whole X S = P6.sectionPotential B S hs X hx := by
  rw [P6.sectionPotential_eq_def, Datum.whole, Datum.phi_eq _ hs hx (Datum.whole_idem X),
    Datum.leaf_one]
  unfold Datum.folio analyticY
  rw [analyticY_trivial]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency
