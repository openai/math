module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JetsPerform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.LiftImpl

/-!
# Lifting global jet splittings
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open BSD.P3 Jets BSD.SharedCat Log

variable (R : Realization) [R.World]

theorem jetLift : R.JetLift := by
  exact LiftImpl.lift R

theorem perform_allows_iff {x} (f : R.Operator x) (d) :
    (∀ (m : ℕ) [NeZero m], (R.stage x m).Allows (R.perform x m f) d) ↔ f.Admits d :=
  (R.jetLift.admits_iff f d).symm

open Classical in
/-- Splitting operator. -/
def jetSplit (x) (A B : Job) : R.Operator x :=
  if h : ∃ f, R.JetFactors x f A B then h.choose else 0

variable {R} {x : ℝ} {A B : Job} {d : Pole}

theorem JetSplit.factors (h : R.JetSplit x A B d) :
    R.JetFactors x (R.jetSplit x A B) A B := by
  rw [jetSplit, _root_.dite_eq_left (R.jetLift.factors h)]
  exact (R.jetLift.factors h).choose_spec

theorem JetSplit.admits (h : R.JetSplit x A B d) : (R.jetSplit x A B).Admits d :=
  (R.perform_allows_iff ..).mp fun m _ => (h.factors m).allows (h m)

theorem JetSplit.nonneg (h : R.JetSplit x A B d) : 0 ≤ d := (h 1).nonneg

theorem JetFactors.tidy {ι : Type} {x : ι → ℝ} {A B : ι → Job} {d : ι → Pole}
    {f : ∀ i, R.Operator (x i)} {b : Budget ι}
    (h : ∀ i, R.JetFactors (x i) (f i) (A i) (B i))
    (hd : WidthOK b (fun i => (d i)⁺))
    (ha : ∀ i, (f i).Admits (d i)) : TidyMotion R.plot b f := by
  simpa only [mul_one] using R.jetLift.tidy h (.one (R.tidy_sWire b x)) hd (by simpa)

theorem JetSplit.tidy {ι : Type} {x : ι → ℝ} {A B : ι → Job} {d : ι → Pole}
    {b : Budget ι} (h : ∀ i, R.JetSplit (x i) (A i) (B i) (d i))
    (hd : WidthOK b d) : TidyMotion R.plot b (fun i => R.jetSplit (x i) (A i) (B i)) :=
  JetFactors.tidy (fun i => (h i).factors)
    (by simpa only [posPart_eq_self.mpr (h _).nonneg]) (fun i => (h i).admits)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
