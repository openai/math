module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Expansions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Dyadic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory Limits Filter MeasureTheory TopologicalSpace BSDSpec Laurent
open Disk Exact
open scoped ENNReal Topology

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {X Y : B.C}

def unitPlate : Closed := ⟨0,1,zero_le_one⟩

/-- One block of the perturbation, across the lanes. -/
structure UnitSeries {X Y : ℤ → B.C} (b : ∀ j, Entry (X j) (Y j)) : Prop where
  expands (j) (z : ℂ) : ‖z‖ ≤ 1 →
    Tendsto (fun n => ∑ k ∈ Finset.range n, z^k • (b j).coeff unitPlate k)
      atTop (𝓝 ((b j).val z))
  bound : ∃ m : ℕ, ∀ t : ℝ, 0 ≤ t →
    (∑' j, ∑' k : ℕ, (k+1 : ℝ≥0∞) *
      B.cost ((b j).coeff unitPlate k) (-t - 2 * Real.log (k+1))) ≤
      ENNReal.ofReal ((2+t)^m)

variable {C : Canvas B}

/-- Differential (work on closed unit disk; outside can take
e.g. zero perturbation), formally square-zero expansion there,
and coefficient bound. Only coefficients marked with unitPlate matter. -/
structure UnitFamily (F : Family C) : Prop where
  aa (z j) : (F.a j).val z ≫ (F.a (j+1)).val z + (F.b j).val z ≫ (F.p (j+1+1)).val z = 0
  ab (z j) : (F.a j).val z ≫ (F.b (j+1)).val z + (F.b j).val z ≫ (F.c (j+1+1)).val z = 0
  pa (z j) : (F.p j).val z ≫ (F.a j).val z + (F.c j).val z ≫ (F.p (j+1)).val z = 0
  pb (z j) : (F.p j).val z ≫ (F.b j).val z + (F.c j).val z ≫ (F.c (j+1)).val z = 0
  formal : Formal F unitPlate
  a : UnitSeries F.a
  b : UnitSeries F.b
  c : UnitSeries F.c
  k : UnitSeries F.k

/-- Tameness along sequences tending to zero in some neighborhood. -/
def TameCenter (F : Family C) (G : ℂ → F.Fold) : Prop :=
  ∃ s ∈ 𝓝 (0 : ℂ), ∀ a : ℕ → ℂ, Tendsto a atTop (𝓝 0) → (∀ n, a n ∈ s) → Tame (G ∘ a)

/-- A sequence with regular pivots approaching the given grid. -/
def Approachable {R} (g : Grid B R) : Prop :=
  ∃ s : ℕ → Grid B R, Tame s ∧ Fills s ∧ CloseTerms s (fun _ => g) ∧
    ∀ n i, IsIso ((s n).p i) ∧ B.Priceable ((s n).p i)

/-- Given absolute summability somewhere: polar exceptional set,
curvature, approachability and value at exact center under tameness. -/
def Center (S : Spray B) (T : Torsion B) : Prop :=
  ∀ F : Family S.C, UnitFamily F →
    (∀ j z, ‖z‖ ≤ 1 → B.Priceable (F.rows.pivot j z)) ∧
    ∃ G : ℂ → F.Fold, (∀ z, ‖z‖ ≤ 1 → Folded F z (G z)) ∧
      ((∃ z, ‖z‖ < 1 ∧ F.rows.absSum z < ∞) →
       CopolarOn (fun z => F.rows.absSum z < ∞) (Metric.ball 0 1) ∧
       ∃ μ ν, CurvatureOn F.rows.Φ (Metric.ball 0 1) μ ν ∧
         ((G 0).Acyclic → TameCenter F G →
          Approachable (G 0) ∧ μ {0} = ν {0} ∧
            Near 0 F.rows.Φ (T.τ (G 0)) ∧ ExpMean F.rows.Φ 0 (T.τ (G 0))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
