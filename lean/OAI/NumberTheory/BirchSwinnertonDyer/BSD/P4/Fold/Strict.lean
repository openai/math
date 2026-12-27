module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Thin


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Depth BSD.Bound BSD.P3.Paired BSD.P3.Vol
open scoped ENNReal

namespace BSD.P4.Fold

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
  {ι : Type*}

structure Ready (u : ι → ℝ) (a : ℝ) (l : ι → Label) : Prop where
  delay : ∀ i, a ≤ (l i).a
  budget : Poly u (fun i => (l i).K)

def Runs {X Y : ι → DSeq (Formal C)} (u : ι → ℝ) (a : ℝ)
    (F : ∀ i, Mat (X i) (Y i)) : Prop :=
  ∃ l, Ready u a l ∧ EWt u l (fun _ => 0) F

/-- Hypothesis for folding a recurrence without right-sector
estimates. -/
structure Swift (r : C → ℝ≥0∞) (Q : Pair (EntCat C) ℤ) : Prop where
  nonneg : ∀ n, (Q.R n).seq.toShape.Nonneg
  thin : ThinLanes r (fun n => (Q.R n).seq.base)
  runs : ∃ a : ℝ, 0 < a ∧ ∀ t : Tag,
    Runs (fun n : ℤ => ↑n) a (fun n => ((Q.blocks - Blocks.basic _).get t n).mat)

variable [Linear ℂ C]

noncomputable abbrev pointMat {X Y : DSeq (Formal C)} (F : Mat X Y) (z : ℂ) :
    Mat X.base Y.base :=
  Mat.of fun y x => Formal.eval (F y x) z

/-- Evaluation bound with uniform positive delay and course. -/
def East {X Y : ι → DSeq (Formal C)} (u : ι → ℝ)
    (F : ∀ i, Mat (X i) (Y i)) : Prop :=
  let v (p : ι × ℂ) := |u p.1| + ell ‖p.2‖
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ l, Ready v a l ∧
    PWt v l (fun p => Course b p.2) (fun p => pointMat (F p.1) p.2)

/-- Strict recurrence hypothesis, sufficient for folding and for
potential estimates. -/
structure Strict (r : C → ℝ≥0∞) (Q : Pair (EntCat C) ℤ) : Prop extends Swift r Q where
  east : ∀ t : Tag, East (fun n : ℤ => ↑n) (fun n => ((Q.blocks - Blocks.basic _).get t n).mat)

end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
