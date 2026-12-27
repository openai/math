module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Swift.Swift


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Charts
open _root_.CategoryTheory CategoryTheory SharedCat Depth P3 Vol Paired Germ Potential Fold TopologicalSpace
open scoped ENNReal

variable {P : Probe} [P.Saturated] {U : Opens ℂ} {g : ℂ → ℂ}
variable (hg : Substitution U g) (i : Precision.Index) (D : Disk) (hD : D.set ⊆ U)

def counts (q : Pair (i.site P).RAb ℤ) (j : ℤ) : ℝ≥0∞ :=
  elen (q.complex.homology j)

/-- Level germ functor after substitution. -/
abbrev lane : Entire (Ban ℂ P) ⥤ (i.site P).RAb :=
  ArcCat.ofEntire ⊤ ⋙ ArcCat.pull hg.analytic ⋙ PV.sheaf i D hD

/-- Substituted growth realization. -/
abbrev union : EntCat (Ban ℂ P) ⥤ (i.site P).RAb :=
  growth (lane hg i D hD)

variable (Q : Pair (EntCat (Ban ℂ P)) ℤ) (s : Speed)

/-- Disk cohomology length at level s. -/
def fixed (j : ℤ) : ℝ≥0∞ :=
  counts i ((realize Q s).map (lane hg i D hD)) j

/-- Disk cohomology length at growth realization. -/
def lengths (j : ℤ) : ℝ≥0∞ :=
  elen ((Q.map (union hg i D hD)).complex.homology j)

variable {Q}

theorem fixed_lengths (h : Fold.Strict Ban.rank Q) :
    fixed hg i D hD Q s = lengths hg i D hD Q :=
  (Swift.measurement h s hg i D hD (Lv.flow_eq hg ..)).1

theorem euler (h : Fold.Strict Ban.rank Q) :
    (∑' j, fixed hg i D hD Q s j) < ∞ ∧
    (Jensen.potMass (realize Q s).blocks.p).integral (countZeros g D) =
      ∑' j, (-1)^j * (fixed hg i D hD Q s j).toReal := by
  exact (Swift.measurement h s hg i D hD (Lv.flow_eq hg ..)).2.1

theorem finite (h : Fold.Strict Ban.rank Q) (j : ℤ) : lengths hg i D hD Q j < ∞ := by
  let s : Speed := ⟨1, zero_lt_one⟩
  exact (ENNReal.le_tsum j).trans_lt (Swift.measurement h s hg i D hD (Lv.flow_eq hg ..)).2.2.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Charts
