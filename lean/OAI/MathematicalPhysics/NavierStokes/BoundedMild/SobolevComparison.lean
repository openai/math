module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.LocalTheory
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing

/-! # Agreement of Sobolev and bounded mild solutions

The unforced Sobolev solution is also a bounded mild solution.
It lives as long since it can't break down with bounded speed.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace BoundedMild
open scoped FastNormed FastVector FastLp FastSob

variable {w : Weight} {ν : ℝ} {f : HartleySpace w R3}

private theorem path (hw : SobolevSolution.Good w) (hν : 0 < ν) {T : ℝ}
    (hT : T < SobolevSolution.lifespan ν 1 f) :
    Solves ν (f.toLp ⊤) T (fun t => (SobolevSolution.solution ν 1 f t).toLp ⊤) := by
  refine (solves_iff hν).mpr ?_
  exact (SobolevSolution.Smoothing.formula hw.1 le_top le_top (by simp) le_rfl hν hT).congr
    (fun _ _ => rfl) (fun _ _ _ _ => by rw [Shift.term, neg_smul, one_smul]; rfl)

theorem solution_toLp (hw : SobolevSolution.Good w) (hν : 0 < ν) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < SobolevSolution.lifespan ν 1 f) :
    solution ν (f.toLp ⊤) t = (SobolevSolution.solution ν 1 f t).toLp ⊤ :=
  ((maximal hν (path hw hν ht')).2 ⟨ht, le_rfl⟩).symm

theorem lifespan_toLp (hw : SobolevSolution.Good w) (hν : 0 < ν) (f : HartleySpace w R3) :
    lifespan ν (f.toLp ⊤) = SobolevSolution.lifespan ν 1 f := by
  apply le_antisymm <;> by_contra! h <;>
    obtain ⟨T, hT, hT'⟩ := EReal.exists_between_coe_real h
  · obtain ⟨B, hB⟩ := (solves hν hT').bdd
    refine hT.not_ge (SobolevSolution.Smoothing.continue_top hw hν B ?_).le
    intro t ht ht'
    rw [← solution_toLp hw hν ht.1 ht']
    exact hB ht
  · exact hT.not_ge (maximal hν (path hw hν hT')).1.le

theorem velocity_toLp (hw : SobolevSolution.Good w)
    (hν : 0 < ν) {a : HartleySpace w R3} {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < SobolevSolution.lifespan ν 1 a) :
    velocity ν (a.toLp ⊤) t = SobolevSolution.solution ν 1 a t := by
  rw [velocity, solution_toLp hw hν ht ht']
  exact coe_contRep_eq (HartleySpace.toLp_ae hw.1 le_top _) (HartleySpace.continuous hw.1 _)

end BoundedMild

end

end OAI.MathematicalPhysics.NavierStokes
