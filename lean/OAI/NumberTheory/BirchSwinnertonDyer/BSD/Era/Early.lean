module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted.SonarWeighted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Supported
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Rankin
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Unit


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era

open Common BSDSpec Abelian Sonar.Weighted
open P6.Interpolation

variable {A : Points ℚ}

theorem criterion (h : A.IsAV) (hd : A.dim = 1) :
    Criterion A (ordinary A) (Real.log 2 / 2) := by
  convert criterion_ordinary h (h.edgeLog hd).squareLog using 1
  rw [(Trace.Moment.elliptic _ h hd).2, Int.cast_one]
  ring

variable [EC.HalfPlane]

private lemma coefficients (E : EC ℚ) :
    0 < E.spec.B ∧ E.spec.euler.HasLeading E.spec.rank E.spec.B := by
  rw [E.spec_B, rank_eq, E.spec_euler]
  have hb := bsd_two E
  have hl := hb.hasLead_of_nonzero (fun _ => EC.HalfPlane.nonzero E)
  refine ⟨lt_of_le_of_ne ?_ (Ne.symm ?_), hasLeading_ofCovariant _ ?_⟩
  · rw [← hb.2]
    exact norm_nonneg _
  · simpa using hl.ne_zero
  · refine hl.congr (fun z hz => ?_)
    rw [E.entireL_eq_L (by simp; linarith), AV.L, add_sub_cancel_left]

theorem data (h : A.IsAV) (hd : A.dim = 1) :
    0 < A.B ∧ A.euler.HasLeading A.rank A.B :=
  coefficients ⟨h.av, h.av.spec_dim.symm.trans hd⟩

theorem weighted (h : A.IsAV) (hd : A.dim = 1) :
    Result A (ordinary A) (Real.log 2 / 2) := by
  obtain ⟨hp,hl⟩ := data h hd
  convert result_ordinary h (h.edgeLog hd).squareLog hp hl using 1
  rw [(Trace.Moment.elliptic _ h hd).2, Int.cast_one]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era
