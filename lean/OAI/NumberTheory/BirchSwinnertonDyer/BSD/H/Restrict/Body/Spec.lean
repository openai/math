module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Cut

/-!
# Specializing a score
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

variable (v : V)

/-- Specialization of an L² score. -/
def spec (z : Score X) : A.L v := A.R v (A.point z)

@[simp] theorem spec_score (c) : A.spec v (A.score c) = A.R v c := by simp [spec]
@[simp] theorem spec_zero : A.spec v 0 = 0 := by simp [spec]
@[simp] theorem spec_const (t) : A.spec v (Score.const t) = shift t 0 := by
  rw [← A.score_const,A.spec_score]
  simp

@[simp] theorem spec_scale_ind (x) (t) :
    A.spec v ((Score.ind x).scale t) = A.red v t x := by
  rw [← A.score_χ, ← A.score_scale,A.spec_score]; rfl

variable [CompleteSpace X] {f z : Score X} {t : ℝ}

theorem vol_spec (hz : z.L2) : vol (A.spec v z) = z.trace := by simp [spec,A.vol_point hz]

theorem spec_shift (hz : z.L2) (t) : A.spec v (z.shift t) = shift t (A.spec v z) := by
  obtain ⟨c,rfl⟩ := A.exists_score hz
  rw [← A.score_shift,A.spec_score,A.spec_score,Solar.map_shift]

theorem spec_mono (hf : f.L2) (hz : z.L2) (h : f ≤ z) :
    A.spec v f ≤ A.spec v z :=
  (A.R v).monotone (A.score_le.mp (by rwa [A.score_point hf,A.score_point hz]))

theorem spec_nonneg (hz : z.L2) (h : 0 ≤ z) : 0 ≤ A.spec v z := by
  rw [← A.spec_zero v]
  exact A.spec_mono v (by simp) hz h

theorem spec_le (hz : z.L2) (h : z ≤ Score.const t) : A.spec v z ≤ shift t 0 := by
  rw [← A.spec_const]
  exact A.spec_mono v hz (by simp) h

theorem spec_le_red (ht : 0 ≤ t) (hz : z.L2) (h : z ≤ Score.const t)
    {x} (hx : z.strict 0 ≤ x) :
    A.spec v z ≤ A.red v t x := by
  rw [← A.spec_scale_ind]
  exact A.spec_mono v hz ((Score.ind_L2 _).scale _) ((Score.le_scale_ind_iff ht _ _).mpr ⟨h,hx⟩)

theorem red_le_spec (ht : 0 ≤ t) (hz : z.L2) (h : 0 ≤ z)
    {x} (hx : x ≤ z.level t) :
    A.red v t x ≤ A.spec v z := by
  rw [← A.spec_scale_ind]
  exact A.spec_mono v ((Score.ind_L2 _).scale _) hz ((Score.scale_ind_le_iff ht _ _).mpr ⟨h,hx⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
