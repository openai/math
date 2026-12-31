module

public import OAI.NumberTheory.Langlands.AG.ChartedLocalDegree
public import OAI.NumberTheory.Langlands.AG.EulerPositive
public import OAI.NumberTheory.Langlands.AG.AffSpace.AffPos

/-!
# Positivity of local degrees on perfect-QP charts
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space Cy
variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [Good (pt k)] [ChartChow k]
  [FlatCyclesAPI k] [ChowModelAPI k] [FlatAPI k] [TotalChowAPI k]
  [LocalDegreeAPI k] [ChowPointAPI k] [LineCutAPI k]
  [ChartDimAPI k] [ChartNormalization k] [ECyAPI k]

theorem affPos : AffPosAPI k where
  degree {X} hx {ι} _ {n} hn hd {f x} hi {z} hz := by
    subst n
    have : Good X := hx.good
    obtain ⟨w,hw,e⟩ := classMap_surj (ECy.eval_grade (𝟙 X) z)
    have hc (p : X.Pt) : 0 ≤ w p ∧
        (w p ≠ 0 ↔ HasDim p (Nat.card ι) ∧ ECy.coeff p z ≠ 0) := by
      by_cases hp : HasDim p (Nat.card ι)
      · obtain ⟨r,hr,h⟩ := ECy.coeff_eval hx.charted hd hx.chart p hp
        rw [← topCoeff_class hx hd p hp hw, e, h, ptMap_id]
        exact ⟨mul_nonneg hr.le (hz p hp), by simp [hp, hr.ne']⟩
      · have : w p = 0 := by
          contrapose hp
          exact (hd.hasDim_iff ..).mpr (mem_graded.mp hw p (Finsupp.mem_support_iff.mpr hp))
        simp [hp, this]
    rw [← e]
    obtain ⟨h1,h2⟩ := (AffSpace.posOver (x ≫ f) f x rfl hi).2 w hw fun p _ => (hc p).1
    refine ⟨h1, h2.trans ?_⟩
    simp_rw [mem_carrier_iff, (hc _).2, pt_le_iff]
    simp_rw [and_left_comm]

end OAI.NumberTheory.Langlands.AG
