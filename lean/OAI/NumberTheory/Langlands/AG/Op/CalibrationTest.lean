module

public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.Op.Calibrated
import OAI.NumberTheory.Langlands.AG.Op.Rescale

/-! Uniqueness of calibration. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
    {X L D : Space k} {j : D ⟶ X ×ₛ L}

lemma Calibrated.coh {a : Op j} {d : ℤ} (ha : a.Calibrated d) :
    GradedIso (fun w : A X => (A.pull prod.fst w).thenAs a (Category.comp_id j)) d := by
  have g := ha.iso (BRep.id X) (prod.isPullback X L) (.id_vert _) (𝟙 X)
    (q := j) (c := 𝟙 D) (by exact .id_horiz _) (Category.comp_id j)
  erw [Op.base_id] at g
  exact g

variable [Good (pt k)] [CycleAPI k] [ChowPointAPI k]

lemma pt_span (w : A (pt k)) : ∃ c : ℚ, w = c • (1 : A (pt k)) := by
  refine ⟨ptDeg k (w.eval (ptClass k)), (pt_duality k).ext ?_⟩
  unfold eval
  rw [smul_act, LinearMap.smul_apply]
  change _ = ptDeg k (w.eval (ptClass k)) • (unit _).eval (ptClass k)
  rw [unit_eval]
  exact (ptDeg_spec _).symm


variable [IsAlgClosed k] [OpDetectAPI k]

lemma Calibrated.test {a b : Op j} {d : ℤ} (ha : a.Calibrated d)
    (hb : b.HasDegree d) (l : pt k ⟶ L)
    (h : ∀ (x : pt k ⟶ X) (c : ℚ),
      b.base (pb.isPullback j (prod.lift x l)) = c • a.base (pb.isPullback ..) → c = 1) :
    b = a := by
  obtain ⟨w,rfl⟩ := ha.coh.bijective.surjective b
  dsimp only at h ⊢
  have d0 : w.HasDegree 0 := (ha.coh.degree w 0).mp (by simpa)
  suffices w = 1 by rw [this,map_one,A.one_def,unit_thenAs _ ha.rep]
  apply sub_eq_zero.mp
  apply OpDetectAPI.zero ((graded _ 0).sub_mem d0 (HasDegree.one _))
  intro x
  obtain ⟨c,e⟩ := pt_span (A.pull x w)
  rw [map_sub,map_one,e]
  suffices c = 1 by rw [this,one_smul,sub_self]
  apply h x c
  rw [thenAs_base _ _ (BRep.id _) ha.rep (.id_vert _) (pb.isPullback ..) (Category.comp_id _)]
  rw [← A.pull_apply, ← A.pull_comp, prod.lift_fst,e,A.one_def, smul_thenAs,
      unit_thenAs _ (ha.rep.base (pb.isPullback ..))]

end OAI.NumberTheory.Langlands.AG.Op
