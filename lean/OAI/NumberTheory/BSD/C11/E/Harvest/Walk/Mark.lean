module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Model

/-! Linear measurements on marks. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

def entry (i j : Fin 2) : Mat →ₗ[ℝ] ℝ where
  toFun t := t i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cross (x y : Vec) : Mat →ₗ[ℝ] ℝ where
  toFun t := x ⬝ᵥ t.mat *ᵥ y
  map_add' _ _ := by rw [Herm.mat_add, Matrix.add_mulVec, dotProduct_add]
  map_smul' _ _ := by rw [Herm.mat_smul, Matrix.smul_mulVec, dotProduct_smul]; rfl

def quad (x : Vec) : Mat →ₗ[ℝ] ℝ where
  toFun t := t.quad x
  map_add' _ _ := by
    simp only [Herm.quad_eq]
    exact map_add (cross ..) _ _
  map_smul' _ _ := by
    simp only [Herm.quad_eq]
    exact map_smul (cross ..) _ _

def coefL (i : Fin 3) : Mat →ₗ[ℝ] ℝ where
  toFun t := coef t i
  map_add' t s := by fin_cases i <;> simp [coef] <;> ring
  map_smul' c t := by fin_cases i <;> simp [coef, mul_sub]

lemma coef_add (t s : Mat) (i : Fin 3) :
    coef (t+s) i = coef t i + coef s i := map_add (coefL i) t s

lemma coef_zero (i : Fin 3) : coef 0 i = 0 := map_zero (coefL i)

lemma coef_smul (c : ℝ) (t : Mat) (i : Fin 3) :
    coef (c • t) i = c * coef t i := map_smul (coefL i) c t

def gSide (l : Mat →ₗ[ℝ] ℝ) : Mark →ₗ[ℝ] ℝ := l.comp (LinearMap.fst ..)
def tSide (l : Mat →ₗ[ℝ] ℝ) : Mark →ₗ[ℝ] ℝ := l.comp (LinearMap.snd ..)

lemma axial (t : Mat) : ∑ i, coef t i • Herm.outer (axis i) = t := by
  ext i j
  simp only [Fin.sum_univ_three, Herm.add_apply, Herm.smul_apply, Herm.outer_apply]
  fin_cases i <;> fin_cases j <;> simp [axis, axisZ, coef]
  exact t.symm ..

lemma coef_axis (i j : Fin 3) :
    coef (Herm.outer (axis i)) j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [axis, axisZ, coef, Matrix.vecMulVec]

lemma stamp_expansion (l : Label) :
    (stamp l).cast ℝ = ∑ i, (if l i then (1:ℝ) else -1) • Herm.outer (axis i) := by
  ext i j
  simp only [Herm.cast_apply, stamp, Herm.mat_sum, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Herm.smul_apply, Herm.smul_apply, Herm.outer_apply, Herm.outer_apply]
  cases l k <;> simp [axis]

lemma coef_stamp (l : Label) (i : Fin 3) :
    coef ((stamp l).cast ℝ) i = if l i then 1 else -1 := by
  rw [stamp_expansion]
  change coefL i _ = _
  simp only [map_sum, map_smul]
  simp only [show ∀ t, coefL i t = coef t i from fun _ => rfl, coef_axis]
  simp

lemma stamp_injective : Function.Injective stamp := by
  intro l m h
  funext i
  have := congrArg (fun t => coef (Herm.cast ℝ t) i) h
  rw [coef_stamp, coef_stamp] at this
  revert this
  cases l i <;> cases m i <;> norm_num

lemma coef_nearest (t : Mat) (i : Fin 3) :
    coef (nearest t) i = if 0 ≤ coef t i then 1 else -1 := by
  simp only [nearest, coef_stamp, label, decide_eq_true_eq]

end OAI.NumberTheory.BSD.C11.E.Walk
