module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrLead

/-!
# Convenience lemmas for leads and unit scales
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lead

open SmoothBranching.Ultra

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Hy ℝ} {x y : Hy E} {x' y' : E}

lemma ap1 {g : Hy (E →L[ℝ] F)} {g' : E →L[ℝ] F}
    (hg : Lead g 1 g') (h : Lead x s x') : Lead (g x) s (g' x') := by
  simpa only [one_mul] using hg.clm_apply h

lemma smul1 {c : Hy ℝ} {c' : ℝ} (hc : Lead c 1 c') (h : Lead x s x') :
    Lead (c • x) s (c' • x') := by
  simpa only [one_mul] using hc.smul h

lemma mul1 {a b : Hy ℝ} {a' b' : ℝ} (ha : Lead a 1 a') (hb : Lead b s b') :
    Lead (a * b) s (a' * b') :=
  ha.smul1 hb

lemma sub_little (h : Lead x s x') (g : Lead y s y') (e : x' = y') :
    ‖x - y‖ ≺₀ s := by
  apply Lead.little
  simpa only [e, sub_self] using h.sub g

lemma sub_little_real {x y : Hy ℝ} {x' y' : ℝ}
    (h : Lead x s x') (g : Lead y s y') (e : x' = y') : x - y ≺₀ s := by
  apply (abs_same _).2.trans_little
  exact h.sub_little g e

lemma congr_little_real {x y : Hy ℝ} {x' : ℝ}
    (h : Lead x s x') (e : x - y ≺₀ s) : Lead y s x' :=
  h.congr_little ((abs_same _).1.trans_little e)

lemma apSq {g : Hy (E →L[ℝ] F)} {g' : E →L[ℝ] F}
    (hg : Lead g s g') (h : Lead x s x') : Lead (g x) (s^2) (g' x') := by
  simp only [sq]; exact hg.clm_apply h

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lead
