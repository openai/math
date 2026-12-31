module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewAccess
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend

/-!
# Working-cylinder harbors

Best-past aperture gives a deterministic safe harbor whenever a closed
set has horizontal cones at a nonshrinking scale (even a subpower scale
would suffice).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set

lemma Harbor.valid_of_hCones {s : Set (X 4)} {r : ℝ}
    (hs : IsClosed s) (hr : r ∈ Ioc 0 1) (h : Aug.HCones s r) :
    Harbor.Valid ⟨s, r/2, some 0⟩ := by
  have hp := half_pos hr.1
  have hr' := (half_lt_self hr.1).le
  have h1 := hr'.trans hr.2
  refine ⟨hs, hp, h1, ?_⟩
  intro x _
  obtain ⟨v, hv, hin⟩ := h (X.tail x)
  specialize hin (x 0)
  rw [X.cons_tail] at hin
  refine ⟨X.cons (-(r/2)) v, ?_, ?_, ?_⟩
  · rw [X.norm_cons, norm_neg, Real.norm_of_nonneg hp.le]
    exact max_le h1 hv
  · change InwardAt s x _ (r/2)
    intro y hy hxy w hw t ht
    refine hin y hy (hxy.trans hr') w ?_ t ⟨ht.1, ht.2.trans hr'⟩
    have hv' : dist (X.cons (-(r/2)) v) (X.cons 0 v) = r/2 := by
      rw [dist_eq_norm, ← X.cons_sub, sub_self, sub_zero, X.norm_cons, norm_zero,
        norm_neg, Real.norm_of_nonneg hp.le, max_eq_left hp.le]
    exact (dist_triangle _ _ _).trans
      ((add_le_add hw hv'.le).trans (add_halves _).le)
  · intro i hi
    change some 0 = some i at hi
    cases hi
    rw [X.cons_zero]

namespace Scale

variable {K : Scale} {s : ℋ (Set (X 4))}

lemma safe_bestPast_of_hCones {r : ℋ ℝ}
    (hs : Ev (IsClosed s)) (hr : Ev (r ∈ Ioc 0 1)) (hl : K.Lo 0 r)
    (h : Ev (Aug.HCones s r)) :
    K.Safe (Harbor.bestPast s) := by
  apply safe_bestPast (δ := r/2)
  constructor
  · evt [hs, hr, h]
    exact Harbor.valid_of_hCones hs hr h
  · have ht := hl.mul (K.const_mag (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)).lo
    rw [zero_add] at ht
    exact ht.congr (Ev.all (div_eq_mul_inv _ _).symm)

lemma safe_bestPast_of_geom (C : ℝ)
    (h : Ev (1 ≤ C ∧ IsClosed s ∧ Aug.HCones s C⁻¹)) :
    K.Safe (Harbor.bestPast s) := by
  have hone : 1 ≤ C := Ev.const_iff.mp (h.mono fun h => h.1)
  have hp : 0 < C⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hone)
  exact safe_bestPast_of_hCones (h.mono fun h => h.2.1)
    (Ev.all ⟨hp, inv_le_one_of_one_le₀ hone⟩)
    (K.const_mag hp.ne').lo (h.mono fun h => h.2.2)

end Scale

namespace Ep

variable [Epoch] {a : ℋ ℝ}

lemma Rims.work_safe (h : Rims) (ha : Ev (a ∈ levels)) : K.Safe (workH a) := by
  obtain ⟨C, hC⟩ := h.point
  change K.Safe (Harbor.bestPast (work a))
  apply Scale.safe_bestPast_of_geom C
  evt [hC, ha]
  exact ⟨hC.one_le, (hC.work a ha).closed, (hC.work a ha).cones⟩

lemma workH_small [Cur] (a : ℝ) : (workH a).δ ≤ 0.01 :=
  Harbor.pastAperture_le _

lemma work_access : (View.all K (X 4)).Access (workV a) (workH a).picks :=
  View.picks_access (H := workH a)

lemma work_self_access : (workV a).Access (workV a) (workH a).picks :=
  View.picks_self_access (H := workH a)

lemma work_before : Ev (∀ x, ∀ y ∈ (workH a).picks x, y 0 ≤ x 0) :=
  View.bestPast_before (work a)

lemma Rims.work_reg {x : ℝ} (h : Rims) (ha : Ev (a ∈ levels)) : (workV a).Reg x :=
  (h.work_safe ha).reg

lemma Rims.work_through_reg {x : ℝ} (h : Rims) (ha : Ev (a ∈ levels)) (b : ℋ ℝ) :
    ((workV a).restrict fun y => Ev (y 0 ≤ b)).Reg x :=
  (h.work_safe ha).reg_of_access (fun _ hy => hy.1)
    (work_self_access.through work_before b)

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
