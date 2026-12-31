module

public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
public import OAI.NumberTheory.Langlands.GradeDefs
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.EN.Grade
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Tactic.LinearCombination

/-!
# Joint grading inequality

Paper 9 SW R3, `sw:R3:joint`. Heat the first factor of the references
until they split. Heating gain for J against x is bounded below
using the mixed Lipschitz estimate and the Busemann limit; this avoids
passing through stage solar maps.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN _root_.Filter Topology

variable {K : LabelKit} {G H : Geo K} {A B : Lab K}
  {T : Test G} {f : Family G}

namespace Interaction.Law

variable {J : Interaction G H} (h : J.Law)
include h

theorem at_anchor_left (z : State H A) (s : ℝ) : J (anchor G A s) z = s * lon z := by
  rw [anchor, h.warm_left, h.zero_left, zero_add]

theorem at_anchor_right (x : State G A) (s : ℝ) : J x (anchor H A s) = s * lon x := by
  rw [anchor, h.warm_right, h.zero_right, zero_add]

theorem same_rate (A) : rate H A = rate G A := by
  simpa [lon_anchor] using
    ((h.at_anchor_left (anchor H A 1) 1).symm.trans (h.at_anchor_right ..))

theorem le_heat_right (x : State G (A.prod B)) (z) {s : ℝ} (hs : 0 ≤ s) :
    J x z + s * lon (grade x).1 ≤ J x (heat (.fst ..) z s) := by
  let p := Piece.fst A B
  have hl := tendsto_entropy p x 0
  rw [entropy_zero, sub_zero] at hl
  let C := J x z + dist z 0 * dist x 0
  have hlim := ((tendsto_const_nhds (x := J x z)).sub <|
    (hl.add (tendsto_const_nhds.div_atTop (a := C) tendsto_id)).const_mul s)
  rw [add_zero] at hlim
  rw [lon_grade_fst, mul_neg, ← sub_eq_add_neg]
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop s] with t hst
  have ht := hs.trans_lt hst
  let y : State G (A.prod B) := heat p 0 t
  let u : State H (A.prod B) := heat p 0 t
  have a : J y u = t ^ 2 * rate G A := by
    unfold y u p
    rw [heat_at_zero G _ ht.le, heat_at_zero H _ ht.le, readLine_fst, readLine_fst,
      h.passive_right, h.at_anchor_right, lon_anchor]
    ring
  have b := le_of_abs_le (h.lip_left y x u)
  rw [dist_comm y x] at b
  have c : dist u 0 ^ 2 = t ^ 2 * rate G A :=
    (dist_heat_self_sq _ _ ht.le).trans (by rw [h.same_rate])
  have d : J x u - J x (heat p z t) ≤ dist z 0 * dist x 0 := by
    rw [dist_comm z]
    exact (le_of_abs_le (h.lip_right ..)).trans
      (mul_le_mul_of_nonneg_right (dist_heat_le ..) dist_nonneg)

  have low : (t^2 * rate G A - dist x y ^ 2) / 2 ≤ J x (heat p z t) + dist z 0 * dist x 0 := by
    linear_combination b - a + d + c/2 + sq_nonneg (dist x y - dist u 0)/2
  have co := (h.concave x).2 (Set.mem_univ z) (Set.mem_univ (heat p z t))
    (div_nonneg hs ht.le) ((div_le_one ht).mpr hst.le)
  rw [show interp z (heat p z t) (s/t) = heat p z s from Tits.interp_ray_div _ _ hs hst.le] at co
  change J x z - s * ((dist x y ^ 2 - t ^ 2 * rate G A) / (2*t) +
    (J x z + dist z 0 * dist x 0) / t) ≤ J x (heat p z s)
  linear_combination co + (s/t) * low

end Interaction.Law

namespace Family.Works

open Langlands

variable [IsCone G] (h : f.Works T)
include h

omit [IsCone G] in
theorem aug_coneAdd (z : T.Refs A) {x y} (hx : x ∈ (f A).dom) (hy : y ∈ (f A).dom) :
    coneAdd x y ∈ (f A).dom ∧
      f.aug T z x + f.aug T z y ≤ f.aug T z (coneAdd x y) := by
  have h0 : 0 ≤ (1/2:ℝ) := by norm_num
  have h1 : (1/2:ℝ) ≤ 1 := by norm_num
  have hm := (f A).concave.1 hx hy h0 h1
  have co := (f.aug T z).concave.2 hx hy h0 h1
  refine ⟨(h.law.map_dilate hm (by norm_num : (0:ℝ) ≤ 2)).1, ?_⟩
  rw [coneAdd, h.aug_dilate _ hm (by norm_num)]
  linear_combination 2 * co

/-- Split references improve under grading of the input.
Heat the input; split; undo the heat. -/
theorem aug_grade_split (z : T.Refs A) (w : T.Refs B)
    {x} (hx : x ∈ (f (A.prod B)).dom) :
    (grade x).1 ∈ (f A).dom ∧ (grade x).2 ∈ (f B).dom ∧
      f.aug T (T.tens z w) x ≤ f.aug T z (grade x).1 + f.aug T w (grade x).2 := by
  let F := f.aug T (T.tens z w)
  let S := {y | y ∈ F.dom ∧ F x ≤ F y}

  suffices hv : (grade x).1 ⊗ₑ (grade x).2 ∈ S by
    obtain ⟨ha, hb⟩ := (h.adds.dom ..).mp hv.1
    exact ⟨ha, hb, hv.2.trans (h.aug_tens z w ha hb).le⟩
  refine (F.isClosed _).mem_of_tendsto
    ((tendsto_gradeAt x).fst_nhds.tens (tendsto_gradeAt x).snd_nhds) ?_
  let p := Piece.fst A B
  have mem t : readLine G p t ∈ (f (A.prod B)).dom := by
    rw [readLine_fst]
    exact (h.adds.dom ..).mpr ⟨(h.law.anchor A t).1, h.law.zero_mem B⟩
  have eq t : f.aug T (T.tens z w) (readLine G p t) =
      ∑ i, T.w i * (t * lon (z i)) := by
    rw [readLine_fst, h.aug_tens z w (h.law.anchor A t).1 (h.law.zero_mem B),
      h.aug_zero, add_zero, h.aug_apply, (h.law.anchor ..).2, zero_add]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (T.w i * ·) ((h.testLaw.law i).at_anchor_left _ _)
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨hm, h1⟩ := h.aug_coneAdd (T.tens z w) hx (mem t)
  rw [← heat_eq_coneAdd_readLine p x ht] at hm h1
  obtain ⟨hm', h2⟩ := h.projects z w _ hm
  obtain ⟨hm'', h3⟩ := h.aug_coneAdd (T.tens z w) hm' (mem (-t))
  have e : coneAdd (splitProj (heat p x t)) (readLine G p (-t)) =
      (gradeAt x t).1 ⊗ₑ (gradeAt x t).2 := by
    unfold splitProj
    rw [readLine_fst, coneAdd_tens, coneAdd_anchor, coneAdd_zero]
    rfl
  rw [e] at hm'' h3
  refine ⟨hm'', ?_⟩
  rw [eq] at h1 h3
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib] at h3
  exact ((add_neg_cancel_right ..).symm.le.trans
    (add_le_add_left (h1.trans h2) _)).trans h3

/-- Joint grading. Supply splitting identities at late heat times for
the references; in particular this will apply to emitters. -/
theorem aug_grade (u : T.Refs (A.prod B)) (z : T.Refs A) (w : T.Refs B)
    (hu : ∀ i, 0 < T.w i → ∀ᶠ s in atTop,
      heat (.fst ..) (u i) s = warm (z i) s ⊗ₑ w i)
    {x} (hx : x ∈ (f (A.prod B)).dom) :
    (grade x).1 ∈ (f A).dom ∧ (grade x).2 ∈ (f B).dom ∧
      f.aug T u x ≤ f.aug T z (grade x).1 + f.aug T w (grade x).2 := by
  have h0 : ∀ᶠ s in atTop, ∀ i, 0 < T.w i → heat (.fst ..) (u i) s = warm (z i) s ⊗ₑ w i :=
    eventually_all.mpr fun i => eventually_all.mpr (hu i)
  obtain ⟨s, hs, hu'⟩ := ((eventually_ge_atTop 0).and h0).exists
  let v : T.Refs A := fun i => warm (z i) s
  let D := ∑ i, T.w i * (s * lon (grade x).1)
  have hi : f.aug T u x + D ≤ f.aug T (T.tens v w) x := by
    simp only [h.aug_apply, add_assoc]
    gcongr
    unfold Test.value D
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add]
    rcases (h.testLaw.nonneg i).eq_or_lt with e|e
    · simp [← e]
    · apply mul_le_mul_of_nonneg_left _ e.le
      simpa only [Test.tens, v, hu' i e] using (h.testLaw.law i).le_heat_right x (u i) hs

  have hi' : f.aug T v (grade x).1 = f.aug T z (grade x).1 + D := by
    simp only [h.aug_apply, Test.value, D, v]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(h.testLaw.law i).warm_right, mul_add]
  obtain ⟨ha, hb, hv⟩ := h.aug_grade_split v w hx
  rw [hi', add_right_comm] at hv
  exact ⟨ha, hb, le_of_add_le_add_right (hi.trans hv)⟩

end Family.Works
end OAI.NumberTheory.Langlands.BlochKato
