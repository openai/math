module

public import OAI.NumberTheory.Langlands.GradeDefs
public import OAI.NumberTheory.Langlands.EntropySplit
public import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.CapPair
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Longitude estimate in grading

Quantitative part of `Wflag:prop:EN1-grade` (before taking any limit in the
space): the quotient longitude at finite time estimates minus entropy from
above, with error controlled by norm square drop divided by twice the time.
This implies entropy bounds under one-sided caps.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A B : Lab K} {t : ℝ}

section

variable (x : State G (A.prod B))

lemma entropy_fst_split_le : -lon (split x).1 ≤ entropy (.fst ..) x := by
  have h := tendsto_entropy (.fst ..) (splitProj x) 0
  rw [entropy_zero, sub_zero, splitProj, entropy_fst] at h
  have k := tendsto_entropy (.fst ..) x 0
  rw [entropy_zero, sub_zero] at k
  apply le_of_tendsto_of_tendsto h k
  filter_upwards [eventually_gt_atTop 0] with t ht
  gcongr
  have a := dist_splitProj_le x (anchor G A t ⊗ₑ (0 : State G B))
  rw [splitProj_tens] at a
  rw [heat_at_zero _ _ ht.le, readLine_fst]
  exact a

lemma lon_gradeAt_ge (ht : 0 ≤ t) :
    -entropy (.fst ..) x ≤ lon (gradeAt x t).1 := by
  have h := entropy_fst_split_le (heat (.fst ..) x t)
  rw [entropy_heat _ _ ht] at h
  dsimp only [gradeAt]
  rw [lon_warm]
  linear_combination h

lemma norm_drop_gradeAt (ht : 0 ≤ t) :
    dist (gradeAt x t).1 0 ^ 2 + dist (gradeAt x t).2 0 ^ 2 +
      2*t*(lon (gradeAt x t).1 + entropy (.fst ..) x) ≤ dist x 0 ^ 2 := by
  have h := (pow_le_pow_left₀ dist_nonneg
    (dist_splitProj_zero_le (heat (.fst ..) x t)) 2).trans (dist_heat_sq_le _ x 0 ht)
  rw [entropy_zero, splitProj, dist_tens_zero_sq] at h
  dsimp only [gradeAt]
  rw [lon_warm, dist_warm_zero_sq]
  linear_combination h

lemma tendsto_lon_gradeAt :
    Tendsto (fun t => lon (gradeAt x t).1) atTop (𝓝 (-entropy (.fst ..) x)) := by
  have h : Tendsto (fun t : ℝ => dist x 0 ^ 2 / 2 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h' := h.add_const (-entropy (.fst ..) x)
  rw [zero_add] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · exact (eventually_ge_atTop _).mono fun _ ht => lon_gradeAt_ge x ht
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← sub_le_iff_le_add, le_div_iff₀ ht]
    linear_combination norm_drop_gradeAt x ht.le / 2 +
      sq_nonneg (dist (gradeAt x t).1 0) / 2 + sq_nonneg (dist (gradeAt x t).2 0) / 2

end

lemma entropy_coord (p : Piece A B) (x : State G A) :
    entropy (.fst ..) (push p.coord x) = entropy p x :=
  entropy_push_of p.coord p _ (fun _ _ => Iff.rfl) x

variable [Split G] {L : ALab K} {l u : ℝ}

lemma Low.entropy_fst_le {x : State G (L.lab.prod B)} (h : Low L (.fst ..) x l) :
    entropy (.fst ..) x ≤ -(l * rate G L.lab) := by
  rw [← neg_le_neg_iff, neg_neg]
  apply ge_of_tendsto (tendsto_lon_gradeAt x)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hh := h.heat_add (.fst ..) (fun _ _ he => he) ht
  have k : Low L (.id _) (split (heat (.fst ..) x t)).1 (l+t) :=
    (splitRetraction_split G).low_fst (.id _) hh
  have a := k.le_lon
  dsimp only [gradeAt]
  rw [lon_warm]
  linear_combination a

lemma Low.entropy_le {p : Piece A L.lab} {x : State G A} (h : Low L p.toMap x l) :
    entropy p x ≤ -(l * rate G L.lab) := by
  rw [← entropy_coord]
  exact Low.entropy_fst_le (L := L) (h.push p.coord (.fst ..) (fun _ => rfl))

lemma High.le_entropy_fst {x : State G (L.lab.prod B)}
    (h : High ((Shift.reg L).onFst _) x u) :
    -(u * rate G L.lab) ≤ entropy (.fst ..) x :=
  (neg_le_neg ((splitRetraction_split G).high_fst h).lon_le).trans (entropy_fst_split_le x)

lemma High.le_entropy {p : Piece A L.lab} {x : State G A} (h : High (p.shift L) x u) :
    -(u * rate G L.lab) ≤ entropy p x := by
  rw [← entropy_coord]
  apply High.le_entropy_fst (L := L)
  exact h.push p.coord _ (fun _ _ => p.coord.apply_symm_apply _)

lemma Low.entropy_nonpos {p : Piece A L.lab} {x : State G A} (h : Low L p.toMap x 0) :
    entropy p x ≤ 0 := by
  simpa using h.entropy_le

end OAI.NumberTheory.Langlands.EN
