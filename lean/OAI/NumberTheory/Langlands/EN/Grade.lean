module

public import OAI.NumberTheory.Langlands.EN.GradeEntropy
public import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

/-!
# Grading

Main metric results (`Wflag:prop:EN1-grade`, `Wv:gates:flagtheorem`):
convergence, nonexpansive split retraction (hence also displacement
tests, see `SplitTest`), longitude formulas.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Langlands

open Langlands.Lab _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K} {s t : ℝ}

section GradeAt

variable (x y : State G (A.prod B))

lemma splitProj_heat (t : ℝ) :
    splitProj (heat (.fst ..) x t) = warm (gradeAt x t).1 t ⊗ₑ (gradeAt x t).2 := by
  simp only [splitProj, gradeAt, warm_warm_neg]

lemma lon_gradeAt (ht : 0 ≤ t) :
    lon (gradeAt x t).1 + lon (gradeAt x t).2 = lon x := by
  have h := lon_splitProj (heat (.fst ..) x t)
  rw [splitProj_heat, lon_tens, lon_warm, lon_heat _ _ ht] at h
  linear_combination h

lemma gradeAt_tens (a : State G A) (b : State G B) (ht : 0 ≤ t) :
    gradeAt (a ⊗ₑ b) t = (a,b) := by
  simp only [gradeAt, heat_fst _ _ ht, split_tens, warm_neg]

lemma gradeAt_push_prod (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) (t : ℝ) :
    gradeAt (push (e.prod f) x) t = (push e (gradeAt x t).1, push f (gradeAt x t).2) := by
  dsimp only [gradeAt]
  rw [← push_heat _ (.fst ..), split_push_prod, push_warm]
  intro a b
  exact e.injective.eq_iff.symm

lemma gradeAt_warm (u t : ℝ) :
    gradeAt (warm x u) t = (warm (gradeAt x t).1 u, warm (gradeAt x t).2 u) := by
  simp only [gradeAt, heat_warm, split_warm, warm_warm, add_comm u]

lemma dist_gradeAt_sq_le (t : ℝ) :
    dist (gradeAt x t).1 (gradeAt y t).1 ^ 2 + dist (gradeAt x t).2 (gradeAt y t).2 ^ 2 ≤
      dist x y ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg
    ((dist_splitProj_le ..).trans (dist_heat_le (.fst ..) x y t)) 2
  rwa [splitProj_heat, splitProj_heat, dist_tens_sq, dist_warm] at h

lemma gradeAt_shuffle [Split G] (y : State G (C.prod D)) (t : ℝ) :
    gradeAt (push (.shuffle ..) (x ⊗ₑ y)) t =
      ((gradeAt x t).1 ⊗ₑ (gradeAt y t).1, (gradeAt x t).2 ⊗ₑ (gradeAt y t).2) := by
  dsimp only [gradeAt]
  rw [← push_heat _ ((Piece.fst ..).prod (.fst ..)) _ (fun _ _ => Iff.rfl),
    heat_prod, Split.grouped, warm_tens]

lemma splitRetraction_gradeAt (G : Geo K) [Split G] (ht : 0 ≤ t) :
    SplitRetraction (G := G) (fun x => gradeAt x t) where
  tens a b := gradeAt_tens a b ht
  prod e f z := gradeAt_push_prod e f z t
  grouped z w := gradeAt_shuffle z w t
  dist_le z w := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_tens_sq]
    exact dist_gradeAt_sq_le ..

/-- Square error after heating then projecting. -/
@[expose]
noncomputable def gradeErr (x : State G (A.prod B)) (s : ℝ) : ℝ :=
  dist (heat (.fst ..) x s) (splitProj (heat (.fst ..) x s)) ^ 2

lemma gradeAt_step (hs : 0 ≤ s) (hst : s ≤ t) :
    gradeErr x t + (dist (gradeAt x t).1 (gradeAt x s).1 ^ 2 +
      dist (gradeAt x t).2 (gradeAt x s).2 ^ 2) ≤ gradeErr x s := by
  have h₁ := pow_le_pow_left₀ dist_nonneg
    (dist_heat_le (.fst ..) (heat (.fst ..) x s) (splitProj (heat (.fst ..) x s)) (t-s)) 2
  have hs' := sub_nonneg.mpr hst
  rw [heat_heat _ _ hs hs', splitProj_heat, heat_fst _ _ hs', warm_warm,
    add_sub_cancel, ← splitProj_heat] at h₁
  have h₂ := (splitProj_obtuse _ (isSplit_tens ..)).trans h₁
  unfold gradeErr
  rw [splitProj_heat, dist_tens_sq, dist_warm, ← splitProj_heat] at h₂
  exact h₂

end GradeAt

variable (x y : State G (A.prod B))

lemma tendsto_gradeAt : Tendsto (gradeAt x) atTop (𝓝 (grade x)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  let S := gradeErr x '' Set.Ici 0
  have hS : BddBelow S := by
    use 0
    rintro _ ⟨s, -, rfl⟩
    exact sq_nonneg _
  have h : sInf S < sInf S + ε ^ 2 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := exists_lt_of_csInf_lt ((Set.nonempty_Ici).image _) h
  refine ⟨s, fun t ht => ?_⟩
  rw [Prod.dist_eq, max_lt_iff, ← sq_lt_sq₀ dist_nonneg hε.le, ← sq_lt_sq₀ dist_nonneg hε.le]
  have he := csInf_le hS (show gradeErr x t ∈ S from ⟨t, le_trans hs ht, rfl⟩)
  have k : dist (gradeAt x t).1 (gradeAt x s).1 ^ 2 + dist (gradeAt x t).2 (gradeAt x s).2 ^ 2 <
      ε ^ 2 := by
    linear_combination gradeAt_step x hs ht + he + hs'
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans_lt k,
    (le_add_of_nonneg_left (sq_nonneg _)).trans_lt k⟩

lemma lon_grade : lon (grade x).1 + lon (grade x).2 = lon x :=
  tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_gradeAt x).fst_nhds.lon.add (tendsto_gradeAt x).snd_nhds.lon)
    tendsto_const_nhds
    ((eventually_ge_atTop 0).mono fun _ ht => lon_gradeAt x ht)

lemma lon_grade_fst : lon (grade x).1 = -entropy (.fst ..) x :=
  tendsto_nhds_unique (tendsto_gradeAt x).fst_nhds.lon (tendsto_lon_gradeAt x)

lemma dist_grade_sq_le :
    dist (grade x).1 (grade y).1 ^ 2 + dist (grade x).2 (grade y).2 ^ 2 ≤ dist x y ^ 2 := by
  have hx := tendsto_gradeAt x
  have hy := tendsto_gradeAt y
  exact le_of_tendsto (((hx.fst_nhds.dist hy.fst_nhds).pow 2).add ((hx.snd_nhds.dist hy.snd_nhds).pow 2))
    (Eventually.of_forall (dist_gradeAt_sq_le x y))

lemma dist_grade_tens_le :
    dist ((grade x).1 ⊗ₑ (grade x).2) ((grade y).1 ⊗ₑ (grade y).2) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_tens_sq]
  exact dist_grade_sq_le ..

lemma dist_grade_fst_le : dist (grade x).1 (grade y).1 ≤ dist x y :=
  (dist_left_le_dist_tens ..).trans (dist_grade_tens_le x y)

lemma dist_grade_snd_le : dist (grade x).2 (grade y).2 ≤ dist x y :=
  (dist_right_le_dist_tens ..).trans (dist_grade_tens_le x y)

lemma lipschitz_grade (G : Geo K) (A B : Lab K) :
    LipschitzWith 1 (grade : State G (A.prod B) → _) := .of_dist_le_mul fun _ _ => by
  rw [Prod.dist_eq, NNReal.coe_one, one_mul]
  exact max_le (dist_grade_fst_le ..) (dist_grade_snd_le ..)

@[fun_prop] lemma continuous_grade (G : Geo K) (A B : Lab K) :
    Continuous (grade : State G (A.prod B) → _) :=
  (lipschitz_grade G A B).continuous

@[simp] lemma grade_tens (a : State G A) (b : State G B) :
    grade (a ⊗ₑ b) = (a,b) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_gradeAt _) tendsto_const_nhds
    ((eventually_ge_atTop 0).mono fun _ ht => gradeAt_tens a b ht)

@[simp] lemma grade_zero (G : Geo K) (A B : Lab K) :
    grade (0 : State G (A.prod B)) = (0,0) := by rw [← zero_tens_zero, grade_tens]

lemma norm_sq_grade : dist (grade x).1 0 ^ 2 + dist (grade x).2 0 ^ 2 ≤ dist x 0 ^ 2 := by
  simpa using dist_grade_sq_le x 0

lemma grade_push_prod (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) :
    grade (push (e.prod f) x) = (push e (grade x).1, push f (grade x).2) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_gradeAt _)
    (((tendsto_gradeAt x).fst_nhds.pushState e).prodMk_nhds ((tendsto_gradeAt x).snd_nhds.pushState f))
    (Eventually.of_forall (gradeAt_push_prod e f x))

lemma grade_warm (t : ℝ) :
    grade (warm x t) = (warm (grade x).1 t, warm (grade x).2 t) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_gradeAt _)
    (((tendsto_gradeAt x).fst_nhds.warm tendsto_const_nhds).prodMk_nhds
      ((tendsto_gradeAt x).snd_nhds.warm tendsto_const_nhds))
    (Eventually.of_forall (gradeAt_warm x t))

lemma grade_shuffle [Split G] (y : State G (C.prod D)) :
    grade (push (.shuffle ..) (x ⊗ₑ y)) =
      ((grade x).1 ⊗ₑ (grade y).1, (grade x).2 ⊗ₑ (grade y).2) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_gradeAt _)
    (((tendsto_gradeAt x).fst_nhds.tens (tendsto_gradeAt y).fst_nhds).prodMk_nhds
      ((tendsto_gradeAt x).snd_nhds.tens (tendsto_gradeAt y).snd_nhds))
    (Eventually.of_forall (gradeAt_shuffle x y))

lemma splitRetraction_grade (G : Geo K) [Split G] : SplitRetraction (G := G) grade :=
  ⟨grade_tens, grade_push_prod, dist_grade_tens_le, fun a => grade_shuffle a⟩

lemma grade_heat (hs : 0 ≤ s) :
    grade (heat (.fst ..) x s) = (warm (grade x).1 s, (grade x).2) := by
  have hx : Tendsto (fun t => gradeAt x (s+t)) atTop (𝓝 (grade x)) :=
    (tendsto_gradeAt x).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_gradeAt _)
    ((hx.fst_nhds.warm tendsto_const_nhds).prodMk_nhds hx.snd_nhds)
  filter_upwards [eventually_ge_atTop 0] with t ht
  dsimp only [gradeAt]
  rw [heat_heat _ _ hs ht, warm_warm, neg_add_rev, neg_add_cancel_right]

lemma grade_eq_of_heat (a : State G A) (b : State G B) (hs : 0 ≤ s)
    (h : heat (.fst ..) x s = warm a s ⊗ₑ b) : grade x = (a,b) := by
  have hx := (grade_heat x hs).symm
  simpa only [h, grade_tens, Prod.ext_iff, warm_inj] using hx

lemma entropy_grade_le (p : Piece A C) (q : Piece B D) :
    entropy p (grade x).1 + entropy q (grade x).2 ≤ entropy (p.prod q) x := by
  rw [← entropy_prod, ← one_mul (entropy _ x)]
  apply entropy_of_dist_sq_le _ _ (fun z => (grade z).1 ⊗ₑ (grade z).2) 1 _ _ _ x
  · intro a b
    rw [one_mul, dist_tens_sq]
    exact dist_grade_sq_le ..
  · intro t _
    rw [readLine_prod, grade_tens]
  · rw [one_mul]

section Cone

variable [IsCone G]

lemma gradeAt_dilate (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gradeAt (dilate s x) (s*t) = (dilate s (gradeAt x t).1, dilate s (gradeAt x t).2) := by
  dsimp only [gradeAt]
  rw [← dilate_heat _ _ hs ht, split_dilate, dilate_warm _ _ hs, mul_neg]

lemma grade_dilate (s : ℝ) :
    grade (dilate s x) = (dilate s (grade x).1, dilate s (grade x).2) := by
  rcases le_or_gt s 0 with hs|hs
  · simp [← dilate_clamp s, max_eq_right hs]
  apply tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_gradeAt (dilate s x)).comp (tendsto_id.const_mul_atTop hs))
    ((tendsto_const_nhds.dilate (tendsto_gradeAt x).fst_nhds).prodMk_nhds
      (tendsto_const_nhds.dilate (tendsto_gradeAt x).snd_nhds))
  exact (eventually_ge_atTop 0).mono fun _ ht => gradeAt_dilate x hs.le ht

lemma coneContraction_grade (G : Geo K) [IsCone G] (A B : Lab K) :
    ConeContraction (fun x : State G (A.prod B) => (grade x).1 ⊗ₑ (grade x).2) :=
  ⟨dist_grade_tens_le, by intros; rw [grade_dilate, dilate_tens]⟩

lemma pairing_le_of_split {x y : State G (A.prod B)}
    (h : ∀ a b, dist y (a ⊗ₑ b) ≤ dist x (a ⊗ₑ b))
    {z : State G (A.prod B)} (hz : IsSplit z) :
    pairing x z ≤ pairing y z := by
  obtain ⟨a,b,rfl⟩ := hz
  by_contra! hn
  obtain ⟨t, ht, he⟩ := exists_gt (max 0 (dist x 0 ^ 2 /
    (2*(pairing x (a ⊗ₑ b)-pairing y (a ⊗ₑ b))))) |>.imp fun t h => max_lt_iff.mp h
  rw [div_lt_iff₀ (by have := sub_pos.mpr hn; positivity)] at he
  have hd := pow_le_pow_left₀ dist_nonneg (h (dilate t a) (dilate t b)) 2
  rw [← dilate_tens, dist_sq_eq, dist_sq_eq x,
    pairing_dilate_right _ _ ht.le, pairing_dilate_right _ _ ht.le] at hd
  apply lt_irrefl (0:ℝ)
  linear_combination hd + he + sq_nonneg (dist y 0)

lemma pairing_le_gradeAt (ht : 0 ≤ t) {z : State G (A.prod B)} (hz : IsSplit z) :
    pairing x z ≤ pairing ((gradeAt x t).1 ⊗ₑ (gradeAt x t).2) z := by
  refine pairing_le_of_split (fun a b => ?_) hz
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_tens_sq]
  simpa only [gradeAt_tens _ _ ht] using dist_gradeAt_sq_le x (a ⊗ₑ b) t

lemma pairing_le_grade {z : State G (A.prod B)} (hz : IsSplit z) :
    pairing x z ≤ pairing ((grade x).1 ⊗ₑ (grade x).2) z := by
  refine pairing_le_of_split (fun a b => ?_) hz
  simpa only [grade_tens] using dist_grade_tens_le x (a ⊗ₑ b)

end Cone
end OAI.NumberTheory.Langlands.EN
