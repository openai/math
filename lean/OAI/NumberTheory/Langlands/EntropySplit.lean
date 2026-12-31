module

public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.EntropyGeoMetric
public import OAI.NumberTheory.Langlands.CenterDefs
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.NumberTheory.Langlands.ConeSumMap
import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.CAT0Projection
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Split projection

Basic properties valid in all geometries, even without the grouping
property `Split G`.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K}

lemma isSplit_tens (a : State G A) (b : State G B) : IsSplit (a ⊗ₑ b) :=
  ⟨a, b, rfl⟩

lemma isSplit_zero (G : Geo K) (A B : Lab K) :
    IsSplit (0 : State G (A.prod B)) :=
  ⟨0, 0, (zero_tens_zero ..).symm⟩

lemma isSplit_splitProj (x : State G (A.prod B)) : IsSplit (splitProj x) :=
  isSplit_tens ..

lemma geoConvex_isSplit (G : Geo K) (A B : Lab K) :
    GeoConvex {x : State G (A.prod B) | IsSplit x} := by
  rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩ t _ _
  exact ⟨_, _, interp_tens ..⟩

lemma isClosed_isSplit (G : Geo K) (A B : Lab K) :
    IsClosed {x : State G (A.prod B) | IsSplit x} := by
  let f (p : State G A × State G B) := p.1 ⊗ₑ p.2
  have : {x | IsSplit x} = Set.range f := by
    ext x
    constructor
    · rintro ⟨a,b,rfl⟩; exact ⟨(a,b),rfl⟩
    · rintro ⟨⟨a,b⟩,rfl⟩; exact isSplit_tens a b

  rw [this]
  have h : AntilipschitzWith 1 f := .of_le_mul_dist fun p q => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact max_le (dist_left_le_dist_tens ..) (dist_right_le_dist_tens ..)
  have hc : LipschitzWith 2 f := .of_dist_le_mul fun p q => (dist_tens_le ..).trans (by
    rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
    exact add_le_add (le_max_left ..) (le_max_right ..))
  exact h.isClosed_range hc.uniformContinuous

section Projection

variable (x y : State G (A.prod B))

lemma splitProj_min (a : State G A) (b : State G B) :
    dist x (splitProj x) ≤ dist x (a ⊗ₑ b) := by
  let P (p : State G A × State G B) := ∀ c d, dist x (p.1 ⊗ₑ p.2) ≤ dist x (c ⊗ₑ d)
  change dist x ((Classical.epsilon P).1 ⊗ₑ (Classical.epsilon P).2) ≤ _
  refine Classical.epsilon_spec (p := P) ?_ a b
  have h := (geoConvex_isSplit G A B).isGeoProj (isClosed_isSplit ..).isComplete
    ⟨0, isSplit_zero ..⟩ x
  obtain ⟨u, v, he⟩ := h.mem
  rw [he] at h
  exact ⟨(u,v), fun c d => h.min (isSplit_tens ..)⟩

lemma isGeoProj_splitProj :
    IsGeoProj {z | IsSplit z} x (splitProj x) := by
  refine isGeoProj_of_min (geoConvex_isSplit ..) (isSplit_splitProj _) ?_
  rintro _ ⟨a,b,rfl⟩
  exact splitProj_min ..

lemma splitProj_eq_geoProj : splitProj x = geoProj {z | IsSplit z} x :=
  (isGeoProj_splitProj x).eq

lemma splitProj_obtuse {z : State G (A.prod B)} (hz : IsSplit z) :
    dist x (splitProj x) ^ 2 + dist (splitProj x) z ^ 2 ≤ dist x z ^ 2 :=
  (isGeoProj_splitProj x).obtuse z hz

lemma dist_splitProj_le : dist (splitProj x) (splitProj y) ≤ dist x y :=
  (isGeoProj_splitProj x).dist_le (isGeoProj_splitProj y)

lemma dist_split_fst_le : dist (split x).1 (split y).1 ≤ dist x y :=
  (dist_left_le_dist_tens ..).trans (dist_splitProj_le x y)

lemma dist_split_snd_le : dist (split x).2 (split y).2 ≤ dist x y :=
  (dist_right_le_dist_tens ..).trans (dist_splitProj_le x y)

lemma splitProj_eq_of_le (hy : IsSplit y) (h : dist x y ≤ dist x (splitProj x)) :
    splitProj x = y := by
  have hp : IsGeoProj {z | IsSplit z} x y :=
    isGeoProj_of_min (geoConvex_isSplit ..) hy fun _ hz => h.trans ((isGeoProj_splitProj x).min hz)
  exact (isGeoProj_splitProj x).unique hp

lemma split_eq_iff (a : State G A) (b : State G B) :
    split x = (a,b) ↔ splitProj x = a ⊗ₑ b := by
  rw [splitProj, tens_inj, Prod.ext_iff]

lemma split_eq_of_le (a : State G A) (b : State G B)
    (h : dist x (a ⊗ₑ b) ≤ dist x (splitProj x)) :
    split x = (a,b) :=
  (split_eq_iff ..).mpr (splitProj_eq_of_le x _ (isSplit_tens ..) h)

lemma IsSplit.splitProj_eq {x : State G (A.prod B)} (hx : IsSplit x) : splitProj x = x :=
  splitProj_eq_of_le _ _ hx (by rw [dist_self]; exact dist_nonneg)

@[simp] lemma splitProj_tens (a : State G A) (b : State G B) :
    splitProj (a ⊗ₑ b) = a ⊗ₑ b :=
  (isSplit_tens ..).splitProj_eq

@[simp] lemma split_tens (a : State G A) (b : State G B) :
    split (a ⊗ₑ b) = (a,b) :=
  (split_eq_iff ..).mpr (splitProj_tens ..)

@[simp] lemma split_zero (G : Geo K) (A B : Lab K) :
    split (0 : State G (A.prod B)) = (0,0) := by rw [← zero_tens_zero, split_tens]

@[simp] lemma splitProj_zero (G : Geo K) (A B : Lab K) :
    splitProj (0 : State G (A.prod B)) = 0 :=
  (isSplit_zero ..).splitProj_eq

lemma dist_splitProj_zero_le : dist (splitProj x) 0 ≤ dist x 0 := by
  simpa only [splitProj_zero] using dist_splitProj_le x 0

end Projection

section Continuous

lemma lipschitz_split (G : Geo K) (A B : Lab K) :
    LipschitzWith 1 (split : State G (A.prod B) → _) := .of_dist_le_mul fun _ _ => by
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  exact max_le (dist_split_fst_le ..) (dist_split_snd_le ..)

lemma lipschitz_splitProj (G : Geo K) (A B : Lab K) :
    LipschitzWith 1 (splitProj : State G (A.prod B) → _) := .of_dist_le_mul fun _ _ => by
  rw [NNReal.coe_one, one_mul]
  exact dist_splitProj_le ..

variable {ι : Type*} {f : ι → State G (A.prod B)} {l : Filter ι} {x : State G (A.prod B)}

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.splitState (h : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => split (f i)) l (𝓝 (split x)) :=
  ((lipschitz_split G A B).continuous.tendsto x).comp h

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.splitProj (h : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => splitProj (f i)) l (𝓝 (splitProj x)) :=
  ((lipschitz_splitProj G A B).continuous.tendsto x).comp h

@[fun_prop] lemma _root_.OAI.NumberTheory.Langlands.Continuous.splitState [TopologicalSpace ι] (h : Continuous f) :
    Continuous (fun i => split (f i)) :=
  (lipschitz_split G A B).continuous.comp h

@[fun_prop] lemma _root_.OAI.NumberTheory.Langlands.Continuous.splitProj [TopologicalSpace ι] (h : Continuous f) :
    Continuous (fun i => splitProj (f i)) :=
  (lipschitz_splitProj G A B).continuous.comp h

end Continuous

section Equivariance

lemma split_eq_of_min (x : State G (A.prod B)) (a : State G A) (b : State G B)
    (h : ∀ c d, dist x (a ⊗ₑ b) ≤ dist x (c ⊗ₑ d)) :
    split x = (a,b) :=
  split_eq_of_le x a b (h _ _)

lemma split_push_prod (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) :
    split (push (e.prod f) x) = (push e (split x).1, push f (split x).2) := by
  refine split_eq_of_min _ _ _ fun c d => ?_
  obtain ⟨a,rfl⟩ := push_surjective e c
  obtain ⟨b,rfl⟩ := push_surjective f d
  rw [← push_prod, ← push_prod, dist_push, dist_push]
  exact splitProj_min x a b

lemma splitProj_push_prod (e : Gate A C) (f : Gate B D) (x : State G (A.prod B)) :
    splitProj (push (e.prod f) x) = push (e.prod f) (splitProj x) := by
  unfold splitProj
  rw [split_push_prod, push_prod]

lemma split_push_swap (x : State G (A.prod B)) :
    split (push (.swap A B) x) = ((split x).2, (split x).1) := by
  refine split_eq_of_min _ _ _ fun b a => ?_
  rw [← push_swap, ← push_swap a b, dist_push, dist_push]
  exact splitProj_min x a b

lemma splitProj_push_swap (x : State G (A.prod B)) :
    splitProj (push (.swap A B) x) = push (.swap A B) (splitProj x) := by
  unfold splitProj
  rw [split_push_swap, push_swap]

lemma split_warm (x : State G (A.prod B)) (t : ℝ) :
    split (warm x t) = (warm (split x).1 t, warm (split x).2 t) := by
  refine split_eq_of_min _ _ _ fun a b => ?_
  obtain ⟨a,rfl⟩ := warm_surjective t a
  obtain ⟨b,rfl⟩ := warm_surjective t b
  rw [← warm_tens, ← warm_tens, dist_warm, dist_warm]
  exact splitProj_min x a b

lemma splitProj_warm (x : State G (A.prod B)) (t : ℝ) :
    splitProj (warm x t) = warm (splitProj x) t := by
  unfold splitProj
  rw [split_warm, warm_tens]

@[simp] lemma lon_splitProj (x : State G (A.prod B)) : lon (splitProj x) = lon x := by
  apply eq_of_all_mul_le (dist x 0 ^ 2 - dist (splitProj x) 0 ^ 2)
  intro t
  have h := pow_le_pow_left₀ dist_nonneg (dist_splitProj_zero_le (warm x (t/2))) 2
  rw [splitProj_warm, dist_warm_zero_sq, dist_warm_zero_sq] at h
  linear_combination h

lemma lon_split (x : State G (A.prod B)) : lon (split x).1 + lon (split x).2 = lon x := by
  rw [← lon_tens]
  exact lon_splitProj x

end Equivariance

section Cone

lemma isGeoCone_isSplit (G : Geo K) [IsCone G] (A B : Lab K) :
    IsGeoCone {x : State G (A.prod B) | IsSplit x} := by
  refine ⟨isSplit_zero .., ?_, ?_⟩
  · rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨_, _, coneAdd_tens ..⟩
  · rintro t _ ⟨a,b,rfl⟩
    exact ⟨_, _, dilate_tens ..⟩

lemma coneContraction_splitProj (G : Geo K) [IsCone G] (A B : Lab K) :
    ConeContraction (splitProj : State G (A.prod B) → _) := by
  rw [funext splitProj_eq_geoProj]
  exact (isGeoCone_isSplit ..).projection (isClosed_isSplit ..).isComplete

variable [IsCone G]

lemma splitProj_dilate (r : ℝ) (x : State G (A.prod B)) :
    splitProj (dilate r x) = dilate r (splitProj x) :=
  (coneContraction_splitProj G A B).map_dilate ..

lemma split_dilate (r : ℝ) (x : State G (A.prod B)) :
    split (dilate r x) = (dilate r (split x).1, dilate r (split x).2) := by
  rw [split_eq_iff, splitProj_dilate, ← dilate_tens]
  rfl

lemma dist_splitProj_sq_add (x : State G (A.prod B)) :
    dist x (splitProj x)^2 + dist (splitProj x) 0^2 = dist x 0^2 := by
  apply le_antisymm (splitProj_obtuse x (isSplit_zero ..))
  have hr : (0:ℝ) ≤ 2 := by norm_num
  have hz : IsSplit (dilate 2 (splitProj x)) := by
    rw [← splitProj_dilate]; exact isSplit_splitProj _
  have h := splitProj_obtuse x hz
  rw [dist_sq_eq x, dist_sq_eq (splitProj x) (dilate ..), dist_sq_eq x (dilate ..),
    pairing_dilate_right _ _ hr, pairing_dilate_right _ _ hr, pairing_self] at h
  rw [dist_sq_eq x (splitProj x)]
  linear_combination h

lemma pairing_le_splitProj (x : State G (A.prod B)) {z : State G (A.prod B)} (hz : IsSplit z) :
    pairing x z ≤ pairing (splitProj x) z := by
  unfold pairing
  linear_combination (splitProj_obtuse x hz - dist_splitProj_sq_add x) / 2

end Cone

end OAI.NumberTheory.Langlands.EN
