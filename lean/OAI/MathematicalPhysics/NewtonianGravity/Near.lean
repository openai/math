module

public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Growth.Attributes
public import OAI.MathematicalPhysics.NewtonianGravity.Wide

/-!
# Tube filters for asymptotic estimates

The filter `near l x r` consists of points in balls centered at `x` with radii sufficiently
small multiples of `r`, eventually in `l`. Thus first projection tends to `l`, and
second projection has displacement little-o of `r`. This characterizes it (assuming
`r` positive). Tube filters are useful to express estimates with implicit buffers.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

open Asymptotics

variable {ι ι' X : Type*} {l : Filter ι} {l' : Filter ι'}
  {x : ι → X} {r : ι → ℝ}

section Metric

variable [PseudoMetricSpace X]

@[growth_filter]
theorem tendsto_fst_near : Tendsto Prod.fst (near l x r) l :=
  fun _ hs => ⟨1, one_pos, mem_of_superset hs (fun _ hi _ _ => hi)⟩

theorem tendsto_center_near (hr : ∀ᶠ i in l, 0 < r i) :
    Tendsto (fun i => (i, x i)) l (near l x r) :=
  fun _ ⟨_, hd, h⟩ => (h.and hr).mono fun _ ⟨hi, hp⟩ => hi _ (mem_ball_self (mul_pos hd hp))

theorem near_ball {d : ℝ} (hd : 0 < d) :
    ∀ᶠ z in near l x r, z.2 ∈ ball (x z.1) (d * r z.1) :=
  ⟨d, hd, Eventually.of_forall fun _ _ => id⟩

theorem near_pos : ∀ᶠ z in near l x r, 0 < r z.1 := by
  refine (near_ball one_pos).mono fun _ h => ?_
  rw [mem_ball, one_mul] at h
  exact dist_nonneg.trans_lt h

theorem eventually_near_small {P : ι × X → Prop} (h : ∀ᶠ z in near l x r, P z) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, ∀ y ∈ ball (x i) (d * r i), P (i, y) := by
  obtain ⟨d, hd, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hd] with c hc
  refine h.mono fun i hi y hy => hi y ?_
  have hr := (mul_pos_iff_of_pos_left hc.1).mp (dist_nonneg.trans_lt (mem_ball.mp hy))
  exact ball_subset_ball (mul_le_mul_of_nonneg_right hc.2 hr.le) hy

theorem tendsto_reindex_near {a : ι' → ι} (ha : Tendsto a l' l) :
    Tendsto (fun z => (a z.1, z.2)) (near l' (fun i => x (a i)) (fun i => r (a i))) (near l x r) :=
  fun _ ⟨d, hd, h⟩ => ⟨d, hd, ha.eventually h⟩

theorem near_mono {l₁ : Filter ι} (h : l₁ ≤ l) : near l₁ x r ≤ near l x r :=
  fun _ ⟨d, hd, h'⟩ => ⟨d, hd, h h'⟩

theorem near_neBot [l.NeBot] (hr : ∀ᶠ i in l, 0 < r i) : (near l x r).NeBot :=
  (tendsto_center_near hr).neBot

theorem tendsto_near_near :
    Tendsto (fun z => (z.1.1, z.2))
      (near (near l x r) Prod.snd (fun z => r z.1)) (near l x r) := by
  rintro s ⟨d, hd, h⟩
  have h2 := half_pos hd
  refine ⟨d / 2, h2, d / 2, h2, h.mono ?_⟩
  intro i hi y hy z hz
  have hlt := (dist_triangle _ _ _).trans_lt (add_lt_add (mem_ball.mp hz) (mem_ball.mp hy))
  rw [← add_mul, add_halves] at hlt
  exact hi z hlt

theorem eventually_near_nhds {P : ι × X → Prop} (h : ∀ᶠ z in near l x r, P z) :
    ∀ᶠ z in near l x r, ∀ᶠ y in 𝓝 z.2, P (z.1, y) := by
  obtain ⟨d, hd, hd'⟩ := tendsto_near_near.eventually h
  exact (hd'.and near_pos).mono fun _ ⟨hi, hp⟩ =>
    mem_of_superset (ball_mem_nhds _ (mul_pos hd hp)) (fun y => hi y)

theorem near_const (a : X) : near l (fun _ => a) (fun _ => 1) = l ×ˢ 𝓝 a := by
  refine le_antisymm ?_ ?_
  · rintro s hs
    obtain ⟨u, hu, v, hv, hs⟩ := mem_prod_iff.mp hs
    obtain ⟨d, hd, h⟩ := Metric.mem_nhds_iff.mp hv
    exact ⟨d, hd, mem_of_superset hu (fun i hi y hy => hs ⟨hi, h (mul_one d ▸ hy)⟩)⟩
  · rintro s ⟨d, hd, h⟩
    exact mem_prod_iff.mpr ⟨_, h, _, ball_mem_nhds a (mul_pos hd one_pos), fun _ hz => hz.1 _ hz.2⟩

end Metric

section Group

variable [SeminormedAddCommGroup X]

theorem littleO_near :
    (fun z => z.2 - x z.1) =o[near l x r] (fun z => r z.1) := by
  refine isLittleO_iff.mpr fun d hd => (near_ball hd).mono fun _ h => ?_
  rw [mem_ball, dist_eq_norm] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hd.le)

omit [SeminormedAddCommGroup X] in
theorem lt_of_littleO [Norm X] (hx : x =o[l] r) (hr : ∀ᶠ i in l, 0 < r i)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in l, ‖x i‖ < d * r i := by
  filter_upwards [hx.bound (half_pos hd), hr] with i hi hp
  rw [Real.norm_of_nonneg hp.le] at hi
  exact hi.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hd) hp)

theorem tendsto_near_iff {f : ι' → ι × X} :
    Tendsto f l' (near l x r) ↔
    Tendsto (fun j => (f j).1) l' l ∧
    (∀ᶠ j in l', 0 < r (f j).1) ∧
    (fun j => (f j).2 - x (f j).1) =o[l'] (fun j => r (f j).1) := by
  constructor
  · exact fun h => ⟨tendsto_fst_near.comp h, h.eventually near_pos,
      littleO_near.comp_tendsto h⟩
  · rintro ⟨hf, hp, he⟩ s ⟨d, hd, h⟩
    refine ((hf.eventually h).and (lt_of_littleO he hp hd)).mono ?_
    rintro j ⟨hj, hj'⟩
    exact hj (f j).2 (mem_ball.mpr ((dist_eq_norm ..).trans_lt hj'))

theorem tendsto_near {y : ι → X} (hr : ∀ᶠ i in l, 0 < r i)
    (hy : (fun i => y i - x i) =o[l] r) :
    Tendsto (fun i => (i, y i)) l (near l x r) :=
  tendsto_near_iff.mpr ⟨tendsto_id, hr, hy⟩

theorem near_shrink {s : ι → ℝ} (hr : ∀ᶠ i in l, 0 < r i) (hs : s =O[l] r) :
    near l x s ≤ near l x r :=
  tendsto_id'.mp <| tendsto_near_iff.mpr ⟨tendsto_fst_near, tendsto_fst_near.eventually hr,
    littleO_near.trans_isBigO (hs.comp_tendsto tendsto_fst_near)⟩

theorem near_move {y : ι → X} (hy : (fun i => y i - x i) =o[l] r) :
    near l y r = near l x r := by
  have key {a b : ι → X} (h : (fun i => b i - a i) =o[l] r) : near l b r ≤ near l a r := by
    refine tendsto_id'.mp (tendsto_near_iff.mpr ⟨tendsto_fst_near, near_pos, ?_⟩)
    have h' := littleO_near.add (h.comp_tendsto (tendsto_fst_near (x := b) (r := r)))
    simpa only [Function.comp_def, sub_add_sub_cancel, id_eq] using h'
  exact le_antisymm (key hy) (key (by simpa only [neg_sub] using hy.neg_left))

end Group

section Prod

variable {Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {y : ι → Y}

theorem tendsto_near_prod_iff {f : ι' → ι × (X × Y)} :
    Tendsto f l' (near l (fun i => (x i, y i)) r) ↔
    Tendsto (fun j => ((f j).1, (f j).2.1)) l' (near l x r) ∧
    Tendsto (fun j => ((f j).1, (f j).2.2)) l' (near l y r) := by
  constructor
  · intro h
    constructor
    · rintro s ⟨d, hd, hs⟩
      exact h (U := {z | (z.1, z.2.1) ∈ s}) ⟨d, hd, hs.mono fun _ hi _ hz => by
        rw [← ball_prod_same] at hz
        exact hi _ hz.1⟩
    · rintro s ⟨d, hd, hs⟩
      exact h (U := {z | (z.1, z.2.2) ∈ s}) ⟨d, hd, hs.mono fun _ hi _ hz => by
        rw [← ball_prod_same] at hz
        exact hi _ hz.2⟩
  · rintro ⟨h, h'⟩ s ⟨d, hd, hs⟩
    exact (((tendsto_fst_near.comp h).eventually hs).and
      ((h.eventually (near_ball hd)).and (h'.eventually (near_ball hd)))).mono
      fun _ ⟨hi, hz⟩ => hi _ (by rw [← ball_prod_same]; exact hz)

end Prod

end OAI.MathematicalPhysics.NewtonianGravity
