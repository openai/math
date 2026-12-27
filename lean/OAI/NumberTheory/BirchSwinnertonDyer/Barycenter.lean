module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open Set _root_.Filter Filter Topology

/-! # CAT(0) barycenters and finite Jensen

A `Weight ι` is a (finite) probability, encoded by its continuous averaging
operator on real-valued functions with the product topology. For a family indexed
by `ι`, define the barycenter by minimizing mean-square distance.

For Jensen's inequality in great generality we use *universal recipes*.
Namely, the barycenter is a limit of points obtained by iteratively
interpolating towards individual samples. The filter on recipes depends only
on the weight, not the space or the points; thus closed jointly convex
relations transport to limits. This is a weak form of LLN for inductive means,
proved here by tracking expected improvements.
-/

structure Weight (ι : Type*) where
  avg : (ι → ℝ) → ℝ
  avg_const (a : ℝ) : avg (fun _ => a) = a
  avg_mono {f g : ι → ℝ} : (∀ i, f i ≤ g i) → avg f ≤ avg g
  avg_add (f g : ι → ℝ) : avg (fun i => f i + g i) = avg f + avg g
  avg_const_mul (a : ℝ) (f : ι → ℝ) : avg (fun i => a * f i) = a * avg f
  continuous_avg : Continuous avg

attribute [simp] Weight.avg_const

variable {ι κ : Type*}

namespace Weight

variable (W : Weight ι)

theorem nonempty : Weight ι → Nonempty ι := by
  intro W
  by_contra! h
  have : (1 : ℝ) ≤ 0 := by
    rw [← W.avg_const 1, ← W.avg_const 0]
    exact W.avg_mono (by simp)
  norm_num at this

@[ext] theorem ext {W W' : Weight ι} (h : ∀ f, W.avg f = W'.avg f) : W = W' := by
  cases W; cases W'; congr; exact funext h

theorem avg_congr {f g : ι → ℝ} (h : ∀ i, f i = g i) : W.avg f = W.avg g := by
  rw [funext h]

theorem avg_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ W.avg f :=
  (W.avg_const _).symm.trans_le (W.avg_mono h)

theorem avg_neg (f : ι → ℝ) : W.avg (fun i => -f i) = -W.avg f := by
  simpa using W.avg_const_mul (-1) f

theorem avg_sub (f g : ι → ℝ) : W.avg (fun i => f i - g i) = W.avg f - W.avg g := by
  simp only [sub_eq_add_neg, W.avg_add, W.avg_neg]

theorem avg_sum (s : Finset κ) (f : κ → ι → ℝ) :
    W.avg (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, W.avg (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp [hj, W.avg_add, ih]

@[fun_prop] theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.catAvg {X : Type*} [TopologicalSpace X] {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => W.avg (fun i => f i x)) :=
  W.continuous_avg.comp (continuous_pi hf)

def single (i : ι) : Weight ι where
  avg f := f i
  avg_const _ := rfl
  avg_mono h := h i
  avg_add _ _ := rfl
  avg_const_mul _ _ := rfl
  continuous_avg := continuous_apply i

@[simp] theorem avg_single (i : ι) (f : ι → ℝ) : (single i).avg f = f i := rfl

def bind (f : ι → Weight κ) : Weight κ where
  avg g := W.avg (fun i => (f i).avg g)
  avg_const a := by simp
  avg_mono h := W.avg_mono (fun i => (f i).avg_mono h)
  avg_add _ _ := by simp only [avg_add]
  avg_const_mul _ _ := by simp only [avg_const_mul]
  continuous_avg := Continuous.catAvg _ (fun i => (f i).continuous_avg)

theorem avg_bind (f : ι → Weight κ) (g : κ → ℝ) :
    (W.bind f).avg g = W.avg (fun i => (f i).avg g) := rfl

def map (f : ι → κ) : Weight κ := W.bind (fun i => single (f i))

theorem avg_map (f : ι → κ) (g : κ → ℝ) :
    (W.map f).avg g = W.avg (fun i => g (f i)) := rfl

def weighted (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1) :
    Weight ι where
  avg f := ∑ i ∈ s, p i * f i
  avg_const a := by rw [← Finset.sum_mul, h1, one_mul]
  avg_mono h := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i) (hp i hi)
  avg_add _ _ := by simp only [mul_add, Finset.sum_add_distrib]
  avg_const_mul a f := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  continuous_avg := by fun_prop

def finset (s : Finset ι) (hs : s.Nonempty) : Weight ι :=
  weighted s (fun _ => (s.card:ℝ)⁻¹) (by intros; positivity) (by
    have : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
    simp [this.ne'])

theorem avg_finset (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    (finset s hs).avg f = (s.card:ℝ)⁻¹ * ∑ i ∈ s, f i :=
  (Finset.mul_sum ..).symm

def uniform (ι : Type*) [Fintype ι] [Nonempty ι] : Weight ι :=
  finset Finset.univ Finset.univ_nonempty

theorem avg_uniform [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (uniform ι).avg f = (Fintype.card ι:ℝ)⁻¹ * ∑ i, f i :=
  avg_finset ..

def multiset (s : Multiset ι) (hs : s ≠ 0) : Weight ι where
  avg f := (s.card:ℝ)⁻¹ * (s.map f).sum
  avg_const a := by
    have : 0 < (s.card:ℝ) := by exact_mod_cast Multiset.card_pos.mpr hs
    simp [inv_mul_cancel_left₀ this.ne']
  avg_mono h := mul_le_mul_of_nonneg_left
    (Multiset.sum_map_le_sum_map _ _ (fun i _ => h i)) (by positivity)
  avg_add _ _ := by rw [Multiset.sum_map_add,mul_add]
  avg_const_mul _ _ := by rw [Multiset.sum_map_mul_left,mul_left_comm]
  continuous_avg := by
    apply continuous_const.mul
    clear hs
    induction s using Multiset.induction_on with
    | empty => simp; exact continuous_const
    | cons i s ih =>
      simp; exact (continuous_apply i).add ih

theorem avg_multiset (s : Multiset ι) (hs : s ≠ 0) (f : ι → ℝ) :
    (multiset s hs).avg f = (s.card:ℝ)⁻¹ * (s.map f).sum := rfl

theorem multiset_map (s : Multiset ι) (hs : s ≠ 0) (f : ι → κ) :
    multiset (s.map f) (by simpa) = (multiset s hs).map f := by
  ext g
  rw [avg_map, avg_multiset, avg_multiset, Multiset.card_map, Multiset.map_map]
  rfl

variable {X : Type*} [MetricSpace X]

def moment (x : ι → X) (a : X) : ℝ := W.avg (fun i => dist (x i) a ^ 2)

theorem moment_nonneg (x : ι → X) (a : X) : 0 ≤ W.moment x a :=
  W.avg_nonneg (fun _ => sq_nonneg _)

theorem continuous_moment (x : ι → X) : Continuous (W.moment x) :=
  Continuous.catAvg W (fun _ => (continuous_const.dist continuous_id').pow 2)

variable [CAT0 X] [CompleteSpace X]

theorem exists_bar (x : ι → X) :
    ∃ b, ∀ a, W.moment x b + dist b a ^ 2 ≤ W.moment x a := by
  have := W.nonempty
  have : Nonempty X := ⟨x Classical.ofNonempty⟩
  refine exists_strong_min (W.continuous_moment x)
    ⟨0, by rintro _ ⟨a,rfl⟩; exact W.moment_nonneg ..⟩ ?_
  intro a b t ht
  have h := W.avg_mono (fun i => dist_mix_sq_le ht (x i) a b)
  rwa [avg_sub, avg_add, avg_const_mul, avg_const_mul, avg_const] at h

def bar (x : ι → X) : X := (W.exists_bar x).choose

/-- Variance inequality. -/
theorem variance (x : ι → X) (a : X) :
    W.moment x (W.bar x) + dist (W.bar x) a ^ 2 ≤ W.moment x a :=
  (W.exists_bar x).choose_spec a

theorem moment_bar_le (x : ι → X) (a : X) : W.moment x (W.bar x) ≤ W.moment x a :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (W.variance ..)

theorem bar_eq {x : ι → X} {a : X} (h : ∀ b, W.moment x a ≤ W.moment x b) :
    W.bar x = a := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith only [h (W.bar x), W.variance x a, sq_nonneg (dist (W.bar x) a)]

theorem bar_eq_of_moment {V : Weight κ} {x : ι → X} {y : κ → X}
    (h : ∀ a, W.moment x a = V.moment y a) : W.bar x = V.bar y :=
  W.bar_eq fun b => by rw [h,h]; exact V.moment_bar_le ..

theorem bar_map (f : ι → κ) (y : κ → X) :
    (W.map f).bar y = W.bar (fun i => y (f i)) :=
  (W.map f).bar_eq_of_moment fun _ => rfl

@[simp] theorem bar_const (a : X) : W.bar (fun _ => a) = a :=
  W.bar_eq fun _ => by simp [moment]

@[simp] theorem bar_single (i : ι) (x : ι → X) : (single i).bar x = x i :=
  (single i).bar_eq fun _ => by simp [moment]

@[simp] theorem bar_real (x : ι → ℝ) : W.bar x = W.avg x := by
  have hm (a : ℝ) : W.moment x a = W.avg (fun i => x i ^ 2) - (2*a)*W.avg x + a^2 := by
    have h := W.avg_congr (f:=fun i => dist (x i) a ^ 2)
      (g:=fun i => x i ^ 2 - (2*a)*x i + a^2)
      (fun i => by rw [Real.dist_eq, sq_abs]; ring)
    rwa [avg_add, avg_sub, avg_const_mul, avg_const] at h
  apply W.bar_eq
  intro a
  rw [hm, hm]
  linarith only [sq_nonneg (W.avg x - a)]

end Weight

inductive Recipe (ι : Type*)
| start (i : ι)
| step (r : Recipe ι) (t : ℝ) (ht : t ∈ Icc 0 1) (i : ι)

@[simp] def Recipe.eval {X : Type*} [MetricSpace X] [Busemann X] (x : ι → X) :
    Recipe ι → X
| .start i => x i
| .step r t _ i => mix t (eval x r) (x i)

namespace Weight

variable (W : Weight ι)

/-- Nonnegative cost with expected improvement. -/
structure Cost (c : Recipe ι → ℝ) : Prop where
  nonneg (r : Recipe ι) : 0 ≤ c r
  step : ∃ C : ℝ, ∀ r : Recipe ι, ∀ t, ∀ ht : t ∈ Icc 0 1,
    W.avg (fun i => c (r.step t ht i)) ≤ (1-t) * c r + C*t^2

theorem cost_zero : W.Cost (fun _ => 0) :=
  ⟨fun _ => le_rfl, 0, fun _ _ _ => by simp⟩

variable {W}

theorem Cost.add {c d : Recipe ι → ℝ} (hc : W.Cost c) (hd : W.Cost d) :
    W.Cost (fun r => c r + d r) := by
  obtain ⟨C,hC⟩ := hc.step
  obtain ⟨D,hD⟩ := hd.step
  refine ⟨fun r => add_nonneg (hc.nonneg r) (hd.nonneg r), C+D, fun r t ht => ?_⟩
  rw [avg_add]
  exact (add_le_add (hC r t ht) (hD r t ht)).trans (le_of_eq (by ring))

private theorem Cost.small {c : Recipe ι → ℝ} (hc : W.Cost c)
    {ε : ℝ} (he : 0 < ε) : ∃ r, c r < ε := by
  have := W.nonempty
  have : Nonempty (Recipe ι) := ⟨.start Classical.ofNonempty⟩
  let a := ⨅ r, c r
  have ha (r) : a ≤ c r :=
    ciInf_le ⟨0,by rintro _ ⟨r,rfl⟩; exact hc.nonneg r⟩ r
  obtain ⟨C,hC⟩ := hc.step
  have hm {t : ℝ} (ht : t ∈ Ioo 0 1) : a ≤ C*t := by
    have hp := sub_pos.mpr ht.2
    have hb : (a - C*t^2)/(1-t) ≤ a := by
      refine le_ciInf fun r => ?_
      rw [div_le_iff₀' hp, sub_le_iff_le_add]
      refine le_trans ?_ (hC r t ⟨ht.1.le,ht.2.le⟩)
      rw [← W.avg_const a]
      apply W.avg_mono
      exact fun _ => ha _
    rw [div_le_iff₀' hp] at hb
    apply le_of_mul_le_mul_left _ ht.1
    linarith only [hb]
  have h0 : Tendsto (fun t => C*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul C)
  have : a ≤ 0 := ge_of_tendsto h0 (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hm ht)
  exact exists_lt_of_ciInf_lt (this.trans_lt he)

variable (W)

/-- Universal filter of recipes converging in barycenter evaluations. -/
def recipes : Filter (Recipe ι) where
  sets := {s | ∃ c, W.Cost c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ r, c r < ε → r ∈ s}
  univ_sets := ⟨_, W.cost_zero, 1, zero_lt_one, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨c,hc,ε,he,h⟩ hst
    exact ⟨c,hc,ε,he,fun r hr => hst (h r hr)⟩
  inter_sets := by
    rintro s t ⟨c,hc,ε,he,h⟩ ⟨d,hd,δ,hd',h'⟩
    refine ⟨_,hc.add hd, _, lt_min he hd', fun r hr => ⟨?_,?_⟩⟩
    · exact h r ((le_add_of_nonneg_right (hd.nonneg r)).trans_lt
        (hr.trans_le (min_le_left ..)))
    · exact h' r ((le_add_of_nonneg_left (hc.nonneg r)).trans_lt
        (hr.trans_le (min_le_right ..)))

instance : W.recipes.NeBot := by
  constructor
  intro hh
  have he : ∅ ∈ W.recipes := by simp [hh]
  obtain ⟨c,hc,ε,he,h⟩ := he
  obtain ⟨r,hr⟩ := hc.small he
  exact h r hr

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]

private theorem cost_bar (x : ι → X) :
    W.Cost (fun r => dist (W.bar x) (r.eval x) ^ 2) := by
  refine ⟨fun _ => sq_nonneg _, W.moment x (W.bar x), fun r t ht => ?_⟩
  let b := W.bar x
  let a := r.eval x
  have h := W.avg_mono (g:=fun i =>
      (1-t)*dist b a^2 + t*dist (x i) b^2 - t*(1-t)*dist (x i) a^2)
    (f:=fun i => dist b (mix t a (x i))^2) (fun i => by
      rw [dist_comm (x i) b, dist_comm (x i) a]
      exact dist_mix_sq_le ht ..)
  refine h.trans ?_
  rw [avg_sub, avg_add, avg_const, avg_const_mul, avg_const_mul]
  change (1-t)*dist b a^2 + t*W.moment x b - t*(1-t)*W.moment x a ≤
    (1-t)*dist b a^2 + W.moment x b*t^2
  linarith only [mul_le_mul_of_nonneg_left (W.moment_bar_le x a) (in_mul ht (in_flip ht)).1]

theorem bar_lim (x : ι → X) :
    Tendsto (fun r : Recipe ι => r.eval x) W.recipes (𝓝 (W.bar x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine ⟨_,W.cost_bar x, _, pow_pos hε 2, fun r hr => ?_⟩
  change dist (r.eval x) (W.bar x) < ε
  rw [dist_comm]
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp hr

theorem avg_lim (x : ι → ℝ) :
    Tendsto (fun r : Recipe ι => r.eval x) W.recipes (𝓝 (W.avg x)) := by
  simpa using W.bar_lim x

theorem bar_mem {s : Set X} (hc : IsClosed s) (hm : MixClosed s)
    {x : ι → X} (hx : ∀ i, x i ∈ s) :
    W.bar x ∈ s := by
  refine hc.mem_of_tendsto (W.bar_lim x) (Eventually.of_forall fun r => ?_)
  induction r with
  | start i => exact hx i
  | step _ _ ht i ih => exact hm.mix_mem ht ih (hx i)

theorem dist_bar_le (x y : ι → X) :
    dist (W.bar x) (W.bar y) ≤ W.avg (fun i => dist (x i) (y i)) := by
  apply le_of_tendsto_of_tendsto' ((W.bar_lim x).dist (W.bar_lim y)) (W.avg_lim _)
  intro r
  induction r with
  | start => exact le_rfl
  | step r t ht i ih =>
    simp only [Recipe.eval, mix_real ht]
    exact (dist_mix_mix_le ht ..).trans (add_le_add
      (mul_le_mul_of_nonneg_left ih (in_flip ht).1) le_rfl)

@[fun_prop] theorem continuous_bar : Continuous (W.bar (X:=X)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Continuous (fun y : ι → X => W.avg (fun i => dist (y i) (x i))) :=
    Continuous.catAvg W (fun i => (continuous_apply i).dist continuous_const)
  have hl := h.tendsto x
  simp only [dist_self, avg_const] at hl
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => W.dist_bar_le ..) hl

theorem jensen (x : ι → X) {f : X → ℝ} (hc : Continuous f)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ a b, f (mix t a b) ≤ (1-t)*f a + t*f b) :
    f (W.bar x) ≤ W.avg (fun i => f (x i)) := by
  apply le_of_tendsto_of_tendsto' ((hc.tendsto _).comp (W.bar_lim x)) (W.avg_lim _)
  intro r
  induction r with
  | start => exact le_rfl
  | step r t ht i ih =>
    simp only [Recipe.eval, mix_real ht, Function.comp_apply]
    exact (h t ht _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left ih (in_flip ht).1) le_rfl)

theorem bar_affine {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y]
    (x : ι → X) {f : X → Y} (hc : Continuous f)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ a b, f (mix t a b) = mix t (f a) (f b)) :
    f (W.bar x) = W.bar (fun i => f (x i)) := by
  apply tendsto_nhds_unique _ (W.bar_lim _)
  apply ((hc.tendsto _).comp (W.bar_lim x)).congr
  intro r
  simp only [Function.comp_apply]
  induction r with
  | start => rfl
  | step r t ht i ih => simp [h t ht, ih]

variable {J : Type*} {Y : J → Type*} [∀ j, MetricSpace (Y j)]
  [∀ j, CAT0 (Y j)] [∀ j, CompleteSpace (Y j)]

theorem bars_lim (x : ι → ∀ j, Y j) :
    Tendsto (fun r : Recipe ι => fun j => r.eval (fun i => x i j)) W.recipes
      (𝓝 (fun j => W.bar (fun i => x i j))) :=
  tendsto_pi_nhds.mpr fun _ => W.bar_lim _

theorem bars_mem {s : Set (∀ j, Y j)} (hc : IsClosed s)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ t ∈ Icc (0:ℝ) 1, (fun j => mix t (a j) (b j)) ∈ s)
    {x : ι → ∀ j, Y j} (hx : ∀ i, x i ∈ s) :
    (fun j => W.bar (fun i => x i j)) ∈ s := by
  refine hc.mem_of_tendsto (W.bars_lim x) (Eventually.of_forall fun r => ?_)
  induction r with
  | start i => exact hx i
  | step _ _ ht i ih => exact h _ ih _ (hx i) _ ht

/-- Joint Jensen for a closed epigraph. -/
theorem bars_rel {R : (∀ j, Y j) → ℝ → Prop}
    (hc : IsClosed {p : (∀ j, Y j) × ℝ | R p.1 p.2})
    (h : ∀ a b ra rb, R a ra → R b rb → ∀ t ∈ Icc (0:ℝ) 1,
      R (fun j => mix t (a j) (b j)) ((1-t)*ra+t*rb))
    {x : ι → ∀ j, Y j} {f : ι → ℝ} (hx : ∀ i, R (x i) (f i)) :
    R (fun j => W.bar (fun i => x i j)) (W.avg f) := by
  refine hc.mem_of_tendsto ((W.bars_lim x).prodMk_nhds (W.avg_lim f))
    (Eventually.of_forall fun r => ?_)
  simp only [_root_.Set.mem_ofPred]
  induction r with
  | start i => exact hx i
  | step _ _ ht i ih =>
    simp only [Recipe.eval, mix_real ht]
    exact h _ _ _ _ ih (hx i) _ ht

theorem jensen_pi (x : ι → ∀ j, Y j) {f : (∀ j, Y j) → ℝ} (hc : Continuous f)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ a b, f (fun j => mix t (a j) (b j)) ≤ (1-t)*f a+t*f b) :
    f (fun j => W.bar (fun i => x i j)) ≤ W.avg (fun i => f (x i)) :=
  W.bars_rel (R:=fun a r => f a ≤ r) (isClosed_le (hc.comp continuous_fst) continuous_snd)
    (fun _ _ _ _ ha hb t ht => (h t ht _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left ha (in_flip ht).1) (mul_le_mul_of_nonneg_left hb ht.1)))
    (fun _ => le_rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Weight
