module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology

/-!
# Reading finite rank from costs

Suppose we know that a map has finite rank `r` as witnessed by growth of cost
at small radii:

* to shrink the output log-radius by d, we pay at most `r * (d+1)`;
* any linear bound on the cost with nonnegative slope has slope at least `r`.

This file gives the formal consequences of such a statement, including lower
semicontinuity in the cost topology.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {X Y Z : C}

structure CostGrowth (f : X ⟶ Y) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bound : ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → ocost f (-t) ≤ ENNReal.ofReal (r*t + a)

structure CostShrink (f : X ⟶ Y) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  shrink : ∀ t d : ℝ, ocost f (t-d) ≤ ocost f t + ENNReal.ofReal (r * (|d|+1))

structure IsCostRank (f : X ⟶ Y) (r : ℝ) : Prop extends CostShrink f r where
  least : ∀ ⦃s⦄, CostGrowth f s → r ≤ s


variable {f g : X ⟶ Y} {r s : ℝ}

private theorem initial (g : X ⟶ Y) : ∃ u, 0 ≤ u ∧ ocost g u ≤ ENNReal.ofReal 1 := by
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_ge_atTop 0,
    (ocost_tendsto g).eventually (gt_mem_nhds (show 0 < ENNReal.ofReal 1 by simp))]
    with t ht h using ⟨ht,h.le⟩

namespace CostGrowth

theorem mono (h : CostGrowth f r) (le : r ≤ s) : CostGrowth f s := by
  obtain ⟨a,ha,hb⟩ := h.bound
  exact ⟨h.nonneg.trans le,a,ha,fun t ht => (hb t ht).trans (by gcongr)⟩

theorem shift (h : CostGrowth f r) {u} (hu : 0 ≤ u) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 ≤ t → ocost f (-(t+u)) ≤ ENNReal.ofReal (r*t+a) := by
  obtain ⟨a,ha,g⟩ := h.bound
  refine ⟨r*u+a, add_nonneg (mul_nonneg h.nonneg hu) ha,fun t ht => ?_⟩
  rw [←add_assoc,←mul_add]
  exact g _ (add_nonneg ht hu)

theorem zero : CostGrowth (0 : X ⟶ Y) 0 := ⟨le_rfl,0,le_rfl,by simp⟩

theorem neg (h : CostGrowth f r) : CostGrowth (-f) r := ⟨h.nonneg,by simpa using h.bound⟩

theorem add (h : CostGrowth f r) (k : CostGrowth g s) : CostGrowth (f+g) (r+s) := by
  obtain ⟨a,ha,hb⟩ := h.shift zero_le_one
  obtain ⟨b,hb',kb⟩ := k.shift zero_le_one
  refine ⟨add_nonneg h.nonneg k.nonneg, a+b, add_nonneg ha hb', fun t ht => ?_⟩
  have hr := h.nonneg
  have hs := k.nonneg
  rw [add_mul, add_add_add_comm, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (ocost_add f g ?_).trans (add_le_add (hb _ ht) (kb _ ht))
  rw [←mul_two]
  refine (mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  linarith

theorem post (h : CostGrowth f r) (g : Y ⟶ Z) : CostGrowth (f ≫ g) r := by
  obtain ⟨u,hu,hg⟩ := initial g
  obtain ⟨a,ha,hb⟩ := h.shift hu
  have hr := h.nonneg
  refine ⟨hr,a+1,by positivity,fun t ht => ?_⟩
  rw [← add_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
    show -t = -(t+u) + u by ring]
  exact (ocost_comp ..).trans (add_le_add (hb t ht) hg)

theorem pre (h : CostGrowth f r) (g : Z ⟶ X) : CostGrowth (g ≫ f) r := by
  obtain ⟨u,hu,hg⟩ := initial g
  obtain ⟨a,ha,hb⟩ := h.shift hu
  have hr := h.nonneg
  refine ⟨hr,a+1,by positivity,fun t ht => ?_⟩
  rw [← add_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
    show -t = u + -(t+u) by ring, add_comm _ (ENNReal.ofReal 1)]
  exact (ocost_comp ..).trans (add_le_add hg (hb t ht))

end CostGrowth

namespace CostShrink

theorem mono (h : CostShrink f r) (le : r ≤ s) : CostShrink f s :=
  ⟨h.nonneg.trans le,fun t d => (h.shrink t d).trans (by gcongr)⟩

theorem zero_iff : CostShrink f 0 ↔ f = 0 := by
  refine ⟨fun h => ocost_sep f ?_,by rintro rfl; exact ⟨le_rfl,by simp⟩⟩
  intro t
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto (ocost_tendsto f) (.of_forall (fun u => ?_)))
  simpa using h.shrink u (u-t)

theorem bound (h : CostShrink f r) {u} (hu : 0 ≤ u) (hb : ocost f u ≤ ENNReal.ofReal 1)
    (t) (ht : 0 ≤ t) :
    ocost f (-t) ≤ ENNReal.ofReal (r*t + (1 + r*(u+1))) := by
  have hr := h.nonneg
  rw [show -t = u - (t+u) by ring]
  refine (h.shrink ..).trans ?_
  rw [abs_of_nonneg (by positivity),add_left_comm (r*t), ←mul_add,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [add_assoc]
  gcongr

theorem growth (h : CostShrink f r) : CostGrowth f r := by
  obtain ⟨u,hu,hb⟩ := initial f
  have hr := h.nonneg
  exact ⟨hr,_,by positivity,h.bound hu hb⟩

theorem growth_of_limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → (X ⟶ Y)}
    (hl : Tendsto F l (𝓝 f)) (h : ∀ᶠ i in l, CostShrink (F i) r) :
    CostGrowth f r := by
  obtain ⟨u,b⟩ := exists_eventually_ocost_lt hl (show 0 < ENNReal.ofReal 1 by simp)
  have hr : 0 ≤ r := h.exists.choose_spec.nonneg
  refine ⟨hr,r+(1+r*(|u|+1)),by positivity,fun t ht => ?_⟩
  refine ocost_le_of_tendsto hl (s:=-(t+1)) (by linarith) ?_
  filter_upwards [h,b] with i hi hb
  convert hi.bound (abs_nonneg u) ((ocost_mono _ (le_abs_self u)).trans hb.le) (t+1) (by positivity) using 2
  ring

end CostShrink

namespace IsCostRank

theorem growth (h : IsCostRank f r) : CostGrowth f r := h.toCostShrink.growth

theorem le_iff (h : IsCostRank f r) : r ≤ s ↔ CostGrowth f s :=
  ⟨h.growth.mono, fun k => h.least k⟩

theorem eq_zero_iff (h : IsCostRank f r) : r = 0 ↔ f = 0 := by
  constructor
  · rintro rfl
    exact CostShrink.zero_iff.mp h.toCostShrink
  · rintro rfl
    exact le_antisymm (h.least .zero) h.nonneg

theorem unique (h : IsCostRank f r) (k : IsCostRank f s) : r = s :=
  le_antisymm (h.least k.growth) (k.least h.growth)

/-- The lower bound on the growth can be supplied by a cost limit. -/
theorem of_tendsto (h : CostShrink f r)
    (lim : Tendsto (fun t => ocost f (-t) / ENNReal.ofReal t) atTop (𝓝 (ENNReal.ofReal r))) :
    IsCostRank f r := by
  refine ⟨h,fun s k => (ENNReal.ofReal_le_ofReal_iff k.nonneg).mp ?_⟩
  obtain ⟨a,_,b⟩ := k.bound
  have e : Tendsto (fun t => s + a/t) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds (x := s) |>.add (tendsto_const_nhds.div_atTop
      (tendsto_id (α:=ℝ) (x:=atTop)) (a:=a))
  refine le_of_tendsto_of_tendsto lim (ENNReal.tendsto_ofReal e) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [show s + a/t = (s*t+a)/t by field_simp, ENNReal.ofReal_div_of_pos ht]
  gcongr
  exact b t ht.le

variable {rk : (X ⟶ Y) → ℝ}

/-- Lower semicontinuity. -/
theorem le_of_limit (hr : ∀ f, IsCostRank f (rk f))
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → (X ⟶ Y)}
    (hl : Tendsto F l (𝓝 f)) (h : ∀ᶠ i in l, rk (F i) ≤ r) :
    rk f ≤ r :=
  (hr f).least (CostShrink.growth_of_limit hl
    (h.mono fun _ hi => (hr _).toCostShrink.mono hi))

theorem tail (hr : ∀ f, IsCostRank f (rk f))
    {F : ℕ → (X ⟶ Y)} (hl : Tendsto F atTop (𝓝 f))
    {d : ℕ → ℝ} (hd : Summable d)
    (h : ∀ j, rk (F (j+1) - F j) ≤ d j) (n : ℕ) :
    rk (F n - f) ≤ ∑' j, d (j+n) := by
  have sm := (summable_nat_add_iff n).mpr hd
  refine le_of_limit hr (tendsto_const_nhds.sub (hl.comp (tendsto_add_atTop_nat n)))
    (.of_forall fun j => ?_)
  refine le_trans ?_ (sm.sum_le_tsum (Finset.range j) fun _ _ => (hr _).nonneg.trans (h _))
  change rk (F n - F (j+n)) ≤ _
  induction j with
  | zero => simp [(hr 0).eq_zero_iff.mpr rfl]
  | succ j ih =>
    rw [Finset.sum_range_succ,
      show F n - F (j+1+n) = F n - F (j+n) + -(F (j+n+1) - F (j+n)) by rw [add_right_comm j]; abel]
    exact (hr _).least (((hr _).le_iff.mp ih).add ((hr _).le_iff.mp (h _)).neg)

theorem rank_tendsto (hr : ∀ f, IsCostRank f (rk f))
    {F : ℕ → (X ⟶ Y)} (hl : Tendsto F atTop (𝓝 f))
    {d : ℕ → ℝ} (hd : Summable d)
    (h : ∀ j, rk (F (j+1) - F j) ≤ d j) :
    Tendsto (fun n => rk (F n - f)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => (hr _).nonneg) (tail hr hl hd h) (tendsto_sum_nat_add d)

end IsCostRank

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
