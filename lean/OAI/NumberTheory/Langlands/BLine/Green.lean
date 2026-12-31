module

public import OAI.NumberTheory.Langlands.BLine.Avg

/-! # Positive Green deficit -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

/-- Radius of the least upper bound, i.e., the smallest disk containing both. -/
def height (x y : BLine K) : ℝ :=
  ⨅ a, max (x a) (y a)

theorem height_comm (x y : BLine K) : height x y = height y x := by
  unfold height
  exact iInf_congr (fun a => max_comm ..)

@[simp] theorem height_self (x : BLine K) : height x x = x.rad := by
  simp [height, rad]

theorem rad_le_height (x y : BLine K) : x.rad ≤ height x y :=
  le_ciInf fun a => (x.rad_le a).trans (le_max_left ..)

theorem height_le (x y : BLine K) (a : K) : height x y ≤ max (x a) (y a) :=
  ciInf_le ⟨0, forall_mem_range.mpr fun b => (x.nonneg b).trans (le_max_left ..)⟩ a

theorem eval_le_max_height (x y : BLine K) (a : K) :
    x a ≤ max (y a) (height x y) := by
  rcases le_or_gt (x a) (y a) with h|h
  · exact h.trans (le_max_left ..)
  apply le_max_of_le_right
  refine le_ciInf fun b => ?_
  by_contra! h'
  exact lt_irrefl _ ((x.le_max a b).trans_lt (max_lt (max_lt_iff.mp h').1
    ((y.dist_le b a).trans_lt (max_lt (max_lt_iff.mp h').2 h))))

@[fun_prop]
theorem continuous_height (x : BLine K) : Continuous (height x) := by
  rw [continuous_iff_continuousAt]
  intro y
  apply tendsto_order.2
  constructor
  · intro r hr
    rcases lt_or_ge r x.rad with h|h
    · exact Eventually.of_forall fun z => h.trans_le (rad_le_height x z)
    obtain ⟨s, hs, hs'⟩ := exists_between hr
    obtain ⟨a, ha⟩ := exists_eval_lt (h.trans_lt hs)
    have hya : s < y a :=
      (lt_max_iff.mp (hs'.trans_le (height_le x y a))).resolve_left ha.not_gt
    filter_upwards [(continuous_eval a).continuousAt (lt_mem_nhds hya)] with z hz
    rw [height_comm]
    exact hs.trans ((lt_max_iff.mp (lt_of_lt_of_le hz (eval_le_max_height z x a))).resolve_left
      ha.not_gt)
  · intro r hr
    obtain ⟨a, ha⟩ : ∃ a, max (x a) (y a) < r := by
      by_contra! h
      exact hr.not_ge (le_ciInf h)
    filter_upwards [(continuous_eval a).continuousAt (gt_mem_nhds (max_lt_iff.mp ha).2)]
      with z hz using (height_le x z a).trans_lt (max_lt (max_lt_iff.mp ha).1 hz)

variable [IsUltrametricDist K]

theorem height_gauss (x : BLine K) (a : K) {r : ℝ} (hr : 0 ≤ r) :
    height x (gauss a r) = max (x a) r := by
  have h : r ≤ height x (gauss a r) := by
    rw [height_comm]
    exact (rad_gauss a hr).symm.trans_le (rad_le_height _ _)
  have h₁ := height_le x (gauss a r) a
  have h₂ := eval_le_max_height x (gauss a r) a
  rw [gauss_self a hr] at h₁ h₂
  exact le_antisymm h₁ (max_le (h₂.trans (max_le h le_rfl)) h)

@[simp] theorem height_pt (x : BLine K) (a : K) : height x (pt a) = x a := by
  simpa [gauss, x.nonneg a] using height_gauss x a (le_refl 0)

namespace Box

variable {x y : BLine K}

theorem rad_pos_of_mem_bd (b : Box K) (hx : x ∈ b.bd) : 0 < x.rad := by
  rcases b.mem_bd.mp hx with rfl | ⟨d, _, rfl⟩
  · simpa using b.outer.pos
  · simpa using d.pos

variable [IsAlgClosed K] (b : Box K)

/-- From an interior point there is positive probability of exiting on the
"far side" (a boundary vertex not below this point). -/
theorem exists_weight_pos_height (hx : x ∈ interior b.set) :
    ∃ y ∈ b.bd, 0 < b.weight x y ∧ x.rad < height x y := by
  have hs := interior_subset hx
  by_contra! h
  obtain ⟨y, hy, hw⟩ : ∃ y ∈ b.bd, 0 < b.weight x y := by
    by_contra! h'
    exact zero_lt_one.not_ge ((b.sum_weight hs).symm.trans_le (Finset.sum_nonpos h'))
  have ht := h y hy hw
  have hout := b.rad_lt hs (show x ≠ b.outer.g from by
    rw [b.interior_set] at hx
    exact fun e => hx.2 (b.mem_bd.mpr (Or.inl e)))
  rcases b.mem_bd.mp hy with rfl | ⟨d, hd, rfl⟩
  · rw [height_comm] at ht
    exact hout.not_ge ((b.outer.rad_g.symm.trans_le (rad_le_height _ _)).trans ht)
  have hlt : d.r < x d.c := by
    by_contra! hle
    rw [b.interior_set] at hx
    rw [height_comm] at ht
    have e : x = d.g :=
      eq_gauss ((d.rad_g.symm.trans_le (rad_le_height _ _)).trans ht) hle
    exact hx.2 (e.symm ▸ hy)
  have hmiss : pt d.c ∉ b.set := by
    intro hmem
    exact d.pos.not_ge (by simpa using hmem.2 d hd)
  have hh := (b.log_eq_sum hmiss hs).symm.trans (b.avg_const hs _).symm
  apply hh.not_lt
  refine Finset.sum_lt_sum ?_ ⟨d.g, hy, mul_lt_mul_of_pos_left ?_ hw⟩
  · intro z hz
    rcases (b.weight_nonneg hs z).eq_or_lt with he|hw
    · rw [← he, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log
      ((b.rad_pos_of_mem_bd hz).trans_le (z.rad_le _)) ?_) hw.le
    exact (eval_le_max_height _ _ _).trans (max_le le_rfl
      ((height_comm z x).trans_le ((h z hz hw).trans (x.rad_le _))))
  · rw [d.g_c]
    exact Real.log_lt_log d.pos hlt


/-- Green kernel, using the logarithm with a pole at y. We only use this where
height x y is positive. -/
def green (x y : BLine K) : ℝ :=
  b.avg (fun z => Real.log (height z y)) x - Real.log (height x y)

theorem green_self_pos (hx : x ∈ interior b.set) (hr : 0 < x.rad) :
    0 < b.green x x := by
  rw [green, height_self, sub_pos, ← b.avg_const (interior_subset hx) (Real.log _)]
  obtain ⟨y, hy, hw, ht⟩ := b.exists_weight_pos_height hx
  refine Finset.sum_lt_sum ?_ ⟨y, hy, mul_lt_mul_of_pos_left
    (Real.log_lt_log hr (ht.trans_eq (height_comm x y))) hw⟩
  exact fun z _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log hr ((rad_le_height x z).trans_eq (height_comm x z)))
    (b.weight_nonneg (interior_subset hx) z)

private theorem continuous_green_avg (x) :
    Continuous (fun y => b.avg (fun z => Real.log (height z y)) x) :=
  continuous_finsetSum _ fun z hz => continuous_const.mul ((continuous_height z).log
    (fun y => ((b.rad_pos_of_mem_bd hz).trans_le (rad_le_height z y)).ne'))

theorem continuousAt_green (h : 0 < height x y) : ContinuousAt (b.green x) y :=
  (b.continuous_green_avg x).continuousAt.sub ((continuous_height x).continuousAt.log h.ne')

theorem eventually_green_pos (hx : x ∈ interior b.set) :
    ∀ᶠ y in 𝓝 x, 0 < height x y → 0 < b.green x y := by
  rcases x.rad_nonneg.eq_or_lt with h|h
  · have hlt : height x x < Real.exp (b.avg (fun z => Real.log (height z x)) x) := by
      rw [height_self, ← h]
      exact Real.exp_pos _
    filter_upwards [(continuous_height x).continuousAt.eventually_lt
      (b.continuous_green_avg x).rexp.continuousAt hlt] with y hy h
    exact sub_pos.mpr ((Real.log_lt_iff_lt_exp h).mpr hy)
  · filter_upwards [b.continuousAt_green (h.trans_eq (height_self x).symm)
      (lt_mem_nhds (b.green_self_pos hx h))] with y hy _ using hy

/-- Cutting through any strict interior vertex y. The new weight at y times
green(y,y) equals green(x,y), and there is a simple average change formula. -/
theorem exists_cut (hx : x ∈ interior b.set) (hy : y ∈ interior b.set)
    (hne : x ≠ y) (hy' : ∃ d : Disk K, d.g = y) :
    ∃ c : Box K, x ∈ interior c.set ∧ c.set ⊆ b.set ∧ y ∈ c.bd ∧
      b.green x y = c.weight x y * b.green y y ∧
      ∀ u, b.avg u x - c.avg u x = c.weight x y * (b.avg u y - u y) := by
  obtain ⟨d, hd⟩ := hy'
  obtain ⟨e, he, he'⟩ := b.free d (hd.symm ▸ interior_subset hy)
    (isOpen_compl_singleton.mem_nhds (hd.trans_ne hne.symm))
  obtain rfl := he.trans hd
  have hx' : x ∉ e.opened := fun h => (he' h).2 rfl
  obtain ⟨c, hc⟩ := b.exists_inter_opened_compl e ⟨x, interior_subset hx, hx'⟩
  have hcx : x ∈ interior c.set := by
    rw [hc, interior_inter]
    exact ⟨hx, mem_interior_iff_mem_nhds.mpr (e.compl_opened_mem_nhds hx' hne)⟩
  have hs := hc.subset.trans inter_subset_left
  have hbd : e.g ∈ c.bd := by
    change e.g ∈ (c.bd : Set _)
    rw [← c.frontier_set, hc, frontier_eq_closure_inter_closure]
    refine ⟨subset_closure ⟨interior_subset hy, e.g_c.ge.not_gt⟩,
      closure_mono ?_ e.g_mem_closure_opened⟩
    exact fun _ hz hm => hm.2 hz
  have hbd' (z) (hz : z ∈ c.bd) (hne : z ≠ e.g) : z ∈ b.bd := by
    have hm := hc.subset (c.bd_subset hz)
    by_contra h
    have h' : z ∈ interior c.set := by
      rw [hc, interior_inter, b.interior_set]
      exact ⟨⟨hm.1, h⟩, mem_interior_iff_mem_nhds.mpr (e.compl_opened_mem_nhds hm.2 hne)⟩
    rw [c.interior_set] at h'
    exact h'.2 hz
  have eq := fun u => c.avg_cut hs hbd hbd' u (interior_subset hcx)
  refine ⟨c, hcx, hs, hbd, ?_, eq⟩
  let H (z : BLine K) := Real.log (height z e.g)
  have hH (z) (hz : z ∈ c.set) : H z = Real.log (z e.c) := by
    unfold H Disk.g
    have hle : e.r ≤ z e.c := not_lt.mp (hc.subset hz).2
    rw [height_gauss _ _ e.pos.le, max_eq_left hle]
  have hmiss : pt e.c ∉ c.set := by
    intro h
    apply (hc.subset h).2
    simpa [Disk.opened] using e.pos
  change b.avg H x - H x = _ * (b.avg H _ - H _)
  rw [← eq, c.avg_congr (fun z hz => hH z (c.bd_subset hz)), hH x (interior_subset hcx)]
  exact congrArg (b.avg H x - ·) (c.log_eq_sum hmiss (interior_subset hcx))

end Box

end OAI.NumberTheory.Langlands.BLine
