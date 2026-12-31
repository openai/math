module

public import OAI.NumberTheory.Langlands.BLine.Box
public import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Neighborhoods and directions -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable {x : BLine K} {a : K}

/-- If a distance isn't locally constant, then we are at a concentric Gauss point
(or the center). -/
theorem eventually_eval_eq [IsUltrametricDist K]
    (h : x ≠ gauss a (x a)) : ∀ᶠ y : BLine K in 𝓝 x, y a = x a := by
  obtain ⟨z, hz⟩ := exists_eval_lt
    (lt_of_not_ge fun h' => h (eq_gauss h' le_rfl))
  have e := dist_of_lt hz
  filter_upwards [(continuous_eval z).continuousAt (gt_mem_nhds hz)] with y hy
  change y z < x a at hy
  rw [eval_of_lt_dist (hy.trans_eq e.symm), e]

namespace Disk

variable (d : Disk K)

theorem compact_closed : IsCompact d.closed :=
  compact_eval_le _ _

theorem isOpen_opened : IsOpen d.opened :=
  isOpen_lt (continuous_eval _) continuous_const

theorem opened_subset_closed : d.opened ⊆ d.closed :=
  fun x hx => (show x d.c < d.r from hx).le

variable {d e : Disk K}

def Inside (d e : Disk K) : Prop := dist d.c e.c ≤ e.r ∧ d.r ≤ e.r

theorem Inside.closed_subset (h : d.Inside e) : d.closed ⊆ e.closed :=
  fun x hx => (x.le_max _ _).trans (max_le (le_trans hx h.2) h.1)

theorem inside_of_inter (hd : x ∈ d.closed) (he : x ∈ e.closed)
    (hr : d.r ≤ e.r) : d.Inside e :=
  ⟨(x.dist_le _ _).trans (max_le (le_trans hd hr) he), hr⟩

theorem opened_subset (hc : dist d.c e.c < e.r) (hr : d.r ≤ e.r) :
    d.opened ⊆ e.opened :=
  fun x hx => (x.le_max _ _).trans_lt (max_lt (lt_of_lt_of_le hx hr) hc)

/-- Either `d.closed` and `e.opened` are disjoint, or the former is contained in
the latter, or `e` is inside `d`. -/
theorem inside_of_inter_opened {y : BLine K} (hd : x ∈ d.closed)
    (he : x ∈ e.opened) (hd' : y ∈ d.closed) (he' : y ∉ e.opened) :
    e.Inside d := by
  rcases le_or_gt e.r d.r with h|h
  · exact inside_of_inter (e.opened_subset_closed he) hd h
  exfalso
  exact he' ((y.le_max _ _).trans_lt (max_lt (lt_of_le_of_lt hd' h)
    ((x.dist_le _ _).trans_lt (max_lt (lt_of_le_of_lt hd h) he))))

variable (d) [IsUltrametricDist K]

theorem continuous_vertex : Continuous (gauss d.c) :=
  continuous_gauss _

theorem g_apply (a : K) : d.g a = max (dist d.c a) d.r := rfl

@[simp] theorem g_c : d.g d.c = d.r :=
  gauss_self _ d.pos.le

@[simp] theorem rad_g : d.g.rad = d.r :=
  rad_gauss _ d.pos.le

theorem g_mem_closed : d.g ∈ d.closed := d.g_c.le

theorem inside_iff (e : Disk K) : d.Inside e ↔ d.g ∈ e.closed :=
  max_le_iff.symm

theorem g_mem_closure_opened : d.g ∈ closure d.opened := by
  refine isClosed_closure.mem_of_tendsto
    ((continuous_gauss d.c).continuousAt (x := d.r) |>.mono_left
      (nhdsWithin_le_nhds (s := Iio d.r))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply subset_closure
  change max (dist d.c d.c) r < d.r
  exact max_lt (by simpa using d.pos) hr

theorem g_mem_closure_not_closed : d.g ∈ closure d.closedᶜ := by
  refine isClosed_closure.mem_of_tendsto
    ((continuous_gauss d.c).continuousAt (x := d.r) |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi d.r))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply subset_closure
  exact fun h => not_le_of_gt hr ((le_max_right (dist d.c d.c) r).trans (show _ ≤ d.r from h))

theorem closed_mem_nhds (hx : x ∈ d.closed) (hne : x ≠ d.g) :
    d.closed ∈ 𝓝 x := by
  rcases (show x d.c ≤ d.r from hx).eq_or_lt with h|h
  · filter_upwards [eventually_eval_eq (show x ≠ gauss d.c (x d.c) from h.symm ▸ hne)]
      with y hy using le_of_eq (hy.trans h)
  · exact (continuous_eval _).continuousAt (ge_mem_nhds h)

theorem compl_opened_mem_nhds (hx : x ∉ d.opened) (hne : x ≠ d.g) :
    d.openedᶜ ∈ 𝓝 x := by
  rcases (show d.r ≤ x d.c from le_of_not_gt hx).eq_or_lt with h|h
  · filter_upwards [eventually_eval_eq (show x ≠ gauss d.c (x d.c) from h ▸ hne)]
      with y hy using not_lt_of_ge (h.trans hy.symm).le
  · filter_upwards [(continuous_eval d.c).continuousAt (le_mem_nhds h)]
      with y hy using not_lt_of_ge (show d.r ≤ y d.c from hy)

theorem frontier_closed : frontier d.closed = {d.g} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · intro x hx
    by_contra h
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (d.closed_mem_nhds
      (d.compact_closed.isClosed.frontier_subset hx) h))
  · rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure d.g_mem_closed, d.g_mem_closure_not_closed⟩

theorem frontier_opened : frontier d.opened = {d.g} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
  · rw [← frontier_compl]
    intro x hx
    by_contra h
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (d.compl_opened_mem_nhds
      (d.isOpen_opened.isClosed_compl.frontier_subset hx) h))
  · rw [frontier_eq_closure_inter_closure]
    exact ⟨d.g_mem_closure_opened, subset_closure d.g_c.ge.not_gt⟩

omit [IsUltrametricDist K] in
theorem exists_between [IsAlgClosed K] (c : K) {r s : ℝ} (hr : 0 ≤ r) (h : r < s) :
    ∃ d : Disk K, d.c = c ∧ r < d.r ∧ d.r < s := by
  obtain ⟨a, h, k⟩ := exists_norm_between K hr h
  exact ⟨⟨c, _, hr.trans_lt h, a, rfl⟩, rfl, h, k⟩

end Disk
end OAI.NumberTheory.Langlands.BLine
