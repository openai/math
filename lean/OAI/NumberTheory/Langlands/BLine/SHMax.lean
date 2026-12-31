module

public import OAI.NumberTheory.Langlands.BLine.Green

/-! # Strong maximum principle and comparison -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K] [IsAlgClosed K] {u : BLine K → ℝ} {x : BLine K}

/-- Strict vertices of radius larger than x.rad accumulate at x. -/
theorem exists_vertex {V : Set (BLine K)} (h : V ∈ 𝓝 x) :
    ∃ d : Disk K, d.g ∈ V ∧ x.rad < d.g.rad := by
  have hexp : x.expand ⁻¹' V ∈ 𝓝 x.rad := by
    apply x.continuous_expand.continuousAt
    rwa [expand_left le_rfl]
  obtain ⟨s, hs, hs'⟩ := exists_Ico_subset_of_mem_nhds hexp (exists_gt _)
  obtain ⟨d, _, hd, hd'⟩ := Disk.exists_between (0:K) x.rad_nonneg hs
  obtain ⟨a, ha⟩ := exists_eval_lt hd
  refine ⟨{ d with c := a }, ?_, by rw [Disk.rad_g]; exact hd⟩
  change gauss a d.r ∈ V
  rw [← expand_gauss ha.le]
  exact hs' ⟨hd.le, hd'⟩

namespace SHPt

theorem strong_max (h : SHPt u x) (hu : ∀ᶠ y in 𝓝 x, UpperSemicontinuousAt u y)
    (hm : IsLocalMax u x) : ∀ᶠ y in 𝓝 x, u y = u x := by
  obtain ⟨U, hU, hav⟩ := h.local_avg
  obtain ⟨b, hx, hb⟩ := exists_box (inter_mem hU (show {y | u y ≤ u x} ∈ 𝓝 x from hm))
  have hs := hb.trans inter_subset_left
  have hle y hy : u y ≤ u x := (hb hy).2
  filter_upwards [hu, (isOpen_interior.mem_nhds hx),
    eventually_eventually_nhds.mpr (b.eventually_green_pos hx)] with y huy hy he
  refine (hle y (interior_subset hy)).eq_or_lt.resolve_right ?_
  intro hlt
  obtain ⟨d, ⟨⟨hd, hg⟩, hlt⟩, -⟩ := exists_vertex
    (inter_mem (inter_mem (isOpen_interior.mem_nhds hy) he) (huy _ hlt))
  have hlt : u d.g < u x := hlt
  have hne : x ≠ d.g := fun e => hlt.ne (congrArg u e.symm)
  obtain ⟨c, hcx, hc, hcd, eq, -⟩ := b.exists_cut hx hd hne ⟨d, rfl⟩
  have hpos := (show 0 < height x d.g → 0 < b.green x d.g from hg) (by
    rw [Disk.g, height_gauss _ _ d.pos.le]
    exact d.pos.trans_le (le_max_right ..))
  rw [eq] at hpos
  have hx := interior_subset hcx
  have hw : 0 < c.weight x d.g :=
    (c.weight_nonneg hx d.g).lt_of_ne (Ne.symm (left_ne_zero_of_mul hpos.ne'))
  apply (hav c hcx (hc.trans hs)).not_gt
  calc
    c.avg u x < c.avg (fun _ => u x) x :=
      Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left (hle _ (hc (c.bd_subset hz)))
        (c.weight_nonneg hx z)) ⟨_, hcd, mul_lt_mul_of_pos_left hlt hw⟩
    _ = u x := c.avg_const hx _


variable {b : Box K}

theorem box_max (hu : ∀ x ∈ b.set, SHPt u x) {r : ℝ}
    (hb : ∀ x ∈ b.bd, u x ≤ r) :
    ∀ x ∈ b.set, u x ≤ r :=
  b.max_principle (fun x hx => (hu x hx).upper) (fun x hx =>
    (hu x (interior_subset hx)).strong_max (by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy using (hu y hy).upper)) hb

theorem box_le (hu : ∀ x ∈ b.set, SHPt u x) {f : K → ℝ} (hf : HarmOn b.set f)
    (hb : ∀ x ∈ b.bd, u x ≤ extend f x) :
    ∀ x ∈ b.set, u x ≤ extend f x :=
  fun x hx => sub_nonpos.mp (box_max (fun y hy => (hu y hy).sub_harm (hf y hy))
    (fun y hy => sub_nonpos.mpr (hb y hy)) x hx)

theorem le_avg (hu : ∀ x ∈ b.set, SHPt u x) (hx : x ∈ b.set) : u x ≤ b.avg u x :=
  (box_le hu (b.harmOn_interp u) (fun _ hy => (b.extend_interp_of_mem_bd u hy).ge) x hx).trans_eq
    (b.extend_interp u hx)

end SHPt

end OAI.NumberTheory.Langlands.BLine
