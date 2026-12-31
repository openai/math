module

public import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-! # Continuity away from the classical ends -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K] [IsAlgClosed K]
variable {x : BLine K} {u : BLine K → ℝ} {f : K → ℝ} {r c : ℝ}

theorem Box.green_self_le (B b : Box K) (h : b.set ⊆ B.set)
    (hx : x ∈ b.set) (hr : 0 < r) (hx' : r ≤ x.rad) :
    b.green x x ≤ Real.log B.outer.r - Real.log r := by
  rw [green, height_self]
  refine sub_le_sub (b.avg_le_const hx ?_) (Real.log_le_log hr hx')
  intro y hy
  exact Real.log_le_log ((b.rad_pos_of_mem_bd hy).trans_le (rad_le_height _ _))
    ((height_le y x B.outer.c).trans (max_le (h (b.bd_subset hy)).1 (h hx).1))

namespace SHPt

/-- Subtract as much log potential centered at x as possible while retaining
the sub-mean inequality at x alone. For the resulting function, that inequality
can be made nearly saturated (relative to the Green height). -/
private theorem nearly_tight (B : Box K) (hx : x ∈ interior B.set) (hx' : 0 < x.rad)
    (hav : ∀ b : Box K, x ∈ interior b.set → b.set ⊆ B.set → u x ≤ b.avg u x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : BLine K → ℝ, (∀ y, v y ≤ u y - u x) ∧
      (∀ b : Box K, x ∈ interior b.set → b.set ⊆ B.set → 0 ≤ b.avg v x) ∧
      ∃ b : Box K, x ∈ interior b.set ∧ b.set ⊆ B.set ∧ b.avg v x < δ * b.green x x := by
  let I := {b : Box K | x ∈ interior b.set ∧ b.set ⊆ B.set}
  let q (b : Box K) := (b.avg u x - u x) / b.green x x
  let α := sInf (q '' I)
  have hI : I.Nonempty := ⟨B, hx, Subset.rfl⟩
  have hlo : 0 ∈ lowerBounds (q '' I) := by
    rintro _ ⟨b, hb, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (hav b hb.1 hb.2)) (b.green_self_pos hb.1 hx').le
  have hα : 0 ≤ α := le_csInf (hI.image _) (fun _ h => hlo h)
  let v y := u y - u x - α * (Real.log (height y x) - Real.log x.rad)
  have eq (b : Box K) (hx : x ∈ interior b.set) :
      b.avg v x = b.avg u x - u x - α * b.green x x := by
    unfold v
    rw [b.avg_sub, b.avg_sub, b.avg_const (interior_subset hx), b.avg_const_mul, b.avg_sub,
      b.avg_const (interior_subset hx), Box.green, height_self]
  refine ⟨v, fun y => sub_le_self _ (mul_nonneg hα (sub_nonneg.mpr (Real.log_le_log hx'
    ((rad_le_height x y).trans_eq (height_comm x y))))), ?_, ?_⟩
  · intro b hx h
    rw [eq b hx, sub_nonneg, ← le_div_iff₀ (b.green_self_pos hx hx')]
    exact csInf_le ⟨0, hlo⟩ ⟨b, ⟨hx, h⟩, rfl⟩
  · obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hI.image q)
      (show α < δ + α by simpa)
    refine ⟨b, hb.1, hb.2, ?_⟩
    rw [eq b hb.1, sub_lt_iff_lt_add, ← add_mul]
    exact (div_lt_iff₀ (b.green_self_pos hb.1 hx')).mp h

private theorem radius_bound_vertex (h : SHPt u x) (hx : 0 < x.rad)
    (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, r ≤ y.rad → (∃ d : Disk K, d.g = y) → u x - 2 * ε < u y := by
  obtain ⟨U, hU, hav⟩ := h.local_avg
  obtain ⟨B, hB, hBU⟩ := exists_box hU
  obtain ⟨M, hM, hM'⟩ := exists_gt (Max.max 0 (Real.log B.outer.r - Real.log r)) |>.imp
    (fun _ h => max_lt_iff.mp h)
  let δ := ε / M / 2
  have hδ : 0 < δ := half_pos (div_pos he hM)
  have hδε : 2 * δ * M = ε := by
    rw [show δ = _ from rfl, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      div_mul_cancel₀ _ hM.ne']
  obtain ⟨v, hv, hav, b, hb, hs, ht⟩ := nearly_tight B hB hx
    (fun b hb hs => hav b hb (hs.trans hBU)) hδ
  have hg := b.green_self_pos hb hx
  have hc := b.continuousAt_green (hx.trans_eq (height_self x).symm)
  filter_upwards [isOpen_interior.mem_nhds hb, hc (lt_mem_nhds (half_lt_self hg)),
    b.continuousAt_avg v (interior_subset hb)
      (lt_mem_nhds ((neg_lt_zero.mpr he).trans_le (hav b hb hs)))]
    with y hy hgy hvy hrad hd
  change -ε < b.avg v y at hvy
  by_cases hxy : x = y
  · rw [hxy]
    exact sub_lt_self _ (by positivity)
  obtain ⟨c, hc, hs', _, eq, heq⟩ := b.exists_cut hb hy hxy hd
  have hw := c.weight_nonneg (interior_subset hc) y
  by_contra! hlow
  apply ht.not_ge
  calc
    _ ≤ 2 * δ * b.green x y := by
      rw [mul_comm (2:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((div_lt_iff₀' (by norm_num : (0:ℝ)<2)).mp hgy).le hδ.le
    _ = c.weight x y * (2 * δ * b.green y y) := by rw [eq, mul_left_comm]
    _ ≤ c.weight x y * ε := by
      apply mul_le_mul_of_nonneg_left _ hw
      rw [← hδε]
      exact mul_le_mul_of_nonneg_left
        ((B.green_self_le b hs (interior_subset hy) hr hrad).trans hM'.le) (by positivity)
    _ ≤ c.weight x y * (b.avg v y - v y) :=
      mul_le_mul_of_nonneg_left (by linarith only [hvy, hv y, hlow]) hw
    _ = b.avg v x - c.avg v x := (heq v).symm
    _ ≤ b.avg v x := sub_le_self _ (hav c hc (hs'.trans hs))


theorem radius_bound (h : SHPt u x) (hu : ∀ᶠ y in 𝓝 x, UpperSemicontinuousAt u y)
    (hr : 0 < r) (hc : c < u x) :
    ∀ᶠ y in 𝓝 x, r ≤ y.rad → c < u y := by
  rcases lt_or_ge x.rad r with hlt | hle
  · obtain ⟨a, ha⟩ := exists_eval_lt hlt
    filter_upwards [(continuous_eval a).continuousAt (gt_mem_nhds ha)]
      with y hy hrad using ((hrad.trans (y.rad_le a)).not_gt hy).elim
  obtain ⟨ε, he, he'⟩ := exists_between (half_pos (sub_pos.mpr hc))
  filter_upwards [hu, eventually_eventually_nhds.mpr (h.radius_bound_vertex (hr.trans_le hle) hr he)]
    with y huy hy hrad
  have he'' := (lt_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp he'
  by_contra! hlow
  obtain ⟨d, ⟨hd, hd'⟩, hd''⟩ := exists_vertex (inter_mem hy
    (huy _ (hlow.trans_lt (lt_sub_comm.mp he''))))
  exact (hd (hrad.trans hd''.le) ⟨d, rfl⟩).not_gt hd'

end SHPt

theorem WPSHAt.radius_bound (hf : WPSHAt x f) (hr : 0 < r) (hc : c < extend f x) :
    ∀ᶠ y in 𝓝 x, r ≤ y.rad → c < extend f y :=
  hf.shPt.radius_bound (hf.eventually.mono fun _ hy => hy.upper) hr hc

omit [IsAlgClosed K] [IsUltrametricDist K] in
theorem rad_expand (x : BLine K) (r : ℝ) : (x.expand r).rad = max x.rad r := by
  refine le_antisymm ?_ (le_ciInf fun a => max_le_max (x.rad_le a) le_rfl)
  by_contra! h
  obtain ⟨a, ha⟩ := exists_eval_lt (max_lt_iff.mp h).1
  exact ((x.expand r).rad_le a).not_gt (max_lt ha (max_lt_iff.mp h).2)

omit [IsAlgClosed K] [IsUltrametricDist K] in
theorem Box.thickness (b : Box K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ b.set, ∀ a, x a ≤ r →
      ∀ y : BLine K, y a ≤ r → y ∈ b.set := by
  classical
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image (insert b.outer b.holes) Disk.r
    (Finset.insert_nonempty ..)
  obtain ⟨r, hr, hr'⟩ := exists_between d.pos
  refine ⟨r, hr, fun x hx a ha y hy => ⟨?_, ?_⟩⟩
  · have h := hr'.le.trans (hmin _ (Finset.mem_insert_self ..))
    exact (y.le_max _ _).trans (max_le (hy.trans h)
      ((x.dist_le _ _).trans (max_le (ha.trans h) hx.1)))
  · intro e he
    by_contra! h
    have h' := hr'.trans_le (hmin _ (Finset.mem_insert_of_mem he))
    exact (hx.2 e he).not_gt ((x.le_max _ _).trans_lt (max_lt (ha.trans_lt h')
      ((y.dist_le _ _).trans_lt (max_lt (hy.trans_lt h') h))))

theorem WPSHOn.disk_le {d : Disk K} (hf : WPSHOn d.closed f) (hx : x ∈ d.closed) :
    extend f x ≤ extend f d.g := by
  rw [← Disk.box_set] at hf hx
  refine SHPt.box_max (fun y hy => (hf y hy).shPt) ?_ x hx
  simp

/-- Uniformly on a box, expansion by sufficiently small radii cannot decrease
a subharmonic function. -/
theorem WPSHOn.small_expand {b : Box K} (hf : WPSHOn b.set f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ b.set, ∀ r < R, extend f x ≤ extend f (x.expand r) := by
  obtain ⟨R, hR, h⟩ := b.thickness
  refine ⟨R, hR, ?_⟩
  intro x hx r hr
  rcases le_or_gt r x.rad with hr' | hr'
  · rw [expand_left hr']
  obtain ⟨a, ha⟩ := exists_eval_lt hr'
  rw [expand_gauss ha.le]
  have hr0 := x.rad_nonneg.trans_lt hr'
  have hin := h x hx a (ha.trans hr).le _ ((gauss_self a hr0.le).trans_le hr.le)
  by_contra! hlt
  have he : ∀ᶠ s in 𝓝 r, extend f (gauss a s) < extend f x :=
    (continuous_gauss a).continuousAt.eventually ((hf _ hin).upper _ hlt)
  obtain ⟨s, hs, hs'⟩ := exists_Ico_subset_of_mem_nhds
    (inter_mem he (ge_mem_nhds hr)) (exists_gt r)
  obtain ⟨d, rfl, hd, hd'⟩ := Disk.exists_between a hr0.le hs
  have hd'' : extend f d.g < extend f x ∧ d.r ≤ R := hs' ⟨hd.le, hd'⟩
  apply hd''.1.not_ge
  have hsub : d.closed ⊆ b.set := fun y hy =>
    h x hx _ (ha.trans hr).le y (le_trans hy hd''.2)
  exact (hf.mono hsub).disk_le (ha.trans hd).le

theorem WPSHAt.small_expand (hf : WPSHAt x f) :
    ∃ R : ℝ, 0 < R ∧ ∀ r < R, extend f x ≤ extend f (x.expand r) := by
  obtain ⟨b, hx, hb⟩ := exists_box hf.eventually
  have hf : WPSHOn b.set f := fun _ hy => hb hy
  obtain ⟨R, hR, h⟩ := hf.small_expand
  exact ⟨R, hR, h x (interior_subset hx)⟩

theorem WPSHAt.continuousAt_expand (hf : WPSHAt (x.expand r) f) :
    ContinuousAt (fun s => extend f (x.expand s)) r := by
  refine tendsto_order.2 ⟨?_, fun c hc =>
    x.continuous_expand.continuousAt.eventually (hf.upper c hc)⟩
  intro c hc
  dsimp only at hc
  rcases le_or_gt r 0 with hr | hr
  · rw [expand_left (hr.trans x.rad_nonneg)] at hf hc
    obtain ⟨R, hR, h⟩ := hf.small_expand
    filter_upwards [gt_mem_nhds (hr.trans_lt hR)] with s hs using hc.trans_le (h s hs)
  · obtain ⟨a, ha, ha'⟩ := exists_between hr
    filter_upwards [x.continuous_expand.continuousAt.eventually (hf.radius_bound ha hc),
      le_mem_nhds ha'] with s hs hs'
    exact hs (by rw [rad_expand]; exact le_trans hs' (le_max_right ..))

omit [IsAlgClosed K] [IsUltrametricDist K] in
@[fun_prop] theorem continuous_expand_fixed (r : ℝ) :
    Continuous (fun x : BLine K => x.expand r) :=
  continuous_iff.mpr fun a => (continuous_eval a).max continuous_const

theorem WPSHAt.continuousAt_expand_fixed (hf : WPSHAt (x.expand r) f) (hr : 0 < r) :
    ContinuousAt (fun y : BLine K => extend f (y.expand r)) x :=
  tendsto_order.2 ⟨fun _ hc =>
    ((continuous_expand_fixed r).continuousAt.eventually (hf.radius_bound hr hc)).mono
      (fun _ hy => hy (by rw [rad_expand]; exact le_max_right ..)),
    fun c hc => (continuous_expand_fixed r).continuousAt.eventually (hf.upper c hc)⟩

theorem BoundedAt.continuousAt (hf : BoundedAt x f) {c : ℝ} (h : Tendsto f x.cn (𝓝 c)) :
    ContinuousAt (extend f) x := by
  refine tendsto_order.2 ⟨?_, hf.upper⟩
  rw [extend_eq_of_tendsto h]
  intro a ha
  obtain ⟨d, hd, hd'⟩ := exists_between ha
  have he : ∀ᶠ z in x.cn, d ≤ f z := h (le_mem_nhds hd')
  filter_upwards [hf.eventually, eventually_cn he] with y hy hy'
    using hd.trans_le (hy.le_extend hy'.frequently)

/-- Resolution (finite depth determines values uniformly to each given tolerance,
locally) gives continuity on the tree. -/
theorem WPSHAt.continuousAt_of_resolution (hf : WPSHAt x f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 x, ∃ δ : ℝ, 0 < δ ∧
      ∀ z w, pt z ∈ U → pt w ∈ U → dist z w < δ → f w ≤ f z + ε) :
    ContinuousAt (extend f) x := by
  apply hf.boundedAt.continuousAt (c := extend f x)
  refine tendsto_order.2 ⟨?_, fun _ => hf.boundedAt.eventually_lt⟩
  intro c hc
  obtain ⟨ε, he, he'⟩ := exists_between (sub_pos.mpr hc)
  obtain ⟨U, hU, δ, hδ, h⟩ := h ε he
  have hexp : Tendsto x.expand (𝓝[>] 0) (𝓝 x) := by
    simpa [ContinuousWithinAt] using
      (x.continuous_expand.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0))
  obtain ⟨R, hR, hm⟩ := hf.small_expand
  obtain ⟨r, hr, hrd, hrr, hU', hf'⟩ :=
    (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hδ)).and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hR)).and (hexp.eventually ((eventually_mem_nhds_iff.mpr hU).and
        hf.eventually))))).exists
  have hpt := (continuous_expand_fixed r).continuousAt.tendsto.comp (tendsto_pt_cn x)
  have hlt : c + ε < extend f (x.expand r) :=
    (lt_sub_iff_add_lt'.mp he').trans_le (hm _ hrr)
  filter_upwards [tendsto_pt_cn x hU,
    hpt.eventually ((eventually_mem_nhds_iff.mpr hU').and hf'.eventually),
    (hf'.continuousAt_expand_fixed hr).tendsto.comp (tendsto_pt_cn x) (lt_mem_nhds hlt)]
    with z hz hz' hlt
  have hy : extend f (gauss z r) ≤ f z + ε := by
    apply hz'.2.boundedAt.extend_le
    filter_upwards [tendsto_pt_cn _ hz'.1,
      tendsto_iff.mp (tendsto_pt_cn (gauss z r)) z (gt_mem_nhds
        ((gauss_self z (le_of_lt hr)).trans_lt hrd))]
      with w hw hwd using h z w hz hw ((dist_comm _ _).trans_lt hwd)
  exact lt_of_add_lt_add_right (lt_of_lt_of_le hlt hy)

end OAI.NumberTheory.Langlands.BLine
