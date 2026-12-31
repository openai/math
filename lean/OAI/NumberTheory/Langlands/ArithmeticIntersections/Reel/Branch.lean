module

public import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Trapping on one branch

Inside a prescribed hanging branch one can trap by a compactum
of classical points to control a bounded subharmonic value at
the vertex, up to epsilon. First cut through a nearby vertex
in this branch: its weight approaches one.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine Filter Set Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

private lemma green_diag (d : Disk K) {b : Box K} (hx : d.g ∈ b.set) :
    Tendsto (fun r => b.green (gauss d.c r) (gauss d.c r))
      (𝓝 d.r) (𝓝 (b.green d.g d.g)) := by
  have h : Tendsto (gauss d.c) (𝓝 d.r) (𝓝 d.g) := (continuous_gauss _).continuousAt
  have k : Tendsto (fun r => (gauss d.c r).rad) (𝓝 d.r) (𝓝 d.g.rad) := by
    rw [d.rad_g]
    apply tendsto_id.congr'
    filter_upwards [le_mem_nhds d.pos] with r hr using (rad_gauss _ hr).symm
  simp only [Box.green, Box.avg, height_self]
  exact (tendsto_finsetSum _ fun z hz =>
    ((b.continuousAt_weight hx z).tendsto.comp h).mul
      (((continuous_height z).continuousAt.tendsto.comp h).log
        ((b.rad_pos_of_mem_bd hz).trans_le (rad_le_height z d.g)).ne')).sub
    (k.log (d.rad_g.trans_ne d.pos.ne'))

private lemma near_cut (d : Disk K) {b : Box K} (hx : d.g ∈ interior b.set)
    (M : ℝ) {s t : ℝ} (hst : s < t) :
    ∃ y ∈ interior b.set ∩ d.opened, ∃ c : Box K, d.g ∈ c.set ∧ c.set ⊆ b.set ∧ y ∈ c.bd ∧
      M - t < c.weight d.g y * (M - s) := by
  let G y := b.green d.g y / b.green y y * (M - s)
  have r0 : 0 < d.g.rad := by rw [d.rad_g]; exact d.pos
  have g0 := (b.green_self_pos hx r0).ne'
  have h : Tendsto (gauss d.c) (𝓝 d.r) (𝓝 d.g) := (continuous_gauss _).continuousAt
  have k : Tendsto (fun r => G (gauss d.c r)) (𝓝 d.r) (𝓝 (G d.g)) :=
    (((b.continuousAt_green (by rw [height_self]; exact r0)).tendsto.comp h).div
      (green_diag d (interior_subset hx)) g0).mul tendsto_const_nhds
  have l : M - t < G d.g := by simpa [G, div_self g0] using hst
  obtain ⟨a, ha, hat⟩ := exists_Ioc_subset_of_mem_nhds
    (inter_mem (h (isOpen_interior.mem_nhds hx)) (k (lt_mem_nhds l))) (exists_lt _)
  obtain ⟨e, ec, er, er'⟩ := Disk.exists_between d.c (le_max_left 0 a) (max_lt d.pos ha)
  have ye : e.g ∈ interior b.set ∧ M - t < G e.g := by
    rw [Disk.g, ec]
    exact hat ⟨(le_max_right _ _).trans_lt er, er'.le⟩
  have op : e.g d.c < d.r := by rw [← ec, e.g_c]; exact er'
  obtain ⟨c, hc, cb, yc, eq, -⟩ := b.exists_cut hx ye.1
    (fun i => (op.trans_eq d.g_c.symm).ne (by rw [i])) ⟨e, rfl⟩
  refine ⟨e.g, ⟨ye.1, op⟩, c, interior_subset hc, cb, yc, ?_⟩
  have g := (b.green_self_pos ye.1 (by rw [e.rad_g]; exact e.pos)).ne'
  simpa only [G, eq, mul_div_cancel_right₀ _ g] using ye.2

/-- With uniform upper bound on the extension. -/
private lemma local_branch_trap [CompleteSpace K] (d : Disk K)
    {b : Box K} (hx : d.g ∈ interior b.set) {r t : ℝ} (hrt : r < t) (M : ℝ) :
    ∃ H : Set K, IsCompact H ∧ pt '' H ⊆ b.set ∩ d.opened ∧
      ∀ f, WPSHOn b.set f → (∀ z ∈ b.set, extend f z ≤ M) → (∀ z ∈ H, f z < r) →
        extend f d.g ≤ t := by
  obtain ⟨s, rs, st⟩ := exists_between hrt
  obtain ⟨y, ⟨yb, yd⟩, c, xc, cb, yc, w⟩ := near_cut d hx M st
  obtain ⟨a, ya, sub⟩ := exists_box (inter_mem (isOpen_interior.mem_nhds yb)
    (d.isOpen_opened.mem_nhds yd))
  obtain ⟨C, hC, hp, hi, htrap⟩ := Box.exists_trap_bound (sub.trans inter_subset_left)
    (interior_subset ya) isOpen_univ (subset_univ _) rs M
  have cd : C ⊆ b.set ∩ d.opened := fun z hz =>
    ⟨interior_subset (sub (hi hz).2).1, (sub (hi hz).2).2⟩
  refine ⟨pt ⁻¹' C, ?_, image_subset_iff.mpr (fun _ hz => cd hz), ?_⟩
  · rwa [isEmbedding_pt.isInducing.isCompact_iff, image_preimage_eq_of_subset hp]
  intro f hf hM h
  have l : extend f y < s := by
    refine htrap _ (fun _ hy sub => (hf.mono sub).extend_le_sum (interior_subset hy))
      (fun z hz => hM z (b.bd_subset hz)) (fun z hz => ?_)
    obtain ⟨z, rfl⟩ := hp hz
    have H := hf _ (cd hz).1
    exact (H.upper r (H.extend_pt.trans_lt (h z hz))).mono fun _ h => h.le
  have L : c.weight d.g y * (M - s) ≤ c.avg (fun z => M - extend f z) d.g :=
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl l.le) (c.weight_nonneg xc y)).trans
      (Finset.single_le_sum (fun z hz => mul_nonneg (c.weight_nonneg xc z)
        (sub_nonneg.mpr (hM z (cb (c.bd_subset hz))))) yc)
  rw [c.avg_sub, c.avg_const xc] at L
  exact ((hf.mono cb).extend_le_sum xc).trans (sub_lt_sub_iff_left _ |>.mp (w.trans_le L)).le


variable [CompleteSpace K]

lemma branch_trap {y : BLine K} {x : K} {W : Set K} {f r : K → ℝ} {V : Set (BLine K)}
    (ho : IsOpen V) (hy : y ∈ V) (hx : pt x ≠ y) {s ε : ℝ}
    (hf : ∃ d : Disk K, d.g = y ∧ ∀ᶠ z in y.cn, pt z ∈ d.opened → z ∈ W ∧ f z ≤ s + ε)
    (hr : BoundedAt y r) (hε : 0 < ε) :
    ∃ H : Set K, H ⊆ W ∧ IsCompact H ∧ x ∉ H ∧ pt '' H ⊆ V ∧
      ∀ g, WPSHOn V g → (∀ z, pt z ∈ V → g z ≤ r z) →
        (∀ z ∈ H, g z ≤ f z + ε) → extend g y ≤ s + 3 * ε := by
  obtain ⟨d, rfl, hf⟩ := hf
  obtain ⟨M, hM⟩ := hr
  obtain ⟨b, hb, sub⟩ := exists_box (inter_mem (ho.mem_nhds hy)
    (inter_mem (isOpen_compl_singleton.mem_nhds hx.symm)
      (inter_mem (eventually_comap.mp hf) (eventually_cn hM))))
  obtain ⟨H, hc, hs, trap⟩ := local_branch_trap d hb
    (show s + 5 / 2 * ε < s + 3 * ε by linarith) M
  rw [image_subset_iff] at hs
  have w (z) (hz : z ∈ H) := (sub (hs hz).1).2.2.1 z rfl (hs hz).2
  refine ⟨_, fun z hz => (w z hz).1, hc, fun hx => (sub (hs hx).1).2.1 rfl,
    image_subset_iff.mpr fun z hz => (sub (hs hz).1).1, ?_⟩
  intro g hg gm gg
  refine trap g (hg.mono (sub.trans inter_subset_left)) (fun z hz => ?_)
    (fun z hz => (gg z hz).trans_lt (by linarith [(w z hz).2]))
  have zv := (sub hz).1
  apply (hg _ zv).boundedAt.extend_le
  filter_upwards [(tendsto_pt_cn z).eventually (ho.eventually_mem zv), (sub hz).2.2.2]
    with t ht k using (gm t ht).trans (le_trans (le_abs_self _) k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
