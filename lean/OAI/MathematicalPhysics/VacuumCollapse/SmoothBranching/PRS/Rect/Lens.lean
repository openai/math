module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChartStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Base

/-!
# Lens helpers

Elementary API for sequences of swaps in the independent-radiation rectangle.
Shape of lens and cap, stability of the strict temporal tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cone.Extensions

open _root_.Filter Set Cyl
open scoped Topology ContDiff

/-! ## Restrictions and subsequences -/

section
variable {m n : ℕ∞ω} {U U' : Set (V 4)} {g A : Fabric}
  {p : ℕ} {W : unitInterval → Fabric} {f : ℕ → Fabric}
  {s : ℕ → ℤ → unitInterval} {φ : ℕ → ℕ}

theorem Clear.of_le (h : Clear n g U) (hle : m ≤ n) : Clear m g U :=
  ⟨fun x hx => (h.cd x hx).of_le hle, h.sliced, h.vac⟩

theorem Clear.mono (h : Clear n g U) (hU : U' ⊆ U) : Clear n g U' :=
  ⟨fun x hx => h.cd x (hU hx), fun x hx => h.sliced x (hU hx), fun x hx => h.vac x (hU hx)⟩

theorem Sound.of_le (h : Sound n g U) (hle : m ≤ n) : Sound m g U :=
  ⟨h.toClear.of_le hle, h.tempered⟩

theorem Sound.mono (h : Sound n g U) (hU : U' ⊆ U) : Sound n g U' :=
  ⟨h.toClear.mono hU, fun x hx => h.tempered x (hU hx)⟩

theorem Asym.of_le (h : Asym n g A) (hle : m ≤ n) : Asym m g A :=
  fun x hx => (h x hx).of_le hle

theorem Tracks.of_le (h : Tracks p n W f s) (hle : m ≤ n) : Tracks p m W f s :=
  fun j hj k hk a ha x hx => (h j hj k hk a ha x hx).of_le hle

theorem Track.of_le (h : Track p n W f) (hle : m ≤ n) : Track p m W f :=
  h.imp fun _ hs => ⟨hs.1, hs.2.of_le hle⟩

/-- Uniform vanishing of the sizes of steps. -/
theorem Schedule.uniform (hs : Schedule s) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ i in atTop, ∀ k, dist (s i (k + 1)) (s i k) ∈ U := by
  classical
  let P (i : ℕ) (k : ℤ) := dist (s i (k + 1)) (s i k) ∈ U
  let k (i : ℕ) := Classical.epsilon fun k => ¬ P i k
  refine ((hs.step k).eventually (show ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ U from hU)).mono ?_
  intro i hi j
  by_contra hj
  exact Classical.epsilon_spec (⟨j, hj⟩ : ∃ j, ¬ P i j) hi

theorem Schedule.comp_tendsto (hs : Schedule s) (hφ : Tendsto φ atTop atTop) :
    Schedule (s ∘ φ) :=
  ⟨fun k => (hs.fixed k).comp hφ, fun i => hs.tail (φ i), fun k _ hU =>
    (hφ.eventually (hs.uniform hU)).mono fun i hi => hi (k i)⟩

theorem Schedule.comp_strictMono (hs : Schedule s) (hφ : StrictMono φ) : Schedule (s ∘ φ) :=
  hs.comp_tendsto hφ.tendsto_atTop

theorem Tracks.comp_tendsto (h : Tracks p n W f s) (hφ : Tendsto φ atTop atTop) :
    Tracks p n W (f ∘ φ) (s ∘ φ) :=
  fun j hj => h (φ ∘ j) (hφ.comp hj)

theorem Track.comp_tendsto (h : Track p n W f) (hφ : Tendsto φ atTop atTop) :
    Track p n W (f ∘ φ) := by
  obtain ⟨s, hs, ht⟩ := h
  exact ⟨s ∘ φ, hs.comp_tendsto hφ, ht.comp_tendsto hφ⟩

theorem Track.comp_strictMono (h : Track p n W f) (hφ : StrictMono φ) :
    Track p n W (f ∘ φ) :=
  h.comp_tendsto hφ.tendsto_atTop

theorem Deep.of_le (h : Deep n f) (hle : m ≤ n) : Deep m f := by
  intro j hj k hk
  obtain ⟨ψ, V, hψ, hc, hg⟩ := h j hj k hk
  exact ⟨ψ, V, hψ, fun x hx => (hc x hx).of_le hle, hg⟩

theorem Deep.comp_tendsto (h : Deep n f) (hφ : Tendsto φ atTop atTop) : Deep n (f ∘ φ) :=
  fun j hj => h (φ ∘ j) (hφ.comp hj)

end

/-! ## Basic sets -/

/-- Closed cap; the filled lens up to and including its outer level. -/
def cap (T : ℝ) : Set (V 4) := {x | x ≠ 0 → logSize x ≤ T}

variable {S T : ℝ} {x : V 4}

theorem mem_lens : x ∈ lens T ↔ x ≠ 0 ∧ logSize x < T := Iff.rfl

theorem mem_filled : x ∈ filled T ↔ (x ≠ 0 → logSize x < T) := by
  by_cases hx : x = 0 <;> simp [filled, hx, mem_lens]

theorem mem_cap : x ∈ cap T ↔ (x ≠ 0 → logSize x ≤ T) := Iff.rfl

theorem lens_subset_filled : lens T ⊆ filled T :=
  subset_insert _ _

theorem filled_subset_cap : filled T ⊆ cap T :=
  fun _ hx hx0 => (mem_filled.mp hx hx0).le

theorem lens_subset_cap : lens T ⊆ cap T :=
  lens_subset_filled.trans filled_subset_cap

theorem cap_subset_filled (h : S < T) : cap S ⊆ filled T :=
  fun _ hx => mem_filled.mpr fun hx0 => (hx hx0).trans_lt h

theorem lens_subset_X : lens T ⊆ X := fun _ hx => hx.1

theorem lens_mono (h : S ≤ T) : lens S ⊆ lens T :=
  fun _ hx => ⟨hx.1, hx.2.trans_le h⟩

theorem filled_mono (h : S ≤ T) : filled S ⊆ filled T :=
  insert_subset_insert (lens_mono h)

theorem cap_mono (h : S ≤ T) : cap S ⊆ cap T :=
  fun _ hx hx0 => (hx hx0).trans h

@[simp] theorem zero_mem_filled : 0 ∈ filled T := mem_insert _ _

@[simp] theorem zero_mem_cap : 0 ∈ cap T := filled_subset_cap zero_mem_filled

theorem side_or (x : V 4) : side false x ∨ side true x := le_total _ _

theorem exists_side (x : V 4) : ∃ b, side b x :=
  (side_or x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)

theorem isClosed_side (b : Bool) : IsClosed {x | side b x} := by
  cases b
  · exact isClosed_le (continuous_apply 0) continuous_const
  · exact isClosed_le continuous_const (continuous_apply 0)

/-! ## Log size -/

variable {b : Bool}

theorem side.dy (h : side b x) (k : ℤ) : side b (dy k x) := by
  cases b
  · exact mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2 : ℝ) ^ k by positivity) h
  · exact mul_nonneg (show 0 ≤ (2 : ℝ) ^ k by positivity) h

variable {u : V 4}

theorem side_iff : side b x ↔ turn b x 0 ≤ 0 := by
  cases b <;> simp [side, turn_time]

theorem side_into : side b (into b u) ↔ rad (sp u) ≤ 0.125 := by
  rw [side_iff, turn_rim_time]
  exact (ofI_sign u).1

theorem side.mem_port (h : side b x) (hx : x ≠ 0) : x ∈ port b :=
  own_port hx (side_iff.mp h)

theorem side.rad_le (h : side b x) (hx : x ≠ 0) : rad (sp (outof b x)) ≤ 0.125 :=
  ((own hx).mpr (side_iff.mp h)).2

private theorem rim (hx : x ≠ 0) (hq : x 0 = 0) :
    ∃ u, rad (sp u) = 0.125 ∧ ∀ b, into b u = x := by
  have h : side false x := hq.le
  let u := outof false x
  have hi : into false u = x := into_outof (h.mem_port hx)
  have hz : ofI u 0 = 0 := show into false u 0 = 0 by rw [hi, hq]
  have he : rad (sp u) = 0.125 := le_antisymm (h.rad_le hx)
    (not_lt.mp (mt (ofI_sign _).2.mpr hz.ge.not_gt))
  exact ⟨u, he, fun b => by rw [into_rim b he, ← into_rim false he, hi]⟩

theorem logSize_eq (hx : x ≠ 0) (h : side b x) : logSize x = -(outof b x 0) := by
  cases b
  · exact ite_eq_left h
  · unfold logSize
    split
    · next h' =>
        obtain ⟨u, _, hu⟩ := rim hx (h'.antisymm h)
        have : ∀ b, outof b x = u := fun b => by rw [← hu b, outof_into]
        rw [this, this]
    · rfl

theorem logSize_into (b : Bool) (h : rad (sp u) ≤ 0.125) :
    logSize (into b u) = -u 0 := by
  rw [logSize_eq (into_ne _ _) (side_into.mpr h), outof_into]

/-- Eventually on an indicated side; to check, one can assume the limit is on that side. -/
private theorem eventually_side {ι : Type*} {l : Filter ι} {y : ι → V 4} {P : ι → Prop}
    (hy : Tendsto y l (𝓝 x)) (h : side b x → ∀ᶠ i in l, side b (y i) → P i) :
    ∀ᶠ i in l, side b (y i) → P i := by
  by_cases hx : side b x
  · exact h hx
  · filter_upwards [hy.eventually ((isClosed_side b).isOpen_compl.mem_nhds hx)]
      with i hi hh using (hi hh).elim

theorem continuousAt_logSize (hx : x ≠ 0) : ContinuousAt logSize x := by
  intro s hs
  have ev (b : Bool) : ∀ᶠ y in 𝓝 x, side b y → logSize y ∈ s := by
    refine eventually_side tendsto_id fun h => ?_
    rw [logSize_eq hx h] at hs
    have : ContinuousAt (fun y => -(outof b y 0)) x :=
      (continuousAt_pi.mp (contDiffAt_outof (h.mem_port hx)).continuousAt 0).neg
    filter_upwards [this hs, isOpen_X.mem_nhds hx] with y hy hy0 hh
    rw [logSize_eq hy0 hh]; exact hy
  change ∀ᶠ y in 𝓝 x, logSize y ∈ s
  filter_upwards [ev false, ev true] with y h₁ h₂ using (side_or y).elim h₁ h₂

theorem logSize_dy (hx : x ≠ 0) (k : ℤ) : logSize (dy k x) = logSize x + shift k := by
  obtain ⟨b, h⟩ := exists_side x
  rw [logSize_eq ((dy_eq_zero k).not.mpr hx) (h.dy k), logSize_eq hx h,
    dy, ← exp_shift, outof_exp_smul (h.mem_port hx), Pi.sub_apply, tx_zero,
    neg_sub', sub_neg_eq_add]

theorem dy_mem_lens (k : ℤ) :
    dy k x ∈ lens (T + shift k) ↔ x ∈ lens T := by
  by_cases hx : x = 0
  · simp [hx, mem_lens]
  · simp [mem_lens, logSize_dy hx, hx]

theorem dy_mem_filled (k : ℤ) :
    dy k x ∈ filled (T + shift k) ↔ x ∈ filled T := by
  simp [filled, dy_mem_lens]

theorem dy_mem_cap (k : ℤ) :
    dy k x ∈ cap (T + shift k) ↔ x ∈ cap T := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [mem_cap, logSize_dy hx, hx]

/-- Bounded discrepancy from log radius, by a compact fundamental band. -/
theorem exists_bound_logSize :
    ∃ C, ∀ x : V 4, x ≠ 0 → |logSize x - ell x| ≤ C := by
  have hc : ContinuousOn (fun x => |logSize x - ell x|) (band 0 (0 + shift 1)) :=
    fun _ hx => ((continuousAt_logSize hx.1).sub
      (contDiffAt_ell (m := ∞) hx.1).continuousAt).abs.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_band _ _).bddAbove_image hc
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_dy_mem_band hx 0 Int.zero_lt_one
  have := hC (mem_image_of_mem _ hk)
  simpa only [logSize_dy hx, ell_dy hx, add_sub_add_right_eq_sub] using this

private theorem rad_on_cap {C : ℝ} (hC : ∀ x, x ≠ 0 → |logSize x - ell x| ≤ C)
    (hx : x ∈ cap T) : rad x ≤ Real.exp (T + C) := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [rad_zero]; exact (Real.exp_pos _).le
  · rw [← exp_ell h, Real.exp_le_exp]
    have : ell x - C ≤ logSize x := by
      rw [sub_le_comm, ← neg_sub]
      exact neg_le.mp (abs_le.mp (hC x h)).1
    exact sub_le_iff_le_add.mp (this.trans (hx h))

theorem isOpen_lens : IsOpen (lens T) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem (isOpen_X.mem_nhds hx.1) ((continuousAt_logSize hx.1) (gt_mem_nhds hx.2))

theorem isClosed_cap : IsClosed (cap T) := by
  have hm (x : V 4) : x ∈ (cap T)ᶜ ↔ x ≠ 0 ∧ T < logSize x := by
    simp [mem_cap]
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
  obtain ⟨hx, hT⟩ := (hm x).mp hx
  filter_upwards [isOpen_X.mem_nhds hx, continuousAt_logSize hx (lt_mem_nhds hT)]
    with y hy hy' using (hm y).mpr ⟨hy, hy'⟩

theorem isCompact_cap : IsCompact (cap T) := by
  obtain ⟨C, hC⟩ := exists_bound_logSize
  exact (isCompact_rad_le _).of_isClosed_subset isClosed_cap fun _ hx => rad_on_cap hC hx

theorem filled_mem_nhds_zero : filled T ∈ 𝓝 (0 : V 4) := by
  obtain ⟨C, hC⟩ := exists_bound_logSize
  have h : rad (0 : V 4) < Real.exp (T - C) := by rw [rad_zero]; positivity
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with x hx
  refine mem_filled.mpr fun hx0 => ?_
  have : ell x + C < T := by
    rw [← lt_sub_iff_add_lt, ← Real.exp_lt_exp, exp_ell hx0]
    exact hx
  exact lt_of_le_of_lt (sub_le_iff_le_add'.mp (abs_le.mp (hC x hx0)).2) this

theorem isOpen_filled : IsOpen (filled T) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x (rfl | hx)
  · exact filled_mem_nhds_zero
  · exact mem_of_superset (isOpen_lens.mem_nhds hx) lens_subset_filled

theorem exists_cap_subset {s : Set (V 4)} (hs : s ∈ 𝓝 0) (T : ℝ) :
    ∃ R < T, cap R ⊆ s := by
  obtain ⟨C, hC⟩ := exists_bound_logSize
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨R, hR⟩ := exists_lt (min T (Real.log ε - C))
  obtain ⟨hR, hR'⟩ := lt_min_iff.mp hR
  refine ⟨R, hR, fun x hx => hb ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_le_rad _).trans_lt ((rad_on_cap hC hx).trans_lt
    ((Real.lt_log_iff_exp_lt hε).mp (lt_sub_iff_add_lt.mp hR')))

theorem rad_rim (hx : x ≠ 0) (hq : x 0 = 0) :
    rad (sp x) = Real.exp (logSize x) * 0.125 := by
  obtain ⟨u, hr, hu⟩ := rim hx hq
  rw [← hu false, logSize_into false hr.le, into_rim false hr, sp_tx, rad_smul,
    hr, abs_of_pos (Real.exp_pos _)]

theorem rim_mem_cap (hq : x 0 = 0) :
    x ∈ cap T ↔ rad (sp x) ≤ Real.exp T * 0.125 := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [sp_zero, rad_zero]
    exact iff_of_true zero_mem_cap (by positivity)
  · rw [rad_rim h hq, mul_le_mul_iff_left₀ (by norm_num : (0 : ℝ) < 0.125), Real.exp_le_exp]
    exact (imp_iff_right h)

/-! ## Tempered points -/

variable {g g' : Fabric} {k : ℤ}

theorem ori_face_congr (he : g (into b u) = g' (into b u)) :
    ori .i (PRS.face b g) u = ori .i (PRS.face b g') u := by
  have hm : met g (into b u) = met g' (into b u) := congrArg EAlg.mat he
  cases b
  · rw [ori_false, ori_false, hm]
  · rw [ori_true, ori_true, hm]

theorem Tempered.congr (h : Tempered g x) (he : g x = g' x) : Tempered g' x := by
  rintro b u rfl hu
  rw [← ori_face_congr he]
  exact h b u rfl hu

theorem Tempered.dy_pull (h : Tempered g (dy k x)) : Tempered (g ∘ dy k) x := by
  rintro b u rfl hu
  let v := u + tx (Ch.i.sgn * shift k) 0
  have hv : into b v = dy k (into b u) := by simp [v, into_shift, dy]
  have hs : sp v = sp u := by rw [sp_add, sp_tx, add_zero]
  have hf : PRS.face b (g ∘ dy k) = fun p => PRS.face b g (dy k p) :=
    funext fun p => (face_smul_coord b g (show 0 < (2 : ℝ) ^ k by positivity) p).symm
  rw [hf, ori_recenter, ← hs]
  exact h b v hv (hs.symm ▸ hu)

/-- No nonzero hypothesis needed. -/
theorem tempered_dy_iff :
    Tempered (g ∘ dy k) x ↔ Tempered g (dy k x) := by
  refine ⟨fun h => ?_, Tempered.dy_pull⟩
  have h' : Tempered (g ∘ dy k) (dy (-k) (dy k x)) := by rwa [dy_neg_dy]
  exact h'.dy_pull.congr (by simp)

variable {ι : Type*} {l : Filter ι} {y : ι → V 4} {f : ι → Fabric}

private def Test (b : Bool) (g : Fabric) (u : V 4) : Prop :=
  (ori .i (PRS.face b g) u).temporal (Pi.single 0 1) ∧
  (0.112 ≤ rad (sp u) → (ori .i (PRS.face b g) u).temporal (tx 0 (sp u)))

private theorem evTest (h : Test b g u) (hs : Sliced (met g (into b u)))
    (hy : Tendsto y l (𝓝 u)) (hf : TendsCAt 0 l f g (into b u)) :
    ∀ᶠ i in l, Test b (f i) (y i) := by
  have ho : Tendsto (fun i => ori .i (PRS.face b (f i)) (y i)) l
      (𝓝 (ori .i (PRS.face b g) u)) := by
    refine tendsto_ori ((sliced_face _ _ (place_ne .i u)).mpr hs) ?_ hy
    exact (tendsCAt_face (by simp) (place_ne .i u) hf).tendsto_apply
      (((contDiff_place .i).continuous.tendsto u).comp hy)
  refine (ho.eventually_temporal tendsto_const_nhds h.1).and ?_
  rcases le_or_gt 0.112 (rad (sp u)) with hr | hr
  · have hc : Continuous (fun x : V 4 => tx 0 (sp x)) :=
      (txCLE 3).continuous.comp (continuous_const.prodMk (spCLM 3).continuous)
    exact (ho.eventually_temporal ((hc.tendsto u).comp hy) (h.2 hr)).mono fun _ hi _ => hi
  · exact ((((continuous_rad.comp (spCLM 3).continuous).tendsto u).comp hy).eventually
      (gt_mem_nhds hr)).mono fun _ hi hle => (not_lt_of_ge hle hi).elim

private theorem evTemp (h : Tempered g x) (hx : x ≠ 0) (hs : Sliced (met g x))
    (hy : Tendsto y l (𝓝 x)) (hf : TendsCAt 0 l f g x) :
    ∀ᶠ i in l, Tempered (f i) (y i) := by
  have ev (b : Bool) : ∀ᶠ i in l, side b (y i) → Test b (f i) (outof b (y i)) := by
    refine eventually_side hy fun hb => ?_
    have hp := hb.mem_port hx
    have he := into_outof hp
    have ht : Test b g (outof b x) := h b _ he (hb.rad_le hx)
    exact (evTest ht (by rwa [he]) ((contDiffAt_outof hp).continuousAt.tendsto.comp hy)
      (by rwa [he])).mono fun _ hi _ => hi
  filter_upwards [eventually_all.mpr ev] with i hi b u hu hr
  have := hi b
  rw [← hu, outof_into] at this
  exact this (side_into.mpr hr)

/-- Strict tests on the closed sides give an open condition, also at the rim. -/
theorem Tempered.eventually (h : Tempered g x) (hx : x ≠ 0) (hs : Sliced (met g x))
    (hy : Tendsto y l (𝓝 x)) (hf : Tendsto (fun i => f i (y i)) l (𝓝 (g x))) :
    ∀ᶠ i in l, Tempered (f i) (y i) :=
  (evTemp (g := fun _ => g x) (f := fun i _ => f i (y i))
    (h.congr rfl) hx hs hy (tendsCAt_const hf)).mono fun i hi => hi.congr (g' := f i) rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect
