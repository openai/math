module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Disk


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
open Ad.RS Set Metric Filter Topology

/-! ## Exteriors with varying hole radii -/

section Geom

variable {X : Type} [TopologicalSpace X] [Surface X] {ι : Type}

variable {r s : ℝ} (H : Config X ι) {x : X} {z : ℂ}

/-- Exterior omitting edges too. -/
def clear (r : ℝ) : Set X :=
  {x | ∀ i, x ∉ (H.hole i).map '' closedBall 0 r}

lemma clear_open [T2Space X] [Finite ι] (hr : r ≤ 1) : IsOpen (clear H r) := by
  unfold clear
  rw [_root_.Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  exact ((isCompact_closedBall ..).image_of_continuousOn <|
    (H.hole i).map.continuousOn.mono ((closedBall_subset_closedBall hr).trans
      (H.hole i).domain)).isClosed.isOpen_compl

lemma clear_anti (h : s ≤ r) : clear H r ⊆ clear H s :=
  fun _ hx i hi ↦ hx i (image_mono (closedBall_subset_closedBall h) hi)

lemma exterior_clear (h : s < r) : exterior H r ⊆ clear H s :=
  fun _ hx i hi ↦ hx i (image_mono (closedBall_subset_ball h) hi)

lemma clear_exterior : clear H r ⊆ exterior H r :=
  fun _ hx i hi ↦ hx i (image_mono ball_subset_closedBall hi)

lemma exterior_anti (h : s ≤ r) : exterior H r ⊆ exterior H s :=
  fun _ hx i hi ↦ hx i (image_mono (ball_subset_ball h) hi)

lemma exterior_one : exterior H 1 = H.outside :=
  Set.ext fun _ ↦ H.mem_outside.symm

lemma outside_clear (h : s < 1) : H.outside ⊆ clear H s := by
  rw [← exterior_one]
  exact exterior_clear H h

lemma outside_exterior (h : s ≤ 1) : H.outside ⊆ exterior H s := by
  rw [← exterior_one]
  exact exterior_anti H h

lemma chart_hol (i : ι) (hz : ‖z‖ ≤ 1) : HolAt (H.hole i).map z :=
  (H.hole i).map.holAt ((H.hole i).domain (mem_closedBall_zero_iff.mpr hz))

lemma clear_chart (i : ι) (hz : ‖z‖ ≤ 1) (hz' : r < ‖z‖) :
    (H.hole i).map z ∈ clear H r := by
  rintro j ⟨w,hw,e⟩
  have hw' := closedBall_subset_closedBall (hz'.le.trans hz) hw
  by_cases h : i = j
  · subst j
    obtain rfl := (H.hole i).map.injOn ((H.hole i).domain hw')
      ((H.hole i).domain (mem_closedBall_zero_iff.mpr hz)) e
    exact hz'.not_ge (mem_closedBall_zero_iff.mp hw)
  · exact H.room_one.ne_other le_rfl hz h ⟨w,hw',e⟩

lemma exterior_cases (hx : x ∈ exterior H r) : x ∈ H.outside ∨
    ∃ (i : ι) (z : ℂ), r ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ x = (H.hole i).map z := by
  rw [H.mem_outside, or_iff_not_imp_left]
  push Not
  rintro ⟨i,z,hz,rfl⟩
  exact ⟨i,z,le_of_not_gt fun h ↦ hx i ⟨z,mem_ball_zero_iff.mpr h,rfl⟩,
    (mem_ball_zero_iff.mp hz).le,rfl⟩

lemma exterior_punctured (hr : 0 < r) : exterior H r ⊆ punctured H := by
  rintro x hx i rfl
  exact hx i ⟨0,mem_ball_self hr,rfl⟩

lemma outside_punctured : H.outside ⊆ punctured H := by
  rw [← exterior_one]
  exact exterior_punctured H one_pos

lemma punctured_chart (i : ι) (hz : ‖z‖ ≤ 1) (hz' : z ≠ 0) :
    (H.hole i).map z ∈ punctured H := by
  obtain ⟨r,hr,h⟩ := exists_between (norm_pos_iff.mpr hz')
  exact exterior_punctured H hr (clear_exterior H (clear_chart H i hz h))

lemma exists_clear (hx : x ∈ punctured H) : ∃ r, 0 < r ∧ r ≤ 1 ∧ x ∈ clear H r := by
  by_cases h : x ∈ H.outside
  · exact ⟨1/2, by norm_num, by norm_num, outside_clear H (by norm_num) h⟩
  rw [H.mem_outside] at h
  push Not at h
  obtain ⟨i,z,hz,rfl⟩ := h
  have hz := (mem_ball_zero_iff.mp hz).le
  have hz' : z ≠ 0 := by rintro rfl; exact hx i rfl
  obtain ⟨r,hr,h⟩ := exists_between (norm_pos_iff.mpr hz')
  exact ⟨r,hr,h.le.trans hz,clear_chart H i hz h⟩

lemma outside_max [T2Space X] [CompactSpace X] [ConnectedSpace X] [Finite ι] [Nonempty ι]
    {f : X → ℝ} (hf : SubOn f H.outside) :
    ∃ i, ∃ x ∈ (H.hole i).edge, ∀ y ∈ H.outside, f y ≤ f x := by
  have hs := H.closed_outside.frontier_subset
  have hn : (frontier H.outside).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [H.frontier_outside]
    exact ⟨_, mem_iUnion.mpr ⟨i,(H.hole i).ring_zero 0⟩⟩
  obtain ⟨x,hx,hmax⟩ := isClosed_frontier.isCompact.exists_isMaxOn hn (hf.continuousOn.mono hs)
  rw [H.frontier_outside] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ⟨i,x,hi,(hf.mono interior_subset).le_of_frontier hf.continuousOn H.compact_outside
    H.outside_ne_univ fun _ hy ↦ hmax hy⟩

/-! ### Shrinking -/

def zoom (hr : 0 < r) (i : ι) : Chart X :=
  (Patch.affine 0 r (by exact_mod_cast hr.ne')).trans (H.hole i).map

lemma zoom_apply (hr : 0 < r) (i : ι) (z : ℂ) :
    zoom H hr i z = (H.hole i).map (r * z) := by simp [zoom]

open scoped Pointwise in
lemma zoom_image (hr : 0 < r) (i : ι) (s : Set ℂ) :
    zoom H hr i '' s = (H.hole i).map '' (r • s) := by
  rw [show ⇑(zoom H hr i) = (H.hole i).map ∘ (r • ·) from funext (zoom_apply H hr i),
    image_comp]
  rfl

lemma zoom_closedBall (hr : 0 < r) (i : ι) (s : ℝ) :
    zoom H hr i '' closedBall 0 s = (H.hole i).map '' closedBall 0 (r*s) := by
  rw [zoom_image, smul_closedBall' hr.ne', smul_zero, Real.norm_of_nonneg hr.le]

lemma zoom_source (hr : 0 < r) (i : ι) (hs : r*s ≤ 1) :
    closedBall 0 s ⊆ (zoom H hr i).source := by
  intro z hz
  have h : (r : ℂ) * z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr.le).trans hs
  simpa [zoom] using (H.hole i).domain h

lemma zoom_disjoint (hr : 0 < r) (hs : r*s ≤ 1) {i j : ι} (h : i ≠ j) :
    Disjoint (zoom H hr i '' closedBall 0 s) (zoom H hr j '' closedBall 0 s) := by
  rw [zoom_closedBall, zoom_closedBall]
  exact (H.room_one.mono hs).disjoint h

def shrink (hr : 0 < r) (hr' : r ≤ 1) : Config X ι where
  hole i := ⟨zoom H hr i, zoom_source H hr i (by simpa)⟩
  disjoint _ _ h := zoom_disjoint H hr (s := 1) (by simpa) h

variable (hr : 0 < r) (hr' : r ≤ 1)

lemma shrink_room (hs : r*s ≤ 1) : (shrink H hr hr').Room s :=
  ⟨fun i ↦ zoom_source H hr i hs, fun _ _ ↦ zoom_disjoint H hr hs⟩

lemma shrink_map (i : ι) : ((shrink H hr hr').hole i).map = zoom H hr i := rfl

lemma shrink_free : (shrink H hr hr').free = clear H r := by
  ext x
  simp only [Config.mem_free, Hole.disk, shrink_map, zoom_closedBall, mul_one]
  rfl

lemma shrink_outside : (shrink H hr hr').outside = exterior H r := by
  ext x
  simp only [Config.mem_outside, Hole.inside, shrink_map, zoom_image, _root_.smul_ball hr.ne',
    smul_zero, mul_one, Real.norm_of_nonneg hr.le]
  rfl

lemma shrink_edge (i : ι) :
    ((shrink H hr hr').hole i).edge = (H.hole i).map '' sphere 0 r := by
  rw [Hole.edge, shrink_map, zoom_image, smul_sphere' hr.ne', smul_zero, mul_one,
    Real.norm_of_nonneg hr.le]

include hr hr' in
lemma exterior_max [T2Space X] [CompactSpace X] [ConnectedSpace X] [Finite ι] [Nonempty ι]
    {f : X → ℝ} (hf : SubOn f (exterior H r)) :
    ∃ (i : ι) (z : ℂ), ‖z‖ = r ∧ ∀ y ∈ exterior H r, f y ≤ f ((H.hole i).map z) := by
  rw [← shrink_outside H hr hr'] at hf ⊢
  obtain ⟨i,x,hx,hmax⟩ := outside_max _ hf
  rw [shrink_edge] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨i,z,by simpa using hz,hmax⟩

end Geom

/-! ## Annular comparison and removal -/

section Annulus

/-- Maximum principle on an annulus. -/
lemma annulus_max (r : ℝ) {u : ℂ → ℝ} {M : ℝ}
    (hc : ContinuousOn u {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hs : ∀ z, r < ‖z‖ → ‖z‖ < 1 → SubAt u z)
    (ho : ∀ z, ‖z‖ = 1 → u z ≤ M) (hi : ∀ z, ‖z‖ = r → u z ≤ M)
    {z} (hr : 0 < r) (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ 1) :
    u z ≤ M := by
  let S : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have se : S = (ball 0 r)ᶜ ∩ closedBall 0 1 := by ext; simp [S]
  have sk : IsCompact S := by
    rw [se]
    exact (isCompact_closedBall ..).inter_left isOpen_ball.isClosed_compl
  have si : interior S = {z | r < ‖z‖ ∧ ‖z‖ < 1} := by
    rw [se, interior_inter, interior_compl, closure_ball _ hr.ne',
      interior_closedBall _ one_ne_zero]
    ext; simp
  have hu : SubOn u (interior S) := by
    rw [si]
    exact fun _ h ↦ hs _ h.1 h.2
  refine hu.le_of_frontier hc sk sk.ne_univ ?_ z ⟨hz,hz'⟩
  rw [frontier, sk.isClosed.closure_eq, si]
  rintro w ⟨⟨h₁,h₂⟩,h₃⟩
  rcases h₁.eq_or_lt with h | h
  · exact hi w h.symm
  · exact ho w (h₂.eq_or_lt.resolve_right fun h' ↦ h₃ ⟨h,h'⟩)

lemma coefficient_log (c : ℝ) {z : ℂ} (hz : 0 < ‖z‖) :
    HarmAt (fun z : ℂ ↦ c * Real.log ‖z‖) z :=
  (harmAt_log_norm (norm_pos_iff.mp hz)).smul c

lemma annulus_log {r : ℝ} (hr : 0 < r) (c : ℝ) {u : ℂ → ℝ} {M : ℝ}
    (hc : ContinuousOn u {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hs : ∀ z, r < ‖z‖ → ‖z‖ < 1 → SubAt u z)
    (ho : ∀ z, ‖z‖ = 1 → u z ≤ M)
    (hi : ∀ z, ‖z‖ = r → u z - c * Real.log r ≤ M)
    {z} (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ 1) :
    u z - c * Real.log ‖z‖ ≤ M := by
  refine annulus_max r (u:=fun z ↦ u z - c * Real.log ‖z‖) (hc.sub ?_) ?_ ?_ ?_ hr hz hz'
  · exact fun _ h ↦ (coefficient_log c (hr.trans_le h.1)).continuousAt.continuousWithinAt
  · exact fun _ h h' ↦ (hs _ h h').fun_sub (coefficient_log c (hr.trans h))
  · intro z h; simpa [h] using ho z h
  · intro z h; simpa [h] using hi z h

lemma punctured_max {u : ℂ → ℝ} {M : ℝ}
    (hc : ContinuousOn u {z | 0 < ‖z‖ ∧ ‖z‖ ≤ 1})
    (hs : ∀ z, 0 < ‖z‖ → ‖z‖ < 1 → SubAt u z)
    (ho : ∀ z, ‖z‖ = 1 → u z ≤ 0)
    (hb : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 1 → u z ≤ M)
    {z} (hz : 0 < ‖z‖) (hz' : ‖z‖ ≤ 1) :
    u z ≤ 0 := by
  have h : Tendsto (fun t ↦ -M / t * Real.log ‖z‖) atTop (𝓝 0) := by
    have h : Tendsto (fun t ↦ -M / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using h.mul_const (Real.log ‖z‖)
  refine ge_of_tendsto h ?_
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hz),
    eventually_gt_atTop (0 : ℝ)] with t ht ht'
  have hr := Real.exp_pos (-t)
  refine sub_nonpos.mp <| annulus_log hr _ (hc.mono ?_)
    (fun _ h ↦ hs _ (hr.trans h)) ho ?_ ht hz'
  · exact fun _ h ↦ ⟨hr.trans_le h.1,h.2⟩
  · intro w hw
    rw [Real.log_exp, mul_neg, div_mul_cancel₀ _ ht'.ne', neg_neg]
    exact sub_nonpos.mpr (hb w (hw ▸ hr) (hw ▸ ht.trans hz'))

private lemma punctured_zero {u : ℂ → ℝ} {M : ℝ}
    (hc : ContinuousOn u {z | 0 < ‖z‖ ∧ ‖z‖ ≤ 1})
    (hs : ∀ z, 0 < ‖z‖ → ‖z‖ < 1 → HarmAt u z)
    (ho : ∀ z, ‖z‖ = 1 → u z = 0)
    (hb : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 1 → |u z| ≤ M)
    {z} (hz : 0 < ‖z‖) (hz' : ‖z‖ ≤ 1) :
    u z = 0 :=
  (punctured_max hc (fun _ h h' ↦ (hs _ h h').1) (fun _ h ↦ (ho _ h).le)
    (fun _ h h' ↦ le_of_abs_le (hb _ h h')) hz hz').antisymm <|
  neg_nonpos.mp <| punctured_max (u := -u) hc.neg (fun _ h h' ↦ (hs _ h h').2)
    (fun _ h ↦ neg_nonpos.mpr (ho _ h).ge)
    (fun _ h h' ↦ neg_le.mp (abs_le.mp (hb _ h h')).1) hz hz'

lemma disk_abs {u : ℂ → ℝ} {M : ℝ}
    (hc : ContinuousOn u (closedBall 0 1)) (hs : HarmOn u (ball 0 1))
    (ho : ∀ z ∈ sphere 0 1, |u z| ≤ M) {z} (hz : z ∈ closedBall 0 1) : |u z| ≤ M := by
  have hp := hs.subOn.disk_max hc (fun _ h ↦ le_of_abs_le (ho _ h)) z hz
  have hn := hs.neg.subOn.disk_max hc.neg (fun _ h ↦ neg_le.mp (abs_le.mp (ho _ h)).1) z hz
  exact abs_le.mpr ⟨neg_le.mp hn,hp⟩

/-- Bounded harmonic singularities are removable. -/
lemma removal {u : ℂ → ℝ} {M : ℝ}
    (hs : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 1 → HarmAt u z)
    (hb : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 1 → |u z| ≤ M) :
    ∃ v, HarmOn v (closedBall 0 1) ∧
      (∀ z, z ≠ 0 → v z = u z) ∧ ∀ z, ‖z‖ ≤ 1 → |v z| ≤ M := by
  have he : ContinuousOn u (sphere 0 1) := by
    intro z hz
    have hz : ‖z‖ = 1 := by simpa using hz
    exact (hs z (hz ▸ one_pos) hz.le).continuousAt.continuousWithinAt
  let w := fun z ↦ (Poisson.extend 0 1 u z).re
  have wc : ContinuousOn w (closedBall 0 1) := Poisson.continuousOn_real he
  have wh : HarmOn w (ball 0 1) := Poisson.harmonic he
  have wb : ∀ z, ‖z‖ ≤ 1 → |w z| ≤ M := by
    intro z hz
    refine disk_abs wc wh ?_ (mem_closedBall_zero_iff.mpr hz)
    intro y hy
    rw [show w y = u y from Poisson.edge u hy]
    have hy : ‖y‖ = 1 := by simpa using hy
    exact hb y (hy ▸ one_pos) hy.le
  have eq : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 1 → w z = u z := by
    intro z hz hz'
    refine sub_eq_zero.mp <| punctured_zero (u:=w-u) (M:=M+M) ?_ ?_ ?_ ?_ hz hz'
    · exact (wc.mono (fun _ h ↦ mem_closedBall_zero_iff.mpr h.2)).sub
        (fun _ h ↦ (hs _ h.1 h.2).continuousAt.continuousWithinAt)
    · exact fun _ h h' ↦ (wh _ (mem_ball_zero_iff.mpr h')).sub (hs _ h h'.le)
    · exact fun _ h ↦ sub_eq_zero.mpr <| Poisson.edge u (by simpa)
    · exact fun _ h h' ↦ (abs_sub _ _).trans (add_le_add (wb _ h') (hb _ h h'))
  classical
  let v z := if z = 0 then w z else u z
  have ev (z) (hz : ‖z‖ ≤ 1) : w z = v z := by
    unfold v
    split
    · rfl
    · exact eq z (norm_pos_iff.mpr ‹_›) hz
  refine ⟨v,?_,fun _ h ↦ _root_.ite_eq_right h,fun _ h ↦ ev _ h ▸ wb _ h⟩
  intro z hz
  by_cases h : z = 0
  · subst z
    apply (wh _ (by simp)).congr
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos]
    exact fun y hy ↦ ev y (by simpa using hy)
  · apply (hs z (norm_pos_iff.mpr h) (by simpa using hz)).congr
    filter_upwards [eventually_ne_nhds h] with y hy using (_root_.ite_eq_right hy).symm

end Annulus

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
