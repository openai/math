module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleWindows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof.GentlePeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonShift

/-!
# Basins and windows

Here we use the Wedge estimates from `Geometry.Horizon`.

* Finishes off `BasinAPI`.
* In weak comparisons, a model ray in the label basin persists
  (rays with near starts approach, including convergence at late
  times), by uniform wedge in corrected coordinates. The same
  estimate gives persistence of trapping uniqueness.
* `View` and `Start` for windows and starting phases in our weak
  and strong comparison arguments.
* `run` for a ray entering in raw and exiting in corrected normalized
  coordinates. Along these approaching rays: local flow in corrected
  coordinates, propagation of variations through finite times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open Bichar _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {g : Hy Met} {c : Hy Corr} {h : Hy Sheet} {τ s t : Hy ℝ}
    {h₀ : Sheet} {g₀ : Met} {U : Set (V 4)}
    {s₀ t₀ : ℝ} {e₀ : Phase} {e : Hy Phase} {R r σ : ℝ}

/-! ## Conventions for recentered convergence -/

/-- The time s is near s₀ in a window centered at τ. -/
def NearTime (τ : Hy ℝ) (s₀ : ℝ) (s : Hy ℝ) : Prop :=
  Near (𝓝 s₀) (s - τ)

lemma NearTime.near (hs : NearTime τ s₀ s) :
    Near (𝓝 s₀) (s - τ) := hs

lemma NearTime.center (τ : Hy ℝ) : NearTime τ 0 τ := by
  unfold NearTime
  simpa using Near.const (0 : ℝ)

lemma NearTime.zero (hs : Near (𝓝 s₀) s) : NearTime 0 s₀ s := by
  simpa [NearTime] using hs

lemma NearTime.offset (hs : NearTime τ s₀ s) (u : ℝ) : NearTime τ (s₀+u) (s+u) :=
  (hs.near.add (.const u)).congr (.of_forall (by intro i; ring))

lemma NearTime.global (τ : Hy ℝ) (t₀ : ℝ) : NearTime τ t₀ (t₀+τ) := by
  unfold NearTime
  simpa using Near.const t₀

lemma NearTime.before (hs : NearTime τ s₀ s) (ht : NearTime τ t₀ t) (hlt : s₀ < t₀) :
    Ev (s < t) := (hs.near.ev_lt ht.near hlt).mono fun h => sub_lt_sub_iff_right _ |>.mp h

lemma NearTime.le (hs : NearTime τ s₀ s) (ht : NearTime τ t₀ t) (h : Ev (s ≤ t)) :
    s₀ ≤ t₀ := hs.near.le ht.near (h.mono fun h => sub_le_sub h le_rfl)

lemma NearTime.add (hs : NearTime τ s₀ s) {u : ℝ} (ht : Near (𝓝 u) (t-s)) :
    NearTime τ (s₀+u) t :=
  (hs.near.add ht).congr (.of_forall (by intro; ring))

lemma NearTime.late (hs : NearTime τ s₀ s) : Late s t ↔ Near atBot (t - τ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : Near atBot ((s - τ) + -(s - t)) :=
      hs.near.tendsto.add_atBot (tendsto_neg_atTop_atBot.comp (show Near atTop (s - t) from h))
    exact h'.congr (.of_forall (by intro; ring))
  · have h' : Near atTop ((s - τ) + -(t - τ)) :=
      hs.near.tendsto.add_atTop (tendsto_neg_atBot_atTop.comp h.tendsto)
    exact h'.congr (.of_forall (by intro; ring))

lemma near_dir (he : Near (𝓝 e₀) e) (hne : e₀.1 ≠ 0) :
    Near (𝓝 (dir e₀)) (dir e) :=
  he.map_nhds (diff_dir hne).continuousAt

lemma near_tx (hs : Near (𝓝 s₀) s) {x₀ : V 3} {x : Hy (V 3)} (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (tx s₀ x₀)) (tx s x) :=
  (hs.prodMk hx).map_nhds (txCLE 3).continuous.continuousAt

section
variable {k : ℕ∞ω} {x₀ : V 3} {x : Hy (V 3)}
  (hh : Tracks k h τ h₀) (hs : NearTime τ s₀ s)
include hh hs

lemma near_state (h₀x : rad x₀ = 1) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (h₀.state (s₀, x₀))) (h.state (s, x)) := by
  simpa only [sub_add_cancel] using hh.near h₀x hs.near hx

lemma near_phase (h₀x : rad x₀ = 1) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (h₀.phase s₀ x₀)) (h.phase s x) := by
  simpa only [sub_add_cancel] using (hh.phase s₀ h₀x).uf_near (hs.near.prodMk hx)

lemma tends_defect (hne : e₀.1 ≠ 0) :
    TendsCAt k uf (fun _ => h.defect s) (h₀.defect s₀) e₀ := by
  have ha : TendsCAt k uf (fun _ e => h.state (s, dir e)) (fun e => h₀.state (s₀, dir e)) e₀ := by
    have hpair := (tendsCAt_const hs.near.tendsto).prodMk
      (cd_dir hne (k := k)).tendsCAt
    simpa only [shift_state, sub_add_cancel] using hpair.andThen (hh _ (rad_dir e₀))
  exact (cd_toState hne).tendsCAt.sub ha

lemma near_defect (hne : e₀.1 ≠ 0) (he : Near (𝓝 e₀) e) :
    Near (𝓝 (h₀.defect s₀ e₀)) (h.defect s e) :=
  (tends_defect hh hs hne).uf_near he

lemma on_limit (hv : h₀.Valid g₀) (hd : Near (𝓝 0) (h.defect s e)) :
    ∃ e₀, On h₀ g₀ s₀ e₀ ∧ Near (𝓝 e₀) e := by
  obtain ⟨x₀, hx, hn⟩ := near_angle (x := dir e) (.of_forall (rad_dir _))
  have hz : Near (𝓝 (h₀.state (s₀, x₀))) (toState e) :=
    (near_sub_zero (near_state hh hs hx hn)).mp hd
  refine ⟨_, on_phase hv s₀ x₀, ?_⟩
  exact ((hn.prodMk hz).map_nhds (cd_toPhase (k := 0) hx _).continuousAt).congr
    (.of_forall (recoverPhase _))

omit hh hs in
lemma gap_tx (h : Sheet) (s : ℝ) (x : V 3) :
    h.gap (tx s x) = rad x - h.r s (angle x) :=
  gap_defect h s (x, 0) |>.trans rfl

omit hh hs in
lemma gap_zero_pos (hv : h₀.Valid g₀) (s : ℝ) : h₀.gap (tx s 0) < 0 := by
  rw [gap_tx, rad_zero]
  exact sub_neg.mpr (hv.pos ..)

lemma near_gap (hne : x₀ ≠ 0) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (h₀.gap (tx s₀ x₀))) (h.gap (tx s x)) := by
  simp only [gap_tx]
  have ha := hx.map_nhds (contDiffAt_angle (k := 0) hne).continuousAt
  exact (hx.map_nhds continuous_rad.continuousAt).sub (near_state hh hs (rad_angle x₀) ha).fst

lemma pass_gap (hv : h₀.Valid g₀) (hx : Near (𝓝 x₀) x) :
    (h₀.gap (tx s₀ x₀) < 0 → Ev (h.gap (tx s x) < 0)) ∧
    (0 < h₀.gap (tx s₀ x₀) → Ev (0 < h.gap (tx s x))) := by
  by_cases hz : x₀ = 0
  · subst x₀
    refine ⟨fun _ => ?_, fun hp => (not_lt_of_ge (gap_zero_pos hv s₀).le hp).elim⟩
    obtain ⟨y, hy, hn⟩ := near_angle (x := angle x) (.of_forall (rad_angle _))
    simp only [gap_tx, sub_neg]
    exact (hx.map_nhds continuous_rad.continuousAt).ev_lt (near_state hh hs hy hn).fst
      ((rad_zero).trans_lt (hv.pos ..))
  have hg := near_gap hh hs hz hx
  exact ⟨hg.ev_lt (.const 0), hg.ev_pos⟩

end

/-! ## Basin assembly -/

section
variable {h : Sheet} {g : Met} {P : ℝ}

lemma tracks_self (hv : h.Valid g) :
    Tracks 1 h 0 h := by
  unfold Tracks
  simp only [shift_zero]
  exact fun _ hx => (hv.raw.reg_one _ hx).tendsCAt

lemma short [RayAPI] (hv : h.Valid g) (hp : h.Periodic g P)
    (T ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ s e, ‖h.defect s (normed e)‖ ≤ δ →
      ∀ t, |t-s| ≤ T → ‖h.defect t (pRay g s e t)‖ ≤ ε := by
  refine (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and ?_ |>.exists
  refine eventually_iff_near.mpr fun δ hδ =>
    ev_forall.mpr fun s => ev_forall.mpr fun e => ev_imp.mpr fun hd =>
    ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have hn : Near (𝓝 0) (h.defect s (normed e)) :=
    near_norm_zero.mp (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hd
      hδ.of_within.tendsto)
  obtain ⟨s₀, n, hs⟩ := recenter hp.pos s
  have hon : Near (𝓝 0) (h.defect (s+n•P) (normed e)) := by
    simpa only [defect_period hp] using hn
  obtain ⟨e₀, he₀, he⟩ := on_limit (tracks_self hv) (.zero hs) hv hon
  obtain ⟨d, hd⟩ := exists_near_of_norm_le (x := t - s) (C := T) ht
  have ht : Near (𝓝 (s₀+d)) (t+n•P) :=
    (hs.add hd).congr (.of_forall (by intro; ring))
  have hb : Near (𝓝 (pRay g s₀ e₀ (s₀+d))) (pRay g s e t) := by
    apply ((hs.prodMk (he.prodMk ht)).map_nhds
      (RayAPI.cd (he₀.lives _)).1.continuousAt).congr
    refine .of_forall ?_
    intro i
    change pRay g (s+n•P) (normed e) (t+n•P) = _
    rw [← pRay_shift, regionShift_zsmul hp.metric, pRay_normed]
  have hx := near_defect (tracks_self hv) (.zero ht) (he₀.push _).ne hb
  simp only [defect_period hp, (he₀.push _).defect] at hx
  exact (hx.norm.ev_lt (.const ε) (by simpa using hε)).mono fun h => h.le

/-- Late stability is a wedge estimate; bounded-time stability by compactness. -/
lemma attracting [RayAPI] [WedgeAPI]
    (hv : h.Valid g) (hp : h.Periodic g P)
    (hσ : σ = -1 ∨ σ = 1) (hs : h.Strict g σ 1) :
    Attracting h g σ := by
  intro ε hε
  have ha : |σ| = 1 := by rcases hσ with rfl|rfl <;> simp
  obtain ⟨T, δ, hT, hδ, hw⟩ := WedgeAPI.fixed hv hp ha hs
  obtain ⟨d, hd, hb⟩ := short hv hp T ε hε
  refine ⟨min d (min δ ε), by positivity, fun s e _ he => ?_⟩
  have hi : h.InWedge Corr.unit 1 s e δ := by
    simpa [InWedge, hv.raw.drift_unit] using (le_min_iff.mp (le_min_iff.mp he).2).1
  refine ⟨fun t ht => ⟨hw.lives hi t ht, ?_⟩, hw.attracts hi⟩
  rcases le_total (σ*(t-s)) T with hle|hle
  · apply hb _ _ (le_min_iff.mp he).1
    simpa only [abs_mul, ha, one_mul] using (abs_of_nonneg ht).trans_le hle
  · have hi : h.InWedge Corr.unit 1 s e (min δ ε) := by
      simpa [InWedge, hv.raw.drift_unit] using (le_min_iff.mp he).2
    have hc := hw.contracts ⟨by positivity, min_le_left δ ε⟩ hi t hle
    have ha : ‖h.defect t (pRay g s e t)‖ ≤ min δ ε / 2 := by
      simpa [hv.raw.drift_unit, pRay, normed_twice] using hc
    exact ha.trans (by linarith [min_le_right δ ε])

end

theorem basinAPI [RayAPI] [WedgeAPI] [QuotientAPI] [Graph.BarrierAPI]
    [Lor.PathTheory] [ReachAPI] : BasinAPI where
  gentle_strict := strict_of_gentle
  gentle_normal := gentle_normal_decay
  attract := attracting
  gap_causal hv hf := gap_barrier hv hf
  lifetime H hσ hs := lifetime H hσ (attracting H.valid H.periodic hσ hs)
  through_past H := arena_past H
  approaches := fun H _ => arena_approaches H
  escape H := escape H
  inside_radius H := inside_radius H.setting
  hit_spec H := hit H
  hit_cd H := hit_cd H
  gentle_shift := shift_gentle
  setting_shift := shift_setting
  only_shift := shift_only
  arena_shift := shift_arena
  labeling_shift := shift_labeling
  approaches_shift := shift_approaches
  project_shift := shift_project
  label_shift := shift_label
  rank_shift := shift_rank
  lens_shift := shift_lens
  vertex_shift := shift_vertex
  rail_shift := shift_rail
  incidence_shift := shift_incidence

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.GentleProof.basinAPI

/-! ## Bounded-time comparison -/

lemma near_normed (he : Near (𝓝 e₀) e) (hp : e₀.2 ≠ 0) :
    Near (𝓝 (normed e₀)) (normed e) :=
  he.map_nhds (cd_normed (n := 0) hp).continuousAt

section
variable (hw : Window g c τ g₀ h₀ U)
    (hs : NearTime τ s₀ s) (he : Near (𝓝 e₀) e)
    (ht : NearTime τ t₀ t)
include hw hs he ht

lemma near_lives (hh : Through g₀ U s₀ e₀ t₀) : Ev (Lives g s e t) := by
  have hx := (hs.near.prodMk (he.prodMk ht.near)).index_pair.ev (hw.weak.lives (s₀,e₀,t₀) hh)
  change Ev (Lives (Bichar.shift τ g) (s-τ) e (t-τ)) at hx
  simpa only [lives_shift, sub_add_cancel] using hx

lemma near_ray (hh : Through g₀ U s₀ e₀ t₀) :
    Near (𝓝 (ray g₀ s₀ e₀ t₀)) (ray g s e t) := by
  simpa only [inputs, ray_shift, sub_add_cancel] using
    (hw.weak.flow _ hh).uf_near (hs.near.prodMk (he.prodMk ht.near))

lemma near_pRay (hh : Through g₀ U s₀ e₀ t₀) :
    Near (𝓝 (pRay g₀ s₀ e₀ t₀)) (pRay g s e t) :=
  near_normed (near_ray hw hs he ht hh) hh.lives.finish.2

end

lemma pass_through (hw : ShellWindow r R h g c τ h₀ g₀)
    (hp : e₀.2 ≠ 0)
    (hs : NearTime τ s₀ s) (he : Near (𝓝 e₀) e)
    (ht : NearTime τ t₀ t)
    (ha : Ev (Through g (shell r R) s e t)) :
    Through g₀ (shell r R) s₀ e₀ t₀ := by
  obtain ⟨U, hu, hw⟩ := hw.window
  refine through_limit (g' := Bichar.shift τ g)
    (closed_shell r R) (Subset.refl _) (fun z hz => hw.weak.regular _ (hu hz))
    hw.weak.op hu ?_ hp hs.near he ht.near ?_
  · exact ha.mono fun ha => by
      rw [through_shift _ (shell_shift r R _), sub_add_cancel, sub_add_cancel]
      exact ha
  · intro u hh u' hu'
    exact near_tx hu' ((hw.weak.flow _ hh).uf_near
      (hs.near.prodMk (he.prodMk hu'))).fst

lemma rayHere_through (ha : RayHere h₀ g₀ U s₀ e₀) (ht : t₀ ≤ s₀) :
    Through g₀ U s₀ e₀ t₀ := by
  refine ⟨ha.1.lives _ ht, fun u hu => ha.2 _ ?_⟩
  simpa [max_eq_left ht] using hu.2

/-- Approaching phases eventually have position away from zero. -/
lemma approaches_ne (hv : h₀.Valid g₀) {P : ℝ} (hp : h₀.Periodic g₀ P)
    (ha : h₀.Approaches g₀ s₀ e₀) :
    ∀ᶠ u in atBot, (pRay g₀ s₀ e₀ u).1 ≠ 0 := by
  refine eventually_iff_near.mpr fun t ht => ?_
  obtain ⟨v, n, hvn⟩ := recenter hp.pos t
  obtain ⟨f, hf, hh⟩ := on_limit (tracks_self hv) (.zero hvn) hv
    (e := pRay g₀ s₀ e₀ t) (by
      simp only [defect_period hp]
      exact ha.defect.comp ht.tendsto)
  exact hh.fst.ev_ne (.const _) hf.ne

/-! ## Uniform attraction and uniqueness -/

structure Wide (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) (σ : ℝ) : Prop where
  sign : |σ| = 1
  valid : Ev (h.Valid g)
  periodic : Ev (∃ P, h.Periodic g P)
  models : ∀ τ : Hy ℝ, ∃ g₀ h₀ U P, TracksWindow g c h τ g₀ h₀ U ∧
    h₀.Periodic g₀ P ∧ h₀.Strict g₀ σ 1

lemma Wide.family (H : Wide h g c σ) : TracksWindowFamily g c h := by
  intro τ
  obtain ⟨g₀, h₀, U, _, hw, _⟩ := H.models τ
  exact ⟨_, _, _, hw⟩

lemma Wide.stick [WedgeAPI] (H : Wide h g c σ)
    (hn : ∀ t : Hy ℝ, Ev (0 ≤ σ*(s-t)) →
      Ev (Lives g s e t) ∧ Near (𝓝 0) (h.defect t (pRay g s e t))) :
    Ev (h.defect s (normed e) = 0) := by
  obtain ⟨T, ε, _, hε, hw⟩ := WedgeAPI.strict H.sign H.valid H.periodic H.models
  have hi : Ev (∀ t, 0 ≤ σ*(s-t) →
      Lives g s e t ∧ h.InWedge c 1 t (pRay g s e t) ε) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => (hn t ht).1.and ?_
    simp only [InWedge, Pi.one_apply, mul_one]
    have hh : Near (𝓝 0) (h.drift c t (pRay g s e t)) :=
      (H.family.drift_iff ..).mpr (by simpa only [pRay, normed_twice] using (hn t ht).2)
    exact hh.ev (ge_mem_nhds hε)
  filter_upwards [H.valid, hw, hi] with i hv hw hi
  rw [hw.unique hi, hv.defect_phase]

section

/-- Restarting does not change approach. -/
lemma approaches_change (ha : h₀.Approaches g₀ s₀ e₀)
    (ht : Lives g₀ s₀ e₀ t₀) :
    h₀.Approaches g₀ t₀ (pRay g₀ s₀ e₀ t₀) := by
  refine ⟨fun u hu => ht.p_iff.mpr ?_, ha.defect.congr' ?_⟩
  · rcases le_total u s₀ with h|h
    · exact ha.lives _ h
    · exact ht.sub (Icc_subset_uIcc ⟨h, hu⟩)
  · filter_upwards [eventually_le_atBot s₀] with u hu using
      congrArg _ (ht.p_comp (ha.lives _ hu)).symm

lemma approaches_normed :
    h₀.Approaches g₀ s₀ (normed e₀) ↔ h₀.Approaches g₀ s₀ e₀ := by
  constructor
  · exact fun ha => ⟨fun _ ht => lives_normed.mp (ha.lives _ ht), by simpa using ha.defect⟩
  · exact fun ha => ⟨fun _ ht => lives_normed.mpr (ha.lives _ ht), by simpa using ha.defect⟩

lemma approaches_iff (ht : Lives g₀ s₀ e₀ t₀) :
    h₀.Approaches g₀ t₀ (pRay g₀ s₀ e₀ t₀) ↔ h₀.Approaches g₀ s₀ e₀ :=
  ⟨fun ha => by simpa [ht.p_back, approaches_normed] using approaches_change ha ht.p_rev,
    fun ha => approaches_change ha ht⟩

lemma approaches_wedge {c₀ : Corr} {T ε : ℝ} (hw : Wedge g₀ c₀ h₀ (-1) 1 T ε)
    (hi : h₀.InWedge c₀ 1 s₀ e₀ ε) :
    h₀.Approaches g₀ s₀ e₀ := by
  refine ⟨fun t ht => hw.lives hi t (by rarith [ht]), Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  obtain ⟨L, hL⟩ := hw.attracts hi _ (half_pos hδ)
  filter_upwards [eventually_le_atBot (s₀-L)] with t ht
  rw [dist_zero_right]
  exact (hL t (by rarith [ht])).trans_lt (half_lt_self hδ)

lemma Wide.entry [WedgeAPI] [RayAPI] (H : Wide h g c (-1))
    (hw : TracksWindow g c h τ g₀ h₀ U) {P : ℝ} (hp : h₀.Periodic g₀ P)
    (ha : RayHere h₀ g₀ U s₀ e₀) (hs : NearTime τ s₀ s) (he : Near (𝓝 e₀) e) :
    Ev (h.Approaches g s e) ∧
    ∀ t : Hy ℝ, Late s t → Near (𝓝 0) (h.defect t (pRay g s e t)) := by
  obtain ⟨T, ε, hT, hε, hd⟩ := WedgeAPI.strict H.sign H.valid H.periodic H.models
  obtain ⟨δ, hδ, htube⟩ := H.family.tube hε
  obtain ⟨u₀, hu₀, hn, hl⟩ := ((eventually_lt_atBot s₀).and
    ((approaches_ne hw.valid hp ha.1).and
      ((tendsto_zero_iff_norm_tendsto_zero.mp ha.1.defect).eventually
        (gt_mem_nhds hδ)))).exists
  let u : Hy ℝ := u₀ + τ
  have hu : NearTime τ u₀ u := .global ..
  have hr := rayHere_through ha hu₀.le
  have alive := near_lives hw.toWindow hs he hu hr
  have hi : Ev (h.InWedge c 1 u (pRay g s e u) ε) := by
    have hb := near_defect hw.ordinary hu hn (near_pRay hw.toWindow hs he hu hr)
    filter_upwards [htube, hb.norm.ev_lt (.const δ) hl] with i htube h
    simp only [InWedge, Pi.one_apply, mul_one]
    exact htube _ _ (by simpa only [pRay, normed_twice] using h.le)
  have appr : Ev (h.Approaches g s e) := by
    filter_upwards [hd, alive, hi] with i hd alive hi
    exact (approaches_iff alive).mp (approaches_wedge hd hi)
  refine ⟨appr, fun t ht => ?_⟩
  have ht' : Near atTop (-1*(t-u)) := by
    simpa only [Late, neg_one_mul, neg_sub] using (hu.late.mpr (hs.late.mp ht) : Near atTop (u-t))
  refine (H.family.unlimited H.sign hT hε.le hd (.of_forall weightBound_one) hi ht').congr ?_
  filter_upwards [alive, appr, ht.le] with i alive ha ht
  rw [alive.p_comp (ha.lives _ ht)]

end

/-! ## Excluding additional trapped rays -/

lemma pass_exterior (hs : NearTime τ s₀ s)
    {x₀ : V 3} {x : Hy (V 3)} (hx : Near (𝓝 x₀) x)
    (hw : TracksWindow g c h τ g₀ h₀ U) (hσ : σ = -1 ∨ σ = 1)
    (he : Ev (tx s x ∈ h.exterior σ)) :
    tx s₀ x₀ ∈ h₀.exterior σ := by
  obtain ⟨hn, hp⟩ := pass_gap hw.ordinary hs hw.valid hx
  unfold exterior at *
  rcases hσ with rfl|rfl <;> simp at he ⊢
  · exact le_of_not_gt (fun hh => ev_not.mp (he.mono fun h => not_lt_of_ge h) (hn hh))
  · exact le_of_not_gt (fun hh => ev_not.mp (he.mono fun h => not_lt_of_ge h) (hp hh))

section

def sideSet (r R σ : ℝ) (small : Prop) (h : Sheet) :=
  shell r R ∩ {z | small → z ∈ h.exterior σ}

variable {small : Prop}

lemma renew (hv : Ev (h.Valid g)) (hw : ShellWindow r R h g c τ h₀ g₀) :
    ∃ U, shell r R ⊆ U ∧ TracksWindow g c h τ g₀ h₀ U := by
  obtain ⟨U, hu, hwin⟩ := hw.window
  exact ⟨U, hu, hwin, hv.mono (fun hv => hv.raw), hw.tracks⟩

lemma side_limit (hv : Ev (h.Valid g)) (hw : ShellWindow r R h g c τ h₀ g₀)
    (hσ : σ = -1 ∨ σ = 1)
    (ho : h₀.Only g₀ (sideSet r R σ small h₀))
    (hp : Ev (rad e.2 = 1))
    (hr : Ev (∀ t, Through g (sideSet r R σ small h) τ e t)) :
    Near (𝓝 0) (h.defect τ e) := by
  obtain ⟨U, hu, hwin⟩ := renew hv hw
  have hx : Ev (rad e.1 ≤ R) := by
    filter_upwards [hr] with i hr
    simpa using (hr τ).start.1.2
  obtain ⟨f, hf, he⟩ := near_unit_phase hp hx
  have hf' : f.2 ≠ 0 := rad_pos_iff.mp (hf.symm ▸ zero_lt_one)
  have hs := NearTime.center τ
  have through (b : ℝ) : Through g₀ (shell r R) 0 f b :=
    pass_through hw hf' hs he (.global _ b)
      (hr.mono fun hr => (hr _).mono (fun _ hz => hz.1))
  have hd : h₀.defect 0 (normed f) = 0 := by
    refine ho _ _ fun b => ⟨(through b).lives,
      fun u _ => ⟨(through u).finish, fun hh => ?_⟩⟩
    refine pass_exterior (.global τ u) (near_ray hwin.toWindow hs he (.global τ u)
      ((through u).mono hu)).fst hwin hσ ?_
    exact hr.mono fun hr => (hr _).finish.2 hh
  rw [normed_eq hf] at hd
  simpa only [hd] using near_defect hwin.ordinary hs (On.ne ⟨hwin.valid, hd⟩) he

lemma only_transfer [WedgeAPI] (c : Hy Corr) (hσ : σ = -1 ∨ σ = 1)
    (ht : Ev (∃ P, h.Setting g P r R))
    (hf : ∀ τ : Hy ℝ, ∃ h₀ g₀ P₀,
      ShellWindow r R h g c τ h₀ g₀ ∧
      h₀.Setting g₀ P₀ r R ∧ h₀.Strict g₀ σ 1 ∧ h₀.Only g₀ (sideSet r R σ small h₀)) :
    Ev (h.Only g (sideSet r R σ small h)) := by
  obtain ⟨P, hset⟩ := ev_exists.mp ht
  have hv := hset.mono fun h => h.valid
  have H : Wide h g c σ := by
    refine ⟨by rcases hσ with rfl|rfl <;> simp, hv,
      hset.mono (fun h => ⟨_, h.periodic⟩), fun τ => ?_⟩
    obtain ⟨h₀,g₀,P₀,hw,ha,hb,_⟩ := hf τ
    obtain ⟨U, _, hu⟩ := renew hv hw
    exact ⟨_,_,_,_,hu,ha.periodic,hb⟩
  refine ev_forall.mpr fun s => ev_forall.mpr fun e => ev_imp.mpr fun ha =>
    H.stick fun t _ => ⟨ha.mono (fun hr => (hr _).lives), ?_⟩
  obtain ⟨h₀,g₀,_,hw,_,_,ho⟩ := hf t
  refine side_limit hv hw hσ ho (ha.mono fun hr => (hr _).lives.rad_pRay) ?_
  exact ha.mono fun hr u => through_pchange (hr _) (hr _)

lemma transfer_only [WedgeAPI] (c : Hy Corr) (hσ : σ = -1 ∨ σ = 1)
    (ht : Ev (∃ P, h.Setting g P r R))
    (hf : ∀ τ : Hy ℝ, ∃ h₀ g₀ P₀,
      ShellWindow r R h g c τ h₀ g₀ ∧
      h₀.Setting g₀ P₀ r R ∧ h₀.Strict g₀ σ 1 ∧ h₀.Only g₀ (shell r R)) :
    Ev (h.Only g (shell r R)) := by
  have ha := only_transfer (small := False) c hσ ht
  simp only [sideSet, IsEmpty.forall_iff, ofPred_true, inter_univ] at ha
  exact ha hf

lemma transfer_exterior [WedgeAPI] (c : Hy Corr) (hσ : σ = -1 ∨ σ = 1)
    (ht : Ev (∃ P, h.Setting g P r R))
    (hf : ∀ τ : Hy ℝ, ∃ h₀ g₀ P₀,
      ShellWindow r R h g c τ h₀ g₀ ∧
      h₀.Setting g₀ P₀ r R ∧ h₀.Strict g₀ σ 1 ∧
      h₀.Only g₀ (shell r R ∩ h₀.exterior σ)) :
    Ev (h.Only g (shell r R ∩ h.exterior σ)) := by
  have ha := only_transfer (small := True) c hσ ht
  simp only [sideSet, true_implies, ofPred_mem_eq] at ha
  exact ha hf

end

/-! ## Moving windows -/

theorem diskAPI [Graph.BarrierAPI] [Lor.PathTheory] : DiskPastAPI where
  disk_past H _ _ hr hp _ ht := disk_past H hr hp ht
  disk_exit H _ _ hr hp ht := disk_exit H hr hp ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.GentleProof.diskAPI

lemma arena_recenter [RayAPI] (hw : ArenaWindow R h g c τ h₀ g₀)
    (ht : ∃ C : ℝ, Ev (∃ P ≤ C, h.Valid g ∧ h.Periodic g P ∧ c.shift P = c))
    (τ' : Hy ℝ) :
    ∃ a : ℝ, ArenaWindow R h g c τ' (h₀.shift a) (Bichar.shift a g₀) := by
  obtain ⟨C, ht⟩ := ht
  obtain ⟨P, hp⟩ := ev_exists.mp ht
  have hc : Ev (P ∈ Ioc 0 C) := hp.mono fun h => ⟨h.2.2.1.pos, h.1⟩
  obtain ⟨a, _, hm⟩ := exists_move hc τ τ'
  obtain ⟨U, hu, hw₁⟩ := renew (hp.mono fun h => h.2.1) hw.toShellWindow
  obtain ⟨_, _, ha⟩ := hw.arena
  have hw₂ := hw₁.move hm (hp.mono fun h => h.2.2)
  exact ⟨a, {
    window := ⟨shiftRegion a U, fun z hz => @hu (z + tx a 0) ((shell_shift ..).mp hz), hw₂.toWindow⟩
    tracks := hw₂.tracks
    arena := ⟨_, _, shift_arena ha a⟩
  }⟩

lemma low [RayAPI] (hw : LabelWindow h g c τ h₀ g₀ U)
    (ht : ∃ B : ℝ, Ev (∃ P ≤ B, ∃ ξ, h.Labeling g P ξ ∧ c.shift P = c)) :
    Low h g c := by
  obtain ⟨B, hb⟩ := ht
  obtain ⟨P, hp⟩ := ev_exists.mp hb
  refine ⟨hp.mono (fun h => ⟨_, h.2⟩), fun τ' => ?_⟩
  obtain ⟨hpb, hp⟩ := ev_and.mp hp
  obtain ⟨_, hp⟩ := ev_exists.mp hp
  have hc : Ev (P ∈ Ioc 0 B) := (hp.mono fun h => h.1.periodic.pos).and hpb
  obtain ⟨a, _, hm⟩ := exists_move hc τ τ'
  have hw₁ : TracksWindow g c h τ g₀ h₀ U :=
    ⟨hw.window, hp.mono (fun h => h.1.valid.raw), hw.tracks⟩
  have hw₂ := hw₁.move hm (hp.mono fun h => ⟨h.1.periodic, h.2⟩)
  obtain ⟨_, _, hh⟩ := hw.labeling
  exact ⟨_, _, _, ⟨_, _, shift_labeling hh _⟩, hw₂.toWindow, hw₂.tracks⟩

/-! ## Views and starts

Notation used in our peak arguments. A View groups the standard
data in a window with time center τ. A Start points to an initial
phase (and time) as in `local_tail`.
-/

structure View (h : Hy Sheet) (g : Hy Met) (c : Hy Corr) (τ : Hy ℝ) where
  H : Sheet
  G : Met
  U : Set (V 4)
  P : ℝ
  ξ : ℝ
  win : TracksWindow g c h τ G H U
  label : H.Labeling G P ξ

structure Start (A : View h g c τ)
    (s : Hy ℝ) (s₀ : ℝ) (e : Hy Phase) (e₀ : Phase) : Prop where
  low : Low h g c
  time : NearTime τ s₀ s
  phase : Near (𝓝 e₀) e
  ray : RayHere A.H A.G A.U s₀ e₀

lemma low_valid (hl : Low h g c) : Ev (h.Valid g) :=
  hl.target.mono (by rintro _ ⟨_, _, H, _⟩; exact H.valid)

lemma hasView (hl : Low h g c) (τ : Hy ℝ) : Nonempty (View h g c τ) := by
  obtain ⟨h₀,g₀,U,hw⟩ := hl.freeze τ
  obtain ⟨P,ξ,hb⟩ := hw.labeling
  exact ⟨⟨h₀,g₀,U,P,ξ,⟨hw.window, (low_valid hl).mono (fun h => h.raw), hw.tracks⟩,hb⟩⟩

lemma View.valid (A : View h g c τ) : A.H.Valid A.G := A.label.valid

lemma low_wide (hl : Low h g c) : Wide h g c (-1) where
  sign := by simp
  valid := low_valid hl
  periodic := hl.target.mono (by rintro _ ⟨_, _, H, _⟩; exact ⟨_, H.periodic⟩)
  models τ := by
    obtain ⟨A⟩ := hasView hl τ
    exact ⟨_, _, _, _, A.win, A.label.periodic, strict_of_gentle A.label.gentle⟩

lemma sticks [WedgeAPI] (hl : Low h g c)
    (ha : Ev (∀ t ≥ s, Lives g s e t))
    (hd : ∀ t : Hy ℝ, Ev (s ≤ t) → Near (𝓝 0) (h.defect t (pRay g s e t))) :
    Ev (h.defect s (normed e) = 0) := by
  refine (low_wide hl).stick fun t ht => ?_
  have ht : Ev (s ≤ t) := ht.mono fun ht => by rarith [ht]
  exact ⟨(ha.and ht).mono fun h => h.1 _ h.2, hd t ht⟩

lemma On.approaches (he : On h₀ g₀ s₀ e₀) : h₀.Approaches g₀ s₀ e₀ :=
  ⟨fun t _ => he.lives t, tendsto_const_nhds.congr fun _ => (he.push _).defect.symm⟩

lemma View.through (A : View h g c τ) (he : On A.H A.G s₀ e₀) (t₀ : ℝ) :
    Through A.G A.U s₀ e₀ t₀ := by
  rw [he.eq]
  exact A.win.toWindow.through ..

namespace Start
variable {A : View h g c τ} (S : Start A s s₀ e e₀)
include S

lemma through (ht : t₀ ≤ s₀) : Through A.G A.U s₀ e₀ t₀ := rayHere_through S.ray ht

lemma valid : Ev (h.Valid g) := low_valid S.low

lemma other {f : Hy Phase} {f₀ : Phase}
    (hf : Near (𝓝 f₀) f) (hon : On A.H A.G s₀ f₀) :
    Start A s s₀ f f₀ :=
  ⟨S.low, S.time, hf, hon.approaches, fun t _ => (A.through hon t).finish⟩

lemma match_on {f : Hy Phase} (hf : Ev (On h g s f)) :
    ∃ f₀, On A.H A.G s₀ f₀ ∧ Start A s s₀ f f₀ := by
  have hd : Near (𝓝 0) (h.defect s f) :=
    (Near.const _).congr (hf.mono fun h => h.defect.symm)
  obtain ⟨f₀, hon, hn⟩ := on_limit A.win.ordinary S.time A.valid hd
  exact ⟨_, hon, S.other hn hon⟩

variable [WedgeAPI] [RayAPI]

lemma approaches : Ev (h.Approaches g s e) :=
  ((low_wide S.low).entry A.win A.label.periodic S.ray S.time S.phase).1

lemma defect (ht : Late s t) : Near (𝓝 0) (h.defect t (pRay g s e t)) :=
  ((low_wide S.low).entry A.win A.label.periodic S.ray S.time S.phase).2 t ht

lemma lives (ht : Ev (t ≤ s)) : Ev (Lives g s e t) :=
  (S.approaches.and ht).mono fun h => h.1.lives _ h.2

lemma focus (ht : Late s t) (B : View h g c t) :
    ∃ y, On B.H B.G 0 y ∧ Near (𝓝 y) (pRay g s e t) :=
  on_limit B.win.ordinary (.center _) B.valid (S.defect ht)

lemma late_ne (ht : Late s t) : Ev ((pRay g s e t).1 ≠ 0) := by
  obtain ⟨B⟩ := hasView S.low t
  obtain ⟨y, hy, he⟩ := S.focus ht B
  exact he.fst.ev_ne (.const _) hy.ne

end Start

/-! ## A weight applicable in weak or strong comparison -/

structure Usable (A : View h g c τ) (s : Hy ℝ) (w : Hy (ℝ → ℝ)) : Prop where
  weight : Weight s w
  pace : Pace w s A.ξ
  around : ∀ p : Hy ℝ, ∃ B : View h g c p, Pace w p B.ξ

/-- Weight for weak comparison. The auxiliary graph angle
here can be anything. -/
def tempo (h : Sheet) (g : Met) (s t : ℝ) : ℝ :=
  (Real.sqrt (h.m g s (angle 0) t))⁻¹

section
variable [RayAPI] {p : Hy ℝ} (A : View h g c τ)

lemma View.pace (s : Hy ℝ) (hp : NearTime τ s₀ p) :
    Pace (tempo h g s) p A.ξ := by
  have hv := A.win.raw
  have hx : Ev (rad (h.step g s (angle 0) p) = 1) := .of_forall (rad_step ..)
  obtain ⟨x₀, hx₀, hn⟩ := near_angle hx
  apply pace_of_freq A.label s₀ hx₀
    (hv.mono fun hv _ => inv_pos.mpr (Real.sqrt_pos_of_pos (hv.m_pos ..)))
  intro u t ht
  have hh := A.win.matches_m hx₀ hp.near hn hx (hp.add ht).near
  simp only [sub_add_cancel] at hh
  refine (hh.map_nhds Real.continuous_sqrt.continuousAt).congr (hv.mono ?_)
  intro i hv
  rw [inv_div_inv, hv.m_comp s _ p t, Real.sqrt_mul (hv.m_pos ..).le,
    mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos (hv.m_pos ..)).ne']

lemma Start.usable {A : View h g c τ} (S : Start A s s₀ e e₀) :
    Usable A s (tempo h g s) := by
  have hp := A.pace s S.time
  have hv := A.win.raw
  have ho : Ev (tempo h g s s = 1) := hv.mono fun hv => by simp [tempo, hv.m_self]
  refine ⟨⟨?_, ?_, ho, ?_⟩, hp, ?_⟩
  · filter_upwards [hv] with i hv t ht
    have hc := (hv.continuousAt_m s (rad_angle 0) t).comp (f := fun u => (s, angle 0, u))
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
    exact hc.sqrt.inv₀ (Real.sqrt_pos_of_pos (hv.m_pos ..)).ne'
  · exact hv.mono fun hv _ _ => inv_pos.mpr (Real.sqrt_pos_of_pos (hv.m_pos ..))
  · intro t _ u hu
    obtain ⟨_, _, hn⟩ := hp.ratio t hu
    exact ⟨_, hn.congr (ho.mono fun ho => by rw [ho, div_one])⟩
  · intro p
    obtain ⟨B⟩ := hasView S.low p
    exact ⟨B, B.pace s (.center _)⟩

end

/-! ## Corrected flows along approaching rays -/

def coat (c : Corr) (s : ℝ) (e : Phase) := normed (c.dress s e)

/-- Start raw, end corrected and normalized. With identity correction
this is `pRay`. -/
def run (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) :=
  coat c t (ray g s e t)

lemma run_self (g : Met) (c : Corr) (s : ℝ) (e : Phase) :
    run g c s e s = coat c s e := by rw [run, ray_self]

section
variable {g : Met} {c : Corr} {s t u r : ℝ} {e : Phase}

lemma dress_rescale (hc : c.Fiber (tx s e.1)) (hr : 0 < r) :
    c.dress s (rescale r e) = rescale r (c.dress s e) :=
  Prod.ext rfl (hc.smul hr.le _)

lemma coat_rescale (hc : c.Fiber (tx s e.1)) (hr : 0 < r) :
    coat c s (rescale r e) = coat c s e := by
  rw [coat, dress_rescale hc hr, normed_rescale hr, coat]

lemma coat_normed (hc : c.Fiber (tx s e.1)) :
    coat c s (normed e) = coat c s e := by
  obtain ⟨r, hr, hh⟩ := exists_rescale e
  rw [hh, coat_rescale hc hr]

lemma undress_coat (hc : c.Fiber (tx s e.1)) :
    ∃ r > (0 : ℝ), c.undress s (coat c s e) = rescale r e := by
  obtain ⟨r, hr, hh⟩ := exists_rescale (c.dress s e)
  refine ⟨r, hr, ?_⟩
  rw [coat, hh, ← dress_rescale hc hr]
  exact Prod.ext rfl (hc.left _)

lemma run_chain (hu : Lives g s e u) (ht : Lives g s e t)
    (hcu : c.Fiber (event g s e u)) (hct : c.Fiber (event g s e t)) :
    pcRay g c u (run g c s e u) t = run g c s e t := by
  obtain ⟨r, hr, hh⟩ := undress_coat hcu
  change coat c t (ray g u (c.undress u (coat c u (ray g s e u))) t) = _
  rw [hh, ray_rescale hr, hu.comp ht, coat_rescale hct hr]
  rfl

lemma dress_ne (hc : c.Fiber (tx s e.1)) (hne : e.2 ≠ 0) : (c.dress s e).2 ≠ 0 := by
  change c.fwd _ e.2 ≠ 0
  have hz := hc.smul (le_refl 0) e.2
  simp only [zero_smul] at hz
  rw [← hz, Ne, hc.left.injective.eq_iff]
  exact hne

lemma cd_coat (hc : c.Regular 1 (tx s e.1)) (hne : e.2 ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry (coat c)) (s,e) := by
  obtain ⟨hf, hd⟩ := Filter.Eventually.self_of_nhds hc
  have hiz : ContDiffAt ℝ 1 (fun q : ℝ × Phase => tx q.1 q.2.1) (s, e) :=
    (txCLE 3).contDiff.contDiffAt.comp (s,e) (f := fun q => (q.1, q.2.1))
       (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hcd : ContDiffAt ℝ 1 (Function.uncurry c.dress) (s,e) :=
    contDiffAt_snd.fst.prodMk ((hd e.2 hne).1.comp (s,e) (g := Function.uncurry c.fwd)
       (hiz.prodMk contDiffAt_snd.snd))
  exact (cd_normed (dress_ne hf hne)).comp (s,e) (f := Function.uncurry c.dress) hcd

structure Fine (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  lives : Lives g s e t
  regular : c.Regular 1 (event g s e t)

namespace Fine

lemma fiber (ht : Fine g c s e t) : c.Fiber (event g s e t) :=
  (Eventually.self_of_nhds ht.regular).1

lemma run_eq (ht : Fine g c s e t) : run g c s e t = coat c t (pRay g s e t) :=
  (coat_normed ht.fiber).symm

lemma cd (ht : Fine g c s e t) : ContDiffAt ℝ 1 (inputs (run g c)) (s,e,t) :=
  (cd_coat ht.regular ht.lives.finish.2).comp (s,e,t)
    (f := fun q => (q.2.2, inputs (ray g) q))
    (contDiffAt_snd.snd.prodMk ht.lives.cd1)

lemma near (ht : Fine g c s e t) : ∀ᶠ f in 𝓝 e, Fine g c s f t := by
  have hh : ∀ᶠ z in 𝓝 (event g s e t), c.Regular 1 z :=
    eventually_eventually_nhds.mpr ht.regular
  have hc := (cd_phase ht.lives.cd1).continuousAt
  have he := (txCLE 3).continuous.continuousAt.comp
    ((continuousAt_const (y := t)).prodMk hc.fst)
  filter_upwards [ht.lives.eventually_phase, he.eventually hh] with f hf hd
  exact ⟨hf, hd⟩

lemma step (hu : Fine g c s e u) (ht : Fine g c s e t) :
    pcRay g c u (run g c s e u) t = run g c s e t :=
  run_chain hu.lives ht.lives hu.fiber ht.fiber

lemma stepD (hu : Fine g c s e u) (ht : Fine g c s e t)
    (hd : DifferentiableAt ℝ (fun f => pcRay g c u f t) (run g c s e u))
    (v : Phase) :
    phaseD (pcRay g c) u (run g c s e u) t (phaseD (run g c) s e u v) =
      phaseD (run g c) s e t v :=
  d_exact (k := fun f => run g c s f t) (phaseD_deriv hu.cd).differentiableAt hd
    ((hu.near.and ht.near).mono fun _ h => h.1.step h.2) v

lemma cont (ht : Fine g c s e t) : ContinuousAt (run g c s e) t :=
  ht.cd.continuousAt.comp (f := fun u => (s,e,u))
    (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))

lemma contD (ht : Fine g c s e t) (v : Phase) :
    ContinuousAt (fun u => phaseD (run g c) s e u v) t := by
  have hd : ContinuousAt (phaseD (run g c) s e) t := by
    apply (ContDiffAt.fderiv (m := 0) (n := 1) (f := fun u f => run g c s f u)
      _ contDiffAt_const (by simp)).continuousAt
    exact ht.cd.comp (t,e) (f := fun q => (s,q.2,q.1))
      (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))
  exact hd.clm_apply continuousAt_const

end Fine
end

namespace View

variable (A : View h g c τ)

lemma regular (ht : NearTime τ t₀ t) {x₀ : V 3} {x : Hy (V 3)} (hx : Near (𝓝 x₀) x)
    (hm : tx t₀ x₀ ∈ A.U) : Ev (c.Regular 1 (tx t x)) := by
  simpa only [Corr.regular_shift, tx_shift, sub_add_cancel] using (near_tx ht.near hx).index_pair.ev
    (A.win.weak.corr.eventually_regular _ hm)

lemma dress (ht : NearTime τ t₀ t) (he : Near (𝓝 e₀) e)
    (hm : tx t₀ e₀.1 ∈ A.U) (hp : e₀.2 ≠ 0) :
    Near (𝓝 e₀) (c.dress t e) := by
  have hn := ((near_tx ht.near he.fst).prodMk he.snd).index_pair.map
    (A.win.weak.corr.value _ hm _ hp)
  simp only [Corr.shift, Bichar.shift, tx_shift, sub_add_cancel] at hn
  exact he.fst.prodMk hn

lemma proj (hs : NearTime τ s₀ s) (ht : NearTime τ t₀ t)
    (ha : Through A.G A.U s₀ e₀ t₀) :
    TendsCAt 1 uf (fun _ f => pcRay g c s f t) (fun f => pRay A.G s₀ f t₀) e₀ := by
  simpa only [inputs, pcRay_shift, sub_add_cancel] using
    ((tendsCAt_const hs.near.tendsto).prodMk
      (tendsCAt_id.prodMk (tendsCAt_const ht.near.tendsto))).andThen
      (A.win.weak.proj (s₀,e₀,t₀) ha)

end View

namespace Start

variable {A : View h g c τ} (S : Start A s s₀ e e₀)
include S

lemma early (ht : NearTime τ t₀ t) (hle : t₀ ≤ s₀) :
    Near (𝓝 (pRay A.G s₀ e₀ t₀)) (run g c s e t) := by
  have hh := S.through hle
  have hy := near_ray A.win.toWindow S.time S.phase ht hh
  have hp := hh.lives.finish.2
  exact near_normed (A.dress ht hy hh.finish hp) hp

variable [RayAPI] [WedgeAPI]

lemma fine (ht : Ev (t ≤ s)) : Ev (Fine g c s e t) := by
  have hr : Ev (c.Regular 1 (event g s e t)) := by
    by_cases hl : Late s t
    · obtain ⟨B⟩ := hasView S.low t
      obtain ⟨y, hy, hn⟩ := S.focus hl B
      exact B.regular (.center t) hn.fst (B.through hy 0).start
    · obtain ⟨u, hu⟩ := short_of_not_late hl ht
      have hn := S.time.add hu
      have hh := S.through (hn.le S.time ht)
      exact A.regular hn (near_ray A.win.toWindow S.time S.phase hn hh).fst hh.finish
  exact ((S.lives ht).and hr).mono fun h => ⟨h.1, h.2⟩

lemma all_fine : Ev (∀ t ≤ s, Fine g c s e t) :=
  ev_forall.mpr fun _ => ev_imp.mpr S.fine

variable {p : Hy ℝ}

lemma focus_run (hp : Late s p) (B : View h g c p) :
    ∃ y, On B.H B.G 0 y ∧ Near (𝓝 y) (run g c s e p) := by
  obtain ⟨y, hy, hn⟩ := S.focus hp B
  have hh := B.through hy 0
  have hz := near_normed (B.dress (.center _) hn hh.start hh.lives.start.2) hh.lives.start.2
  have he : normed y = y := (pRay_self B.G 0 y).symm.trans hy.self
  rw [he] at hz
  exact ⟨_, hy, hz.congr ((S.fine hp.le).mono fun h => h.run_eq.symm)⟩

lemma step (hp : Ev (p ≤ s)) (ht : Ev (t ≤ s)) :
    Ev (pcRay g c p (run g c s e p) t = run g c s e t) :=
  ((S.fine hp).and (S.fine ht)).mono fun h => h.1.step h.2

lemma stepD (hp : Ev (p ≤ s)) (ht : Ev (t ≤ s))
    {F : Phase → Phase} {y : Phase}
    (hn : Near (𝓝 y) (run g c s e p))
    (hd : TendsCAt 1 uf (fun _ f => pcRay g c p f t) F y)
    (v : Hy Phase) :
    Ev (phaseD (pcRay g c) p (run g c s e p) t (phaseD (run g c) s e p v) =
      phaseD (run g c) s e t v) := by
  filter_upwards [S.fine hp, S.fine ht, hd.ev_contDiffAt hn (by decide)]
    with i hp ht hd
  exact hp.stepD ht (hd.differentiableAt one_ne_zero) _

lemma earlyD {v : Hy Phase} {v₀ : Phase}
    (hv : Near (𝓝 (fderiv ℝ normed e₀ v₀)) (fderiv ℝ (coat c s) e v))
    (ht : NearTime τ t₀ t) (hle : Ev (t ≤ s)) :
    Near (𝓝 (phaseD (pRay A.G) s₀ e₀ t₀ v₀)) (phaseD (run g c) s e t v) := by
  have hb := S.through (ht.le S.time hle)
  have hp : Through A.G A.U s₀ (pRay A.G s₀ e₀ s₀) t₀ := by
    simpa only [pRay_self] using through_normed.mpr hb
  have hv' : Near (𝓝 (phaseD (pRay A.G) s₀ e₀ s₀ v₀)) (phaseD (run g c) s e s v) := by
    simpa only [phaseD, pRay_self, run_self] using hv
  have hn := S.early S.time le_rfl
  have hd := A.proj S.time ht hp
  rw [← p_trans (S.through le_rfl).lives hb.lives]
  exact (((hd.fderiv_right (m := 0) (by simp)).uf_near hn).clm_apply hv').congr
    (S.stepD (.of_forall le_rfl) hle hn hd v)

end Start

lemma Late.offset (hp : Late s t) {u : ℝ} {t' : Hy ℝ}
    (ht : Near (𝓝 u) (t'-t)) : Late s t' := by
  have hn : Near atTop (-(t'-t) + (s-t)) := ht.neg.tendsto.add_atTop hp
  exact hn.congr (.of_forall (by intro; ring))

lemma View.at_on (A : View h g c τ)
    {y : Phase} (hy : On A.H A.G 0 y)
    (ht : Near (𝓝 t₀) (t-τ)) :
    TendsCAt 1 uf (fun _ f => pcRay g c τ f t) (fun f => pRay A.G 0 f t₀) y :=
  A.proj (.center _) ht (A.through hy _)

namespace Start
variable [WedgeAPI] [RayAPI]
variable {A : View h g c τ} (S : Start A s s₀ e e₀)
    {p : Hy ℝ} {B : View h g c p} (hp : Late s p)
    {y : Phase} (hy : On B.H B.G 0 y)
    (hn : Near (𝓝 y) (run g c s e p))
include S hp hy hn

lemma carry (ht : Near (𝓝 t₀) (t-p)) :
    Near (𝓝 (pRay B.G 0 y t₀)) (run g c s e t) :=
  ((B.at_on hy ht).uf_near hn).congr (S.step hp.le (hp.offset ht).le)

lemma carryD {v : Hy Phase} {a : Hy ℝ} {w : Phase}
    (hw : Near (𝓝 w) (a • phaseD (run g c) s e p v))
    (ht : Near (𝓝 t₀) (t-p)) :
    Near (𝓝 (phaseD (pRay B.G) 0 y t₀ w)) (a • phaseD (run g c) s e t v) :=
  (pushD (B.at_on hy ht) hn hw).congr ((S.stepD hp.le (hp.offset ht).le hn
    (B.at_on hy ht) v).mono fun h => congrArg (a • ·) h)

lemma carry_diff {f : Hy Phase} {f₀ : Phase} (Sf : Start A s s₀ f f₀)
    (hfn : Near (𝓝 y) (run g c s f p))
    {a : Hy ℝ} {w : Phase}
    (hw : Near (𝓝 w) (a • (run g c s e p - run g c s f p)))
    (ht : Near (𝓝 t₀) (t-p)) :
    Near (𝓝 (phaseD (pRay B.G) 0 y t₀ w)) (a • (run g c s e t - run g c s f t)) :=
  (blow (B.at_on hy ht) hn hfn hw).congr
    (((S.step hp.le (hp.offset ht).le).and (Sf.step hp.le (hp.offset ht).le)).mono
      fun h => congrArg (a • ·) (congrArg₂ (· - ·) h.1 h.2))

end Start

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof
