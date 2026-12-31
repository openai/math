module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.FrameRate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Ray geometry across the slab

Panel transitions, existence of rays and Jacobi fields, Wronskian relation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

/-! ## Optical transition rules -/

@[expose] public section Transition

variable {Y : Mfd 3} [Pack Y]

open Pack
variable {i j : Disk Y} {x : StateOn Y} {z : State}

lemma box_iff {w : X} : w ∈ box i ↔ w 0 ∈ band ∧ w ∈ (panel i).target :=
  and_congr_right fun _ => panel_target.symm

lemma see_time (i : Disk Y) (x) : (see i x).1 0 = level x := by
  rw [see, panel_apply]; rfl

lemma Inside.target (h : Inside i x) : (see i x).1 ∈ (panel i).target :=
  (panel i).map_source h

lemma Inside.box (h : Inside i x) (ht : level x ∈ band) : (see i x).1 ∈ box i :=
  box_iff.mpr ⟨by rw [see_time]; exact ht, h.target⟩

def preferred (x : StateOn Y) : Disk Y := pref x.event.2

lemma preferred_inside (x : StateOn Y) : Inside (preferred x) x :=
  panel_source.mpr (pref_mem _)

lemma preferred_core (h : level x ∈ band) :
    (see (preferred x) x).1 ∈ core (preferred x) := by
  refine ⟨by rw [see_time]; exact h, ?_⟩
  change sp (panel _ _) ∈ _
  rw [panel_apply, sp_tx]
  exact pref_closedDisk _

lemma see_pref (x : StateOn Y) :
    see (preferred x) x = (panel (preferred x) x.event, x.F) := by
  rw [see, preferred, preferred_panel, jac_chart, one_mul]

lemma here_time (i : Disk Y) (z) : level (here i z) = z.1 0 := by
  change ((panel i).symm _).1 = _
  rw [panel_symm]

lemma here_inside (h : z.1 ∈ (panel i).target) : Inside i (here i z) :=
  (panel i).map_target h

private lemma panel₁ (i : Disk Y) : IsChart (Stage Y) 1 (panel i) :=
  (panel_isChart i).of_le (by decide)

lemma Inside.here_see (h : Inside i x) : here i (see i x) = x := by
  dsimp only [here, see]
  rw [(panel i).left_inv h, ← mul_assoc, (panel₁ i).jac_left_inv h, one_mul]

lemma see_here (h : z.1 ∈ (panel i).target) : see i (here i z) = z := by
  have e := (panel₁ i).jac_right_inv ((panel i).map_target h)
  rw [(panel i).right_inv h] at e
  dsimp only [see, here]
  rw [(panel i).right_inv h, ← mul_assoc, e, one_mul]

variable {g : MetricField Y}

lemma Inside.valid (h : Inside i x) :
    Valid (formula g i) (see i x) ↔ IsFrame (g x.event) x.F := by
  dsimp only [Valid, IsFrame, see, formula, Mfd.inChart, Mfd.pullback]
  rw [(panel i).left_inv h, ← pull_mul, ← mul_assoc, (panel₁ i).jac_left_inv h, one_mul]

private lemma here_valid (h : z.1 ∈ (panel i).target) (hv : Valid (formula g i) z) :
    IsFrame (g (here i z).event) (here i z).F :=
  (here_inside h).valid.mp (by rw [see_here h]; exact hv)

/-! ### Overlap map -/

/-- Extended panel transition on the state space. -/
def swing (i j : Disk Y) (z : State) : State :=
  (trip i j z.1, jacmat (trip i j) z.1 * z.2)

private lemma jac_cd (i j : Disk Y) (p) : ContDiffAt ℝ ∞ (jacmat (trip i j)) p :=
  (trip_cd i j).contDiffAt.jacmat (by simp)

lemma swing_cd (i j : Disk Y) : ContDiff ℝ ∞ (swing i j) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    ((trip_cd i j).contDiffAt.comp z contDiffAt_fst).prodMk
      (((jac_cd i j z.1).comp z contDiffAt_fst).matrix_mul contDiffAt_snd)

lemma swing_see (hi : Inside i x) (hj : Inside j x) :
    swing i j (see i x) = see j x := by
  have e : trip i j ∘ (panel i) =ᶠ[𝓝 x.event] panel j :=
    (((panel i).open_source.eventually_mem hi).and ((panel j).open_source.eventually_mem hj)).mono
      fun _ p => trip_panel (panel_source.mp p.1) (panel_source.mp p.2)
  have f : CdAt (flat 4) (flat 4) 1 (trip i j) (panel i x.event) :=
    cdAt_flat_iff.mpr ((trip_cd ..).contDiffAt.of_le (by decide))
  dsimp only [swing, see]
  refine Prod.ext e.eq_of_nhds ?_
  have J := jac_comp (M := Stage Y) (N := flat 4) (f := panel i)
    x.event f ((panel₁ i).cdAt hi)
  rw [← mul_assoc, jacmat_eq_jac, ← J, jac_congr e]

private lemma swing_col (i j : Disk Y) (z k) :
    (swing i j z).2.col k = jacmat (trip i j) z.1 *ᵥ z.2.col k := rfl

lemma swing_lapse (i j : Disk Y) (z) : lapse (swing i j z).2 = lapse z.2 := by
  change ((swing i j z).2.col 0 0)⁻¹ = _
  rw [swing_col, trip_jac, Reduction.block_mulVec, tx_zero]
  rfl

lemma Inside.tick (hi : Inside i x) : tick x = lapse (see i x).2 := by
  rw [← swing_see (preferred_inside x) hi, swing_lapse, see_pref]
  rfl

private lemma swing_speed (i j : Disk Y) (z) :
    speed (swing i j z) = jacmat (trip i j) z.1 *ᵥ speed z := by
  rw [speed, swing_lapse, tangent, swing_col, speed, Matrix.mulVec_smul]; rfl

private lemma inside_cross (hi : Inside i x) (hj : Inside j x) :
    cross i j (sp (see i x).1) := by
  change cross i j (sp (panel i x.event))
  rw [panel_apply, sp_tx]
  exact cross_patch (panel_source.mp hi) (panel_source.mp hj)

lemma tide_pref (g : MetricField Y) (x) :
    tide g x = tidal (formula g (preferred x)) (see (preferred x) x) := by
  rw [see_pref, formula, preferred, preferred_panel]
  rfl

section
variable [CurvatureAPI]
open SmoothBranching.Coord

private lemma tidal_swing (hg : OnStage g) (hz : z.1 ∈ box i) (h : cross i j (sp z.1)) :
    tidal (formula g i) z = tidal (formula g j) (swing i j z) := by
  have gj := hg.smooth (trip_box h hz)
  unfold tidal
  rw [← riemann_congr (formula_trip g h),
    (gj.of_le (by decide)).riemann_pullback ((trip_cd ..).contDiffAt.of_le (by decide))
      (trip_det_ne i j z.1)]
  ext k l
  rw [tidalOf, Matrix.of_apply, eval4_pull4]
  rfl

lemma Inside.tide (hi : Inside i x) (hg : OnStage g) (ht : level x ∈ band) :
    tide g x = tidal (formula g i) (see i x) := by
  have p := preferred_inside x
  rw [tide_pref, tidal_swing hg (p.box ht) (inside_cross p hi), swing_see p hi]

lemma tide_symm (hg : OnStage g) (ht : level x ∈ band) : (tide g x).IsSymm := by
  rw [tide_pref]
  exact tidal_symm ((hg.smooth ((preferred_inside x).box ht)).of_le (by decide))

lemma focus (hg : OnStage g) (ht : level x ∈ band) (hv : IsFrame (g x.event) x.F) :
    (tide g x).trace = focusing g x := by
  have p := preferred_inside x
  rw [tide_pref, trace_tidal ((hg.smooth (p.box ht)).of_le (by decide)) (p.valid.mpr hv),
    see_pref, formula, preferred, preferred_panel]
  rfl

/-! ### From a coordinate solution to a Ray -/

private lemma swing_frame (hg : OnStage g) (hz : z.1 ∈ box i) (h : cross i j (sp z.1)) :
    fderiv ℝ (jacmat (trip i j)) z.1 (speed z) * z.2 +
      jacmat (trip i j) z.1 * (field (formula g i) z).2 =
      (field (formula g j) (swing i j z)).2 := by
  have gj := hg.smooth (trip_box h hz)
  apply Matrix.ext_col
  intro k
  have plus (A B : Mat 4 4) : (A + B).col k = A.col k + B.col k := rfl
  rw [plus, mul_col, mul_col, field_frame, field_frame, swing_col, swing_speed,
    Matrix.mulVec_neg, ← christApply_congr (formula_trip g h),
    (gj.of_le (by decide)).christApply_pullback ((trip_cd ..).contDiffAt.of_le (by decide))
      (trip_det_ne i j z.1), neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  rfl

variable {s : Set ℝ} {b : ℝ → State}

private lemma swing_deriv (hg : OnStage g)
    (hb : Flight (formula g i) s b)
    (t) (ht : t ∈ s) (hz : (b t).1 ∈ box i) (h : cross i j (sp (b t).1)) :
    HasDerivWithinAt (swing i j ∘ b) (field (formula g j) (swing i j (b t))) s t := by
  have dp := hb.vel.map (φ := trip i j) (L := fun u => fderiv ℝ (trip i j) (b u).1)
    fun _ _ => ((trip_cd ..).contDiffAt.differentiableAt (by decide)).hasFDerivAt
  have dJ := hb.vel.map (φ := jacmat (trip i j))
    (L := fun u => fderiv ℝ (jacmat (trip i j)) (b u).1)
    fun _ _ => ((jac_cd i j _).differentiableAt (by decide)).hasFDerivAt
  refine (dp.prod (dJ.mm hb.ode.snd) t ht).congr_deriv (Prod.ext ?_ (swing_frame hg hz h))
  rw [field_fst, swing_speed, jacmat_mulVec]

private lemma Flight.toRay (hb : Flight (formula g i) s b)
    (hg : OnStage g) (hb₁ : ∀ t ∈ s, (b t).1 ∈ box i)
    (hl : ∀ t ∈ s, (b t).1 0 = t) (hv : ∀ t ∈ s, Valid (formula g i) (b t)) :
    Ray g s (here i ∘ b) := by
  have tgt t ht := (box_iff.mp (hb₁ t ht)).2
  have c : ContinuousOn (fun t => (here i (b t)).event) s :=
    fun _ ht => ((panel i).continuousAt_symm (tgt _ ht)).comp_continuousWithinAt
      (f := fun t => (b t).1) (hb.vel.cont _ ht)
  refine ⟨fun _ ht => (here_time ..).trans (hl _ ht),
    fun _ ht => here_valid (tgt _ ht) (hv _ ht), c, ?_⟩
  intro j t ht hj
  change Inside j (here i (b t)) at hj
  have e (u) (hu : u ∈ s) (hj : Inside j (here i (b u))) :
      see j (here i (b u)) = swing i j (b u) := by
    rw [← swing_see (here_inside (tgt _ hu)) hj, see_here (tgt _ hu)]
  have hc := inside_cross (here_inside (tgt _ ht)) hj
  rw [see_here (tgt _ ht)] at hc
  rw [Function.comp_apply, e t ht hj]
  apply (swing_deriv hg hb t ht (hb₁ t ht) hc).congr_of_eventuallyEq _ (e t ht hj)
  exact (eventually_mem_nhdsWithin.and
    ((c t ht).eventually ((panel j).open_source.eventually_mem hj))).mono
      fun _ hu => e _ hu.1 hu.2

end

/-! ### Working along a ray -/

namespace Ray

variable {s : Set ℝ} {r : ℝ → StateOn Y} {t : ℝ}

lemma mono (h : Ray g s r) {s'} (hs : s' ⊆ s) : Ray g s' r where
  level_eq _ ht := h.level_eq _ (hs ht)
  valid _ ht := h.valid _ (hs ht)
  cont := h.cont.mono hs
  ode _ _ ht hi := (h.ode _ _ (hs ht) hi).mono hs

lemma inside (h : Ray g s r) (ht : t ∈ s) (hi : Inside i (r t)) :
    ∀ᶠ u in 𝓝[s] t, Inside i (r u) :=
  (h.cont _ ht).eventually ((panel i).open_source.eventually_mem hi)

lemma see_cont (h : Ray g s r) (ht : t ∈ s) (hi : Inside i (r t)) :
    ContinuousWithinAt (see i ∘ r) s t :=
  (h.ode _ _ ht hi).continuousWithinAt

lemma see_valid (h : Ray g s r) (ht : t ∈ s) (hi : Inside i (r t)) :
    Valid (formula g i) (see i (r t)) :=
  hi.valid.mpr (h.valid _ ht)

variable (h : Ray g band r)
include h

lemma level_mem (ht : t ∈ band) : level (r t) ∈ band := (h.level_eq t ht).symm ▸ ht

lemma box (ht : t ∈ band) (hi : Inside i (r t)) :
    (see i (r t)).1 ∈ box i :=
  hi.box (h.level_mem ht)

lemma see_rate (hs : s ⊆ band) (hi : ∀ t ∈ s, Inside i (r t)) :
    Rate s (see i ∘ r) (fun t => field (formula g i) (see i (r t))) :=
  fun _ ht => (h.mono hs).ode _ _ ht (hi _ ht)

variable (hg : OnStage g)
include hg

lemma ne (ht : t ∈ band) (hi : Inside i (r t)) : (see i (r t)).2 0 0 ≠ 0 :=
  IsFrame.ne (h.see_valid ht hi) (hg.sliced (h.box ht hi))

lemma flight (hs : s ⊆ band) (hi : ∀ t ∈ s, Inside i (r t)) :
    Flight (formula g i) s (see i ∘ r) where
  ode := h.see_rate hs hi
  metric _ ht := hg.smooth (h.box (hs ht) (hi _ ht))
  ne _ ht := h.ne hg (hs ht) (hi _ ht)

lemma tick_ne (ht : t ∈ band) : tick (r t) ≠ 0 := by
  have hi := preferred_inside (r t)
  rw [hi.tick]
  exact inv_ne_zero (h.ne hg ht hi)

lemma tick_cont : ContinuousOn (tick ∘ r) band := by
  intro t ht
  have hi := preferred_inside (r t)
  have c := (lap_cd (h.ne hg ht hi)).continuousAt.comp_continuousWithinAt
    (f := see _ ∘ r) (h.see_cont ht hi)
  exact c.congr_of_eventuallyEq ((h.inside ht hi).mono fun _ hu => hu.tick) hi.tick

variable [CurvatureAPI]

lemma see_tide (ht : t ∈ band) (hi : Inside i (r t)) :
    tide g (r t) = tidal (formula g i) (see i (r t)) :=
  hi.tide hg (h.level_mem ht)

lemma tide_cont : ContinuousOn (tide g ∘ r) band := by
  intro t ht
  have hi := preferred_inside (r t)
  have c := (tidal_cd (hg.smooth (h.box ht hi))).continuousAt.comp_continuousWithinAt
    (f := see _ ∘ r) (h.see_cont ht hi)
  exact c.congr_of_eventuallyEq ((eventually_mem_nhdsWithin.and (h.inside ht hi)).mono
    fun _ hu => h.see_tide hg hu.1 hu.2) (h.see_tide hg ht hi)

end Ray

/-! ### Launch matching -/

variable {m F : Mat 4 4}

lemma mounted_left (h : Sliced m) : mounted m (sliceCoframe m * F) = F := by
  rw [mounted, ← mul_assoc, Matrix.nonsing_inv_mul, one_mul]
  exact isUnit_iff_ne_zero.mpr h.det_sliceCoframe_pos.ne'

lemma internal (h : Sliced m) (hv : IsFrame m F) :
    IsFrame (eta 4) (sliceCoframe m * F) := by
  rw [IsFrame, pull_mul, h.sliceCoframe_pull]; exact hv

lemma mounted_frame (h : Sliced m) (hv : IsFrame (eta 4) F) :
    IsFrame m (mounted m F) := by
  rw [IsFrame]
  conv => lhs; arg 1; rw [← h.sliceCoframe_pull]
  rw [← pull_mul, mounted, ← mul_assoc, Matrix.mul_nonsing_inv, one_mul]
  · exact hv
  · exact isUnit_iff_ne_zero.mpr h.det_sliceCoframe_pos.ne'

lemma mounted_cd (h : Sliced m) :
    ContDiffAt ℝ ∞ (fun p => mounted p.1 p.2) (m, F) := by
  have c : ContDiffAt ℝ ∞ (fun p => sliceCoframe p.1) (m, F) :=
    h.contDiffAt_sliceCoframe.comp (m, F) contDiffAt_fst
  unfold mounted
  exact (c.matrix_inv h.det_sliceCoframe_pos.ne').matrix_mul contDiffAt_snd

end Transition

/-!
## Ray existence

The only obstruction would be the size of the frame; to find a
uniform slice-time step we simply normalize the columns.
-/

section RayExists

variable {Y : Mfd 3} [Pack Y]

variable {g : MetricField Y} {i : Disk Y}
variable {z : State} {s t : ℝ}

/-- Core positions with columns bounded by one and the first
column unit and null w.r.t. g. -/
def starts (g : MetricField Y) (i : Disk Y) : Set State :=
  {z ∈ core i ×ˢ Metric.closedBall 0 1 |
    (‖tangent z‖, bil (formula g i z.1) (tangent z) (tangent z)) = (1, 0)}

lemma starts_compact (hg : OnStage g) (i : Disk Y) : IsCompact (starts g i) := by
  have k := (compact_core i).prod (isCompact_closedBall (0 : Mat 4 4) 1)
  have h : ContinuousOn
      (fun z => (‖tangent z‖, bil (formula g i z.1) (tangent z) (tangent z)))
      (core i ×ˢ Metric.closedBall 0 1) := by
    intro z hz
    have c : ContinuousAt tangent z := (vec_cd 0).continuousAt
    exact (c.norm.prodMk (((hg.smooth (core_box hz.1)).contDiffAt.continuousAt.comp
      continuousAt_fst).bil c c)).continuousWithinAt
  exact k.of_isClosed_subset (h.preimage_isClosed_of_isClosed k.isClosed
    (isClosed_singleton (X := ℝ × ℝ) (x := (1, 0)))) inter_subset_left

def rhs (g : MetricField Y) (i : Disk Y) (q : ℝ × State) := field (formula g i) q.2

def domain (g : MetricField Y) (i : Disk Y) : Set (ℝ × State) :=
  {q | ContDiffAt ℝ 1 (rhs g i) q ∧ q.2.2 0 0 ≠ 0 ∧ q.2.1 ∈ (panel i).target}

def dyn (g : MetricField Y) (i : Disk Y) := ode (domain g i) (rhs g i)

lemma good (g : MetricField Y) (i) : (dyn g i).Good := by
  refine ode_good_of_contDiffOn (isOpen_iff_mem_nhds.mpr ?_) (fun _ h => h.1.contDiffWithinAt)
  intro q h
  have c : ContinuousAt (fun q : ℝ × State => q.2.2 0 0) q :=
    (entryL (0 : Fin 4) (0 : Fin 4)).continuous.continuousAt.comp continuousAt_snd.snd
  exact (h.1.eventually (by decide)).and ((c.eventually_ne h.2.1).and
    (continuousAt_snd.fst.eventually ((panel i).open_target.eventually_mem h.2.2)))

lemma starts_domain (hg : OnStage g) (hz : z ∈ starts g i) (s) : (s, z) ∈ domain g i := by
  have bx := core_box hz.1.1
  have vt : ‖tangent z‖ = 1 := congrArg Prod.fst hz.2
  have ne : z.2 0 0 ≠ 0 := sliced_null (hg.sliced bx) (v := tangent z)
    (norm_ne_zero_iff.mp (vt.symm ▸ one_ne_zero)) (congrArg Prod.snd hz.2)
  exact ⟨((field_cd (hg.smooth bx) ne).of_le (by decide)).comp (s, z) contDiffAt_snd, ne,
    (box_iff.mp bx).2⟩

def Fresh (g : MetricField Y) (d : ℝ) : Prop :=
  ∀ i, ∀ z ∈ starts g i, (dyn g i).Lives (z.1 0) z (z.1 0 + d)

lemma fresh (hg : OnStage g) : ∀ᶠ d in 𝓝 0, Fresh g d := by
  refine eventually_all.mpr fun i =>
    (starts_compact hg i).eventually_forall_of_forall_eventually ?_
  intro z hz
  have c : Continuous (fun q : ℝ × State => q.2.1 0) :=
    (continuous_apply _).comp continuous_snd.fst
  have e : Continuous (fun q : ℝ × State => (q.2.1 0, q.2, q.2.1 0 + q.1)) :=
    c.prodMk (continuous_snd.prodMk (c.add continuous_fst))
  have hl : (z.1 0, z, z.1 0 + 0) ∈ (dyn g i).flowSet := by
    rw [add_zero]
    exact (good g i).lives_refl (starts_domain hg hz _)
  exact e.continuousAt.eventually ((good g i).isOpen_flowSet.eventually_mem hl)

/-! ### Column normalization -/

def scale (v : X) (z : State) : State :=
  (z.1, Matrix.of fun i j => v j * z.2 i j)

lemma scale_col (v z j) : (scale v z).2.col j = v j • z.2.col j := rfl

lemma scale_speed {v : X} (h : v 0 ≠ 0) (z) : speed (scale v z) = speed z := by
  change (v 0 * z.2 0 0)⁻¹ • (scale v z).2.col 0 = _
  rw [mul_inv_rev, scale_col, smul_smul, mul_assoc, inv_mul_cancel₀ h, mul_one]; rfl

lemma scale_ode {a : G} {I} {b : ℝ → State} {v : X} (h : v 0 ≠ 0)
    (hb : Rate I b (field a ∘ b)) :
    Rate I (scale v ∘ b) (field a ∘ scale v ∘ b) := by
  have dp : Rate I (fun t => (b t).1) (fun t => speed (scale v (b t))) :=
    hb.fst.eq fun _ _ => (scale_speed h _).symm
  have dF : Rate I (fun t => (scale v (b t)).2) (fun t => (field a (scale v (b t))).2) := by
    refine Rate.of_cols fun j => ?_
    simp only [scale_col]
    refine ((hb.snd.col j).const_smul _).eq fun t _ => ?_
    rw [Function.comp_apply, field_frame, field_frame, scale_col, scale_speed h,
      Coord.christApply_smul_right, smul_neg]
    rfl
  exact dp.prod dF

lemma normalize (hz : z.1 ∈ core i) (hf : Valid (formula g i) z) :
    ∃ b ∈ starts g i, ∃ v : X, v 0 ≠ 0 ∧ scale v b = z := by
  let v : X := fun j => ‖z.2.col j‖
  let u : X := fun j => (v j)⁻¹
  have pos j : 0 < v j := norm_pos_iff.mpr (IsFrame.col_ne hf j)
  have norm j : ‖(scale u z).2.col j‖ = 1 := by
    rw [scale_col, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pos j))]
    exact inv_mul_cancel₀ (pos j).ne'
  have k : (scale u z).2 ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
    intro l j
    exact (norm_le_pi_norm ((scale u z).2.col j) l).trans (norm j).le
  refine ⟨scale u z, ⟨⟨hz, k⟩, Prod.ext (norm 0) ?_⟩, v, (pos 0).ne',
    Prod.ext rfl (Matrix.ext_col fun j => ?_)⟩
  · change bil (formula g i z.1) ((scale u z).2.col 0) _ = 0
    rw [tangent, scale_col, bil_smul_left, bil_smul_right, IsFrame.null hf, mul_zero, mul_zero]
  · rw [scale_col, scale_col, smul_smul]
    rw [show v j * u j = 1 from mul_inv_cancel₀ (pos j).ne', one_smul]

/-! ### Uniform short steps -/

def Can (g : MetricField Y) (s t : ℝ) : Prop :=
  ∀ x : StateOn Y, level x = s → IsFrame (g x.event) x.F →
    ∃ r, Ray g (uIcc s t) r ∧ r s = x

lemma shortCan [CurvatureAPI] (hg : OnStage g) (hf : Fresh g (t - s))
    (hs : s ∈ band) (ht : t ∈ band) : Can g s t := by
  intro x hx hv
  have hi := preferred_inside x
  let i := preferred x
  let z := see i x
  have zv : Valid (formula g i) z := hi.valid.mpr hv
  have zl : z.1 0 = s := (see_time ..).trans hx
  obtain ⟨z', hz', v, ne, eq⟩ := normalize (preferred_core (hx.symm ▸ hs)) zv
  have zl' : z'.1 0 = s := show (scale v z').1 0 = s by rw [eq, zl]
  have hl := hf i z' hz'
  rw [zl', add_sub_cancel] at hl
  obtain ⟨b, hb, bs⟩ := hl
  let q := scale v ∘ b
  have qs : q s = z := (congrArg (scale v) bs).trans eq
  have ode : Rate (uIcc s t) q (field (formula g i) ∘ q) :=
    scale_ode ne (fun u hu => (hb u hu).2)
  have qn : ∀ u ∈ uIcc s t, (q u).2 0 0 ≠ 0 :=
    fun u hu => mul_ne_zero ne (hb u hu).1.2.1
  have l : ∀ u ∈ uIcc s t, (q u).1 0 = u := by
    intro u hu
    have e := (level_rate ode qn).straight _ (convex_Icc ..) left_mem_uIcc hu
    rw [qs, zl, smul_eq_mul, mul_one] at e
    exact sub_left_inj.mp e
  have bx (u) (hu : u ∈ uIcc s t) : (q u).1 ∈ box i :=
    box_iff.mpr ⟨by rw [l u hu]; exact uIcc_subset_Icc hs ht hu, (hb u hu).1.2.2⟩
  have f : Flight _ _ _ := ⟨ode, fun u hu => hg.smooth (bx u hu), qn⟩
  have qs_valid : Valid (formula g i) (q s) := qs.symm ▸ zv
  exact ⟨_, f.toRay hg bx l (f.valid (convex_Icc ..) left_mem_uIcc qs_valid),
    (congrArg (here i) qs).trans hi.here_see⟩

/-! ### Extension to the band -/

variable {I J : Set ℝ} {r q : ℝ → StateOn Y}

lemma Ray.congr (h : Ray g I r) (e : EqOn q r I) : Ray g I q where
  level_eq t ht := e ht ▸ h.level_eq t ht
  valid t ht := e ht ▸ h.valid t ht
  cont := h.cont.congr (fun _ ht => congrArg StateOn.event (e ht))
  ode i t ht := by
    rw [e ht]
    exact fun hi => (h.ode _ _ ht hi).congr_of_mem
      (fun _ hu => congrArg (see i) (e hu)) ht

lemma Ray.closed (h : Ray g I r) (c : IsClosed I) (hi : Inside i (r t)) :
    HasDerivWithinAt (see i ∘ r) (field (formula g i) (see i (r t))) I t := by
  by_cases ht : t ∈ I
  · exact h.ode _ _ ht hi
  · exact HasFDerivWithinAt.of_notMem_closure (c.closure_eq.symm ▸ ht)

lemma Ray.union (h : Ray g I r) (k : Ray g J r)
    (c : IsClosed I) (d : IsClosed J) : Ray g (I ∪ J) r where
  level_eq t ht := ht.elim (h.level_eq t) (k.level_eq t)
  valid t ht := ht.elim (h.valid t) (k.valid t)
  cont := h.cont.union_of_isClosed k.cont c d
  ode _ _ _ hi := (h.closed c hi).union (k.closed d hi)

variable {u : ℝ}

lemma Ray.glue (hu : u ∈ uIcc s t) (h : Ray g (uIcc s u) r)
    (k : Ray g (uIcc u t) q) (e : q u = r u) :
    ∃ p, Ray g (uIcc s t) p ∧ EqOn p r (uIcc s u) := by
  classical
  let p := (uIcc s u).piecewise r q
  have a : EqOn p r (uIcc s u) := fun _ hv => piecewise_eq_of_mem _ _ _ hv
  have b : EqOn p q (uIcc u t) := by
    intro v hv
    by_cases w : v ∈ uIcc s u
    · have vu : v = u := by
        rcases mem_uIcc.mp hu with ⟨hs, ht⟩ | ⟨ht, hs⟩
        · rw [uIcc_of_le hs] at w; rw [uIcc_of_le ht] at hv; exact w.2.antisymm hv.1
        · rw [uIcc_of_ge hs] at w; rw [uIcc_of_ge ht] at hv; exact hv.2.antisymm w.1
      rw [a w, vu, e]
    · exact piecewise_eq_of_notMem _ _ _ w
  exact ⟨p, ((h.congr a).union (k.congr b) isClosed_Icc isClosed_Icc).mono
    (uIcc_subset_uIcc_union_uIcc ..), a⟩

lemma Can.trans (hu : u ∈ uIcc s t) (h : Can g s u) (k : Can g u t) :
    Can g s t := by
  intro x hx hv
  obtain ⟨r, hr, e⟩ := h x hx hv
  obtain ⟨q, hq, f⟩ := k (r u) (hr.level_eq _ right_mem_uIcc) (hr.valid _ right_mem_uIcc)
  obtain ⟨p, hp, w⟩ := Ray.glue hu hr hq f
  exact ⟨p, hp, (w left_mem_uIcc).trans e⟩

variable [CurvatureAPI]

lemma can (hg : OnStage g) (hs : s ∈ band) (ht : t ∈ band) : Can g s t := by
  obtain ⟨ε, pos, k⟩ := Metric.eventually_nhds_iff.mp (fresh hg)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist s t / ε) one_lt_two
  rw [div_lt_iff₀ pos] at hn
  induction n generalizing s t with
  | zero =>
    rw [pow_zero, one_mul, dist_comm] at hn
    exact shortCan hg (k (by simpa only [dist_zero_right, ← dist_eq_norm] using hn)) hs ht
  | succ n ih =>
    have hu : midpoint ℝ s t ∈ uIcc s t :=
      (convex_uIcc s t).midpoint_mem left_mem_uIcc right_mem_uIcc
    have m := uIcc_subset_Icc hs ht hu
    have sub : ‖(2 : ℝ)‖⁻¹ * dist s t < 2 ^ n * ε := by
      rwa [Real.norm_of_nonneg zero_le_two, inv_mul_lt_iff₀ zero_lt_two,
        ← mul_assoc, ← pow_succ']
    exact Can.trans hu (ih hs m (by rwa [dist_left_midpoint]))
      (ih m ht (by rwa [dist_midpoint_right]))

lemma ray_exists (hg : OnStage g) {x : StateOn Y} (hs : level x ∈ band)
    (hx : IsFrame (g x.event) x.F) : ∃ r, Ray g band r ∧ r (level x) = x := by
  obtain ⟨r, hr, e⟩ := can hg hs (left_mem_Icc.mpr zero_le_one) x rfl hx
  obtain ⟨q, hq, f⟩ := can hg hs (right_mem_Icc.mpr zero_le_one) x rfl hx
  rw [uIcc_comm] at hr
  have hs' : level x ∈ uIcc 0 1 := by rwa [uIcc_of_le zero_le_one]
  obtain ⟨p, hp, w⟩ := Ray.glue hs' hr hq (f.trans e.symm)
  rw [uIcc_of_le zero_le_one] at hp
  exact ⟨p, hp, (w right_mem_uIcc).trans e⟩

end RayExists

/-! ## Jacobi ODE; existence of pencils -/

@[expose] public section Shoots

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open ContinuousLinearMap in
/-- Generator of displacement and velocity. -/
def osc (act : Screen →L[ℝ] E →L[ℝ] E) (l : ℝ) (T : Screen) :
    E × E →L[ℝ] E × E :=
  l • (snd ℝ E E).prod (-((act T).comp (fst ℝ E E)))

lemma osc_apply (act : Screen →L[ℝ] E →L[ℝ] E) (l T p) :
    osc act l T p = (l • p.2, l • (-(act T p.1))) := rfl

lemma osc_cont [FiniteDimensional ℝ E] (act : Screen →L[ℝ] E →L[ℝ] E) {l T} {s : Set ℝ}
    (hl : ContinuousOn l s) (hT : ContinuousOn T s) :
    ContinuousOn (fun t => osc act (l t) (T t)) s := by
  refine continuousOn_clm_apply.mpr fun p => ?_
  simp only [osc_apply]
  exact (hl.smul continuousOn_const).prodMk
    (hl.smul ((act.continuous.comp_continuousOn hT).clm_apply continuousOn_const).neg)

end

abbrev Duo := Screen × Screen

def gen (l : ℝ) (T : Screen) : Duo →L[ℝ] Duo :=
  osc matrixMulB l T

lemma gen_apply (l T p) : gen l T p = (l • p.2, l • (-(T * p.1))) := rfl

variable {s : Set ℝ} {s₀ t : ℝ} {l : ℝ → ℝ} {T D P : ℝ → Screen}

lemma gen_cont (hl : ContinuousOn l s) (hT : ContinuousOn T s) :
    ContinuousOn (fun t => gen (l t) (T t)) s :=
  osc_cont (E := Screen) matrixMulB hl hT

lemma Jacobi.rate (h : Jacobi s l T D P) :
    Rate s (fun t => (D t, P t)) (fun t => gen (l t) (T t) (D t, P t)) :=
  h.dx.prod h.dp

lemma Jacobi.mono (h : Jacobi s l T D P) {s'} (hs : s' ⊆ s) :
    Jacobi s' l T D P := ⟨h.dx.mono hs, h.dp.mono hs⟩

private lemma Jacobi.eqn (h : Jacobi s l T D P) {l' T'} (hl : EqOn l l' s) (hT : EqOn T T' s) :
    Jacobi s l' T' D P where
  dx := h.dx.eq fun _ ht => by rw [hl ht]
  dp := h.dp.eq fun _ ht => by rw [hl ht, hT ht]

private lemma jacobi_exists (hs : IsPreconnected s) (h₀ : s₀ ∈ s)
    (hl : ContinuousOn l s) (hT : ContinuousOn T s) (D₀ P₀) :
    ∃ D P, Jacobi s l T D P ∧ D s₀ = D₀ ∧ P s₀ = P₀ := by
  obtain ⟨f, e, h⟩ := exists_homogeneous_ode hs (gen_cont hl hT) h₀ (D₀, P₀)
  exact ⟨_, _, ⟨Rate.fst h, Rate.snd h⟩, congrArg Prod.fst e, congrArg Prod.snd e⟩

structure Oscillates (s : Set ℝ) (l : ℝ → ℝ) (T : ℝ → Screen)
    (J W : ℝ → V 2) : Prop where
  dx : Rate s J (fun t => l t • W t)
  dp : Rate s W (fun t => l t • (-(T t *ᵥ J t)))

lemma Oscillates.rate {J W} (h : Oscillates s l T J W) :
    Rate s (fun t => (J t, W t)) (fun t => osc mulVecB (l t) (T t) (J t, W t)) :=
  h.dx.prod h.dp

lemma Oscillates.unique {J W J' W'} (h : Oscillates s l T J W) (h' : Oscillates s l T J' W')
    (hs : IsPreconnected s) (hl : ContinuousOn l s) (hT : ContinuousOn T s)
    (h₀ : s₀ ∈ s) (hx : J s₀ = J' s₀) (hw : W s₀ = W' s₀) (ht : t ∈ s) :
    J t = J' t ∧ W t = W' t := by
  have e := unique_homogeneous_ode hs (osc_cont (E := V 2) mulVecB hl hT)
    h.rate h'.rate h₀ (Prod.ext hx hw) ht
  exact Prod.mk.inj e

lemma Jacobi.mv (h : Jacobi s l T D P) (v : V 2) :
    Oscillates s l T (fun t => D t *ᵥ v) (fun t => P t *ᵥ v) where
  dx := (h.dx.mv_const v).eq fun _ _ => Matrix.smul_mulVec ..
  dp := (h.dp.mv_const v).eq fun _ _ => by
    rw [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.mulVec_mulVec]

lemma Jacobi.col (h : Jacobi s l T D P) (j) :
    Oscillates s l T (fun t => (D t).col j) (fun t => (P t).col j) where
  dx := h.dx.col j
  dp := h.dp.col j

lemma Jacobi.rank (h : Jacobi s l T D P) (hs : IsPreconnected s)
    (hl : ContinuousOn l s) (hT : ContinuousOn T s)
    (h₀ : s₀ ∈ s) (hp : P s₀ = 1) (ht : t ∈ s) {v : V 2}
    (hx : D t *ᵥ v = 0) (hw : P t *ᵥ v = 0) : v = 0 := by
  have e := ((h.mv v).unique (h.mv 0) hs hl hT ht
    (hx.trans (Matrix.mulVec_zero _).symm) (hw.trans (Matrix.mulVec_zero _).symm) h₀).2
  rwa [hp, Matrix.one_mulVec, Matrix.one_mulVec] at e

lemma Jacobi.lagrangian (h : Jacobi s l T D P) (hs : Convex ℝ s)
    (sym : ∀ t ∈ s, (T t).IsSymm) (h₀ : s₀ ∈ s) (hd : D s₀ = 0) (ht : t ∈ s) :
    ((D t)ᵀ * P t).IsSymm := by
  have w : Rate s (fun t => (P t)ᵀ * D t - (D t)ᵀ * P t) (fun _ => 0) := by
    refine ((h.dp.transpose.mm h.dx).sub (h.dx.transpose.mm h.dp)).eq fun t hu => ?_
    simp only [Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_mul,
      (sym t hu).eq, Matrix.smul_mul, Matrix.mul_smul, neg_mul, mul_neg, mul_assoc]
    exact sub_eq_zero.mpr (add_comm ..)
  have e := w.stationary hs h₀ ht
  rw [hd, mul_zero, Matrix.transpose_zero, zero_mul, sub_self, sub_eq_zero] at e
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, e]

private lemma rate_exists (hs : IsPreconnected s) (hl : ContinuousOn l s) (h₀ : s₀ ∈ s) :
    ∃ f, Rate s f l ∧ f s₀ = 0 := by
  obtain ⟨f, e, h⟩ := exists_linear_ode hs (continuousOn_const (c := 0)) hl h₀ 0
  exact ⟨f, Rate.eq h (fun _ _ => zero_add _), e⟩

lemma signs (hl : ContinuousOn l s) (hn : ∀ t ∈ s, l t ≠ 0) (hs : IsPreconnected s) :
    (∀ t ∈ s, 0 < l t) ∨ (∀ t ∈ s, l t < 0) := by
  by_contra! h
  obtain ⟨⟨_, hx, a⟩, _, hy, b⟩ := h
  obtain ⟨u, hu, e⟩ := hs.intermediate_value₂ hx hy hl continuousOn_const a b
  exact hn u hu e

lemma band_conn : IsPreconnected band := isPreconnected_Icc

variable {Y : Mfd 3} [Pack Y] {g : MetricField Y} {i : Disk Y}
variable {x : StateOn Y} {u : Pencil Y}

lemma Shoots.affine (h : Shoots g x u) (hg : OnStage g) :
    StrictMonoOn u.affine band ∨ StrictAntiOn u.affine band := by
  rcases signs (h.ray.tick_cont hg) (fun _ => h.ray.tick_ne hg) band_conn with p|n
  · left
    intro a ha b hb hab
    obtain ⟨c, hc, e⟩ := h.clock.scalar_mvt (convex_Icc ..) ha hb
    rw [← sub_pos, e]
    exact mul_pos (p c hc) (sub_pos.mpr hab)
  · right
    intro a ha b hb hab
    obtain ⟨c, hc, e⟩ := h.clock.scalar_mvt (convex_Icc ..) ha hb
    rw [← sub_neg, e]
    exact mul_neg_of_neg_of_pos (n c hc) (sub_pos.mpr hab)

variable [CurvatureAPI]

lemma shoots_exists (hg : OnStage g) (hs : level x ∈ band) (hv : IsFrame (g x.event) x.F) :
    ∃ u, Shoots g x u := by
  obtain ⟨r, hr, e⟩ := ray_exists hg hs hv
  obtain ⟨f, hf, ef⟩ := rate_exists band_conn (hr.tick_cont hg) hs
  obtain ⟨D, P, jac, d, p⟩ :=
    jacobi_exists band_conn hs (hr.tick_cont hg) (hr.tide_cont hg) 0 1
  exact ⟨⟨r, f, D, P⟩, hs, e, ef, d, p, hr, hf, jac⟩

lemma shoots_here (hg : OnStage g) {z : State} (hz : z.1 ∈ box i)
    (hv : Valid (formula g i) z) : ∃ u, Shoots g (here i z) u :=
  shoots_exists hg (by rw [here_time]; exact hz.1) (here_valid (box_iff.mp hz).2 hv)

lemma shoots_launch (hg : OnStage g) {p F} (hp : p ∈ box i) (hF : IsFrame (eta 4) F) :
    ∃ u, Shoots g (launch g i p F) u :=
  shoots_here hg hp (mounted_frame (hg.sliced hp) hF)

lemma Shoots.rank (h : Shoots g x u) (hg : OnStage g) (ht : t ∈ band) (v : V 2) :
    u.D t *ᵥ v = 0 → u.P t *ᵥ v = 0 → v = 0 :=
  h.jacobi.rank band_conn (h.ray.tick_cont hg) (h.ray.tide_cont hg) h.level_mem h.P_one ht

lemma Shoots.lagrangian (h : Shoots g x u) (hg : OnStage g) (ht : t ∈ band) :
    ((u.D t)ᵀ * u.P t).IsSymm :=
  h.jacobi.lagrangian (convex_Icc ..) (fun _ hv => tide_symm hg (h.ray.level_mem hv))
    h.level_mem h.D_zero ht

/-! ### Pencils restricted to a coordinate chart -/

/-- A Pencil's data as seen in a panel. -/
structure Arc where
  z : ℝ → State
  affine : ℝ → ℝ
  D : ℝ → Screen
  P : ℝ → Screen

abbrev Arc.lap (b : Arc) (t : ℝ) := lapse (b.z t).2

/-- Coordinate equations in a panel. -/
structure Coasts (a : G) (s : Set ℝ) (b : Arc) : Prop where
  flight : Flight a s b.z
  valid : ∀ t ∈ s, Valid a (b.z t)
  time : ∀ t ∈ s, (b.z t).1 0 = t
  clock : Rate s b.affine b.lap
  jacobi : Jacobi s b.lap (tidal a ∘ b.z) b.D b.P

/-- Vertex initial conditions. -/
structure Vertex (b : Arc) (t : ℝ) : Prop where
  affine_zero : b.affine t = 0
  D_zero : b.D t = 0
  P_one : b.P t = 1

def view (i : Disk Y) (u : Pencil Y) : Arc :=
  ⟨see i ∘ u.r, u.affine, u.D, u.P⟩

lemma Shoots.coasts (h : Shoots g x u) (hg : OnStage g) (hs : s ⊆ band)
    (hi : ∀ t ∈ s, Inside i (u.r t)) : Coasts (formula g i) s (view i u) where
  flight := h.ray.flight hg hs hi
  valid _ ht := h.ray.see_valid (hs ht) (hi _ ht)
  time _ ht := (see_time ..).trans (h.ray.level_eq _ (hs ht))
  clock := (h.clock.mono hs).eq fun _ ht => (hi _ ht).tick
  jacobi := (h.jacobi.mono hs).eqn (fun _ ht => (hi _ ht).tick)
    (fun _ ht => h.ray.see_tide hg (hs ht) (hi _ ht))

omit [CurvatureAPI]

lemma Shoots.vertex (h : Shoots g x u) : Vertex (view i u) (level x) :=
  ⟨h.affine_zero, h.D_zero, h.P_one⟩

lemma Shoots.here_start {z : State} (h : Shoots g (here i z) u) :
    u.r (z.1 0) = here i z := here_time i z ▸ h.start

lemma Shoots.here_vertex {z : State} (h : Shoots g (here i z) u) :
    Vertex (view i u) (z.1 0) := here_time i z ▸ h.vertex

end Shoots

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
