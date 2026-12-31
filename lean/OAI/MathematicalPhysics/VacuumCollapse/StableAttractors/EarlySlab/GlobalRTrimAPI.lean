module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueSeamModels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRFoldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLGeom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRelative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import Mathlib.Analysis.Calculus.LocalExtr.Basic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The trim, fold, and fold data

Near the seam `μ` is temporal. Use `foldCoord`, `unfoldCoord`; immediately below `μ=0`, through the horizon, is the
trimmed set (where τ ≥ 0). The fold continues smoothly into the
initial surface itself. Thanks to this tangency the trim has a cusp,
but it is still the closure of its interior.

For the regularity and constraints we also use fold data extending
further (z past the horizon, or past the cusp).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab

set_option autoImplicit false
public section
noncomputable section

open Global.Q Cyl Set Filter Topology
open scoped Accelerate FastAdditive

variable {E : EarlySlab} {θ z x : X 3} {y : X 4}

-- begin internal

private theorem nice_pos (hz : Fold.s z ∈ Ioo (-0.95) 0.02) : 0 < len z :=
  Fold.len_pos_of_s (lt_trans (by norm_num) hz.1)

private theorem ramp_lt {s b : ℝ} (hb : Fold.width < b) (hs : s < b) : Fold.ramp s < b := by
  rcases le_total s Fold.width with h | h
  · exact lt_of_le_of_lt (Fold.ramp_le_width h) hb
  · exact lt_of_eq_of_lt (Fold.ramp_eq_self.mpr h) hs

-- end internal

/-- We use this where s ∈ [-.9,.01]; stated on a slightly
larger interval so we have a neighborhood there. -/
theorem early_zone (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    Fold.early z ∈ zone := /-impl-/ by
  have hp := nice_pos hz
  have hτ : Fold.tau z < 0.95 := ramp_lt (by norm_num [Fold.width]) (neg_lt.mp hz.1)
  have ht : Fold.t z < 0.49 := calc
    _ < Fold.r0 + 0.02 := by unfold Fold.t; gcongr; exact ramp_lt (by norm_num [Fold.width]) hz.2
    _ = _ := by norm_num [Fold.r0]
  exact ⟨by rw [Fold.early_zero]; exact Fold.tau_nonneg z,
    by rw [Fold.t_early hp]; exact ht,
    by rw [Fold.rad_early hp, Fold.r]; exact (add_lt_add ht hτ).trans (by norm_num)⟩

theorem sEdge_reg {k : ℕ∞} (hr : CAt k E.horizon (X.cons Fold.r0 θ)) :
    CAt k E.sEdge θ := /-impl-/
  contDiffAt_const.sub (contDiffAt_const.sub (hr.comp θ
    (X.contDiff_cons.contDiffAt.comp θ (contDiffAt_const.prodMk contDiffAt_id))))

-- begin internal

private theorem trim_mk (h0 : 0 ≤ y 0) (hm : μ y < 0) (hg : 0 ≤ E.gap y) :
    y ∈ E.trimSet :=
  ⟨h0, hm.le, le_of_not_ge (fun hs => (ne_of_lt (hm.trans_le h0)) (Fold.height_eq_right.mpr hs)),
    hg⟩

-- end internal

theorem trim_of_neg (hy : y ∈ E.throughSet) (hm : μ y < 0) : y ∈ E.trimSet := /-impl-/
  trim_mk hy.1.1 hm hy.2

theorem strip_sub_trim (E : EarlySlab) : E.stripSet ⊆ E.trimSet := /-impl-/ by
  rintro y ⟨h0, ht, hg⟩
  have hm : μ y < 0 := lt_of_le_of_lt (Fold.height_le_left ..)
    (sub_neg.mpr (lt_trans ht (by norm_num [Fold.r0])))
  exact trim_mk h0 hm hg

theorem zone_above (hy : y ∈ zone) :
    ∀ᶠ z in 𝓝 y, 0 ≤ μ z → z ∈ zone := /-impl-/ by
  filter_upwards [zone_iff hy] with z hz gm
  exact hz.mpr (gm.trans (Fold.height_le_right ..))

-- begin internal

private theorem t_le (hm : μ y ≤ 0) (hs : sCoord y ≤ Fold.width) :
    t y ≤ Fold.r0 + Fold.width :=
  sub_le_iff_le_add'.mp ((sub_nonpos.mp hm).trans (Fold.ramp_le_width hs))

-- end internal

theorem trim_time (hy : y ∈ E.trimSet) : t y ≤ Fold.r0 + Fold.width := /-impl-/
  t_le hy.2.1 hy.2.2.1

namespace Regular

variable (h : E.Regular)
include h

/-! ### Face and seam -/

theorem sEdge_bound (θ : X 3) : E.sEdge θ ∈ Ioo (-0.79) (-0.77) := /-impl-/ by
  have ht : Fold.r0 ≤ 0.49 := by norm_num [Fold.r0]
  obtain ⟨hl, hr⟩ := h.cap_range ht θ
  unfold sEdge
  exact ⟨lt_of_le_of_lt (by norm_num [Fold.r0]) (sub_lt_sub_left hr _),
    (sub_lt_sub_left hl _).trans_le (by norm_num [Fold.r0])⟩

theorem sEdge_reg (hθ : 0 < len θ) : CAt 100 E.sEdge θ := /-impl-/ by
  refine EarlySlab.sEdge_reg (h.null.reg _ ?_ ?_)
  · rw [X.cons_zero]
    exact show Fold.r0 ≤ 0.49 by norm_num [Fold.r0]
  · rw [rad, X.tail_cons]
    exact hθ

theorem face_bound (hz : z ∈ E.face) : -0.79 < Fold.s z := /-impl-/
  (h.sEdge_bound (ang z)).1.trans_le hz

theorem face_pos (hz : z ∈ E.face) : 0 < len z := /-impl-/
  Fold.len_pos_of_s (lt_trans (by norm_num) (h.face_bound hz))

theorem seam_pos (hz : z ∈ E.seam) : 0 < len z := /-impl-/ h.face_pos hz.1

theorem mem_face (hz : -0.77 ≤ Fold.s z) : z ∈ E.face := /-impl-/
  (h.sEdge_bound (ang z)).2.le.trans hz

-- begin internal

private theorem edge_cont (hp : 0 < len z) : ContinuousAt (E.sEdge ∘ ang) z := by
  have ne := len_pos.mp hp
  exact (h.sEdge_reg (by rw [len_ang ne]; exact one_pos)).continuousAt.comp
    (contDiffAt_ang (k := 1) ne).continuousAt

-- end internal

theorem interior_face (hz : E.sEdge (ang z) < Fold.s z) :
    z ∈ interior E.face := /-impl-/ by
  have hp := h.face_pos (show z ∈ E.face from hz.le)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(h.edge_cont hp).eventually_lt Fold.continuous_s.continuousAt hz] with w hw
  exact hw.le

theorem closed_face : IsClosed E.face := /-impl-/ by
  have hp : ∀ w ∈ closure E.face, 0 < len w := by
    have hlo : closure E.face ⊆ {w | -0.79 ≤ Fold.s w} :=
      closure_minimal (fun _ hw => (h.face_bound hw).le)
        (isClosed_le continuous_const Fold.continuous_s)
    exact fun _ hw => Fold.len_pos_of_s (lt_of_lt_of_le (by norm_num) (show _ ≤ _ from hlo hw))
  have hc : ContinuousOn (E.sEdge ∘ ang) (closure E.face) :=
    fun w hw => (h.edge_cont (hp w hw)).continuousWithinAt
  exact isClosed_of_closure_subset (le_on_closure (fun _ hw => hw)
    hc Fold.continuous_s.continuousOn)

theorem compact_seam : IsCompact E.seam := /-impl-/ by
  apply (isCompact_len_le 3 (Fold.width + 2)).of_isClosed_subset
  · exact h.closed_face.inter (isClosed_le Fold.continuous_s continuous_const)
  exact fun _ hw => sub_le_iff_le_add.mp hw.2

theorem seam_closure (hz : z ∈ E.seam) :
    z ∈ closure {w | E.sEdge (ang w) < Fold.s w ∧ Fold.s w < Fold.width} := /-impl-/ by
  let f (s : ℝ) := (2 + s) • ang z
  have hf : Continuous f := (continuous_const.add continuous_id').smul continuous_const
  have he : f (Fold.s z) = z := by
    unfold f
    rw [Fold.s, add_sub_cancel, len_smul_ang]
  let I := Ioo (E.sEdge (ang z)) Fold.width
  obtain ⟨hl, hr⟩ := h.sEdge_bound (ang z)
  have hc : Fold.s z ∈ closure I := by
    unfold I
    rw [closure_Ioo (ne_of_lt (lt_trans hr (by norm_num [Fold.width])))]
    exact hz
  rw [← he]
  refine MapsTo.closure ?_ hf hc
  rintro s ⟨ha, hb⟩
  have hp : 0 < 2 + s := neg_lt_iff_pos_add'.mp (lt_trans (by norm_num) (hl.trans ha))
  have hs : Fold.s (f s) = s := by
    unfold f
    rw [Fold.s, Fold.len_radial hp.le (h.seam_pos hz), add_sub_cancel_left]
  constructor
  · rw [hs]
    unfold f
    rwa [ang_smul hp, ang_ang]
  · rwa [hs]

theorem thick_seam : Thick E.seam := /-impl-/ by
  intro z hz
  refine closure_mono ?_ (h.seam_closure hz)
  rintro w ⟨hw, hs⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp (h.interior_face hw),
    Fold.continuous_s.continuousAt.eventually (gt_mem_nhds hs)]
    with u hu hs using ⟨hu, hs.le⟩

theorem thick_face : Thick E.face := /-impl-/ by
  intro z hz
  rcases le_or_gt (Fold.s z) Fold.width with hs | hs
  · exact closure_mono (interior_mono (fun _ hw => hw.1)) (h.thick_seam ⟨hz, hs⟩)
  exact subset_closure (h.interior_face ((h.sEdge_bound _).2.trans
    (lt_trans (by norm_num [Fold.width]) hs)))

/-! ### Trimming -/

-- begin internal

omit h in
private theorem cut_lt : Fold.r0 + Fold.width < 0.49 := by norm_num [Fold.r0, Fold.width]

-- end internal

theorem trim_initial :
    X.cons 0 x ∈ E.trimSet ↔ len x ≤ Fold.r0 + Fold.width := /-impl-/ by
  let y := X.cons 0 x
  have e0 : y 0 = 0 := X.cons_zero _ _
  have et : t y = len x := by rw [t_cons, sub_zero]
  refine ⟨fun hy => et ▸ trim_time hy, fun hx => ?_⟩
  have hs : sCoord y ≤ Fold.width := by rw [sCoord, et, e0, sub_zero, sub_le_iff_le_add']; exact hx
  exact ⟨e0.ge, (Fold.height_le_right ..).trans e0.le, hs,
    (h.through_initial.mpr (lt_of_le_of_lt hx cut_lt)).2⟩

-- begin internal

private theorem gap_sign (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    (z ∈ E.face ↔ 0 ≤ E.gap (Fold.early z)) ∧
    (E.sEdge (ang z) = Fold.s z ↔ E.gap (Fold.early z) = 0) := by
  change (_ ≤ Fold.s z ↔ _) ∧ _
  have hp := nice_pos hz
  rcases le_or_gt (Fold.s z) (-Fold.width) with hs | hs
  · have ht := Fold.t_eq.mpr hs
    have er : Fold.r z = Fold.r0 - Fold.s z := by
      rw [Fold.r, ← Fold.t_tau, ht]
      abel
    have he : E.gap (Fold.early z) = Fold.s z - E.sEdge (ang z) := by
      rw [gap, Fold.rad_early hp, ite_eq_left (Fold.r_pos z), Fold.t_early hp, ht, Fold.ang_early,
        er, sEdge]
      abel
    rw [he, sub_nonneg, sub_eq_zero]
    exact ⟨Iff.rfl, eq_comm⟩
  · have hl := (h.sEdge_bound (ang z)).2.trans (lt_trans (by norm_num [Fold.width]) hs)
    have ht := (early_zone hz).2.1.le
    have hr : rad (Fold.early z) ≤ 1.24 := by
      rw [Fold.t_early hp] at ht
      rw [Fold.rad_early hp, Fold.r]
      have hu : Fold.tau z ≤ 0.005 := Fold.ramp_le_width (neg_lt.mp hs).le
      exact (add_le_add ht hu).trans (by norm_num)
    have hg := h.gap_pos ht hr
    exact ⟨iff_of_true hl.le hg.le, iff_of_false hl.ne hg.ne'⟩

-- end internal

theorem face_gap (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    z ∈ E.face ↔ 0 ≤ E.gap (Fold.early z) := /-impl-/ (h.gap_sign hz).1

theorem edge_gap (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    E.sEdge (ang z) = Fold.s z ↔ E.gap (Fold.early z) = 0 := /-impl-/ (h.gap_sign hz).2

-- begin internal

private theorem seam_nice (hz : z ∈ E.seam) : Fold.s z ∈ Ioo (-0.95) 0.02 :=
  ⟨lt_trans (by norm_num) (h.face_bound hz.1),
    hz.2.trans_lt (by norm_num [Fold.width])⟩

-- end internal

theorem seam_maps : MapsTo Fold.early E.seam E.trimSet := /-impl-/ by
  intro z hz
  have hp := h.seam_pos hz
  exact ⟨(early_zone (h.seam_nice hz)).1, (μ_early hp).le, (sCoord_early hp).le.trans hz.2,
    (h.face_gap (h.seam_nice hz)).mp hz.1⟩

theorem trim_sub : E.trimSet ⊆ E.throughSet := /-impl-/ by
  intro y hy
  have ht := (trim_time hy).trans_lt cut_lt
  have hg := hy.2.2.2
  exact ⟨⟨hy.1, ht, (h.rad_lt ht.le hg).trans (by norm_num)⟩, hg⟩

/-- The trim is cut at `μ=0`; the whole zero set in the trim is exactly
the seam, an image of a compact piece of the fold. -/
theorem mem_seam_iff : y ∈ Fold.early '' E.seam ↔ y ∈ E.trimSet ∧ μ y = 0 := /-impl-/ by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨h.seam_maps hz, μ_early (h.seam_pos hz)⟩
  rintro ⟨hy, hm⟩
  have ht : 0.47 ≤ t y := sub_nonneg.mp (hm.ge.trans (Fold.height_le_left ..))
  have hr := h.rad_lt ((trim_time hy).trans cut_lt.le) hy.2.2.2
  have rp : 0 < rad y := hy.1.trans_lt (sub_pos.mp (lt_of_lt_of_le (by norm_num) ht))
  have hl : -0.95 < sCoord y := by
    unfold sCoord t Fold.r0
    unfold t at ht
    linarith only [ht, hr]
  have hl' : -2 < sCoord y := lt_trans (by norm_num) hl
  have e := unfold_fold rp hl'
  rw [foldCoord, hm, unfoldCoord_cons] at e
  have es := label_s rp hl'
  have hs := es.le.trans hy.2.2.1
  refine ⟨label y, ⟨(h.face_gap ?_).mpr (by rw [e]; exact hy.2.2.2), hs⟩, e⟩
  exact ⟨hl.trans_eq es.symm, hs.trans_lt (by norm_num [Fold.width])⟩

theorem isClosed_trim : IsClosed E.trimSet := /-impl-/ by
  let s := ({y : X 4 | 0 ≤ y 0} ∩ ({y | μ y ≤ 0} ∩ {y | sCoord y ≤ Fold.width}))
  have hs : IsClosed s := (isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le continuous_μ continuous_const).inter
      (isClosed_le continuous_sCoord continuous_const))
  have sub : E.trimSet ⊆ s := fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨h0, hm, hs⟩ := closure_minimal sub hs hy
  exact ⟨h0, hm, hs, h.gap_closure ((t_le hm hs).trans cut_lt.le) (closure_mono h.trim_sub hy)⟩

theorem trim_open : RelOpen E.throughSet {y ∈ E.trimSet | μ y < 0} := /-impl-/ by
  refine ⟨fun _ hy => h.trim_sub hy.1, fun y hy => ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (continuous_μ.continuousAt.eventually (gt_mem_nhds hy.2)), self_mem_nhdsWithin]
    with z hm hz using ⟨trim_of_neg hz hm, hm⟩

theorem seam_emb : RelClosedEmbedding E.seam E.trimSet Fold.early := /-impl-/ by
  refine .of_compact h.compact_seam h.seam_maps (fun z hz => ?_) ?_
  · exact (Fold.early_reg (h.seam_pos hz)).continuousAt.continuousWithinAt
  · intro z hz w hw e
    rw [← label_early (h.seam_pos hz), e, label_early (h.seam_pos hw)]

-- begin internal
/- On the strict part of the seam we have positive gap and positive
initial time. Thus in a neighborhood we are in the trim at any point
of negative μ. Use the fold chart. -/

private theorem seam_dense (he : E.sEdge (ang z) < Fold.s z) (hs : Fold.s z < Fold.width) :
    Fold.early z ∈ closure {y ∈ E.trimSet | μ y < 0} := by
  have hz : z ∈ E.seam := ⟨he.le, hs.le⟩
  have hp := h.seam_pos hz
  have gy := h.trim_sub (h.seam_maps hz)
  have hg : 0 < E.gap (Fold.early z) := lt_of_le_of_ne gy.2
    (Ne.symm fun e => he.ne ((h.edge_gap (h.seam_nice hz)).mpr e))
  have h0 : 0 < Fold.early z 0 := by
    rw [Fold.early_zero]
    exact lt_of_le_of_ne (Fold.tau_nonneg z) (fun e => hs.not_ge (Fold.tau_eq_zero.mp e.symm))
  let l := 𝓝[<] (0 : ℝ)
  have hf : Tendsto (fun a => X.cons a z) l (𝓝 (X.cons 0 z)) :=
    (X.continuous_cons.comp (continuous_id'.prodMk continuous_const)).continuousAt.mono_left
      nhdsWithin_le_nhds
  let g (a : ℝ) := unfoldCoord (X.cons a z)
  have hr : 0 < rad (X.cons 0 z) := by rw [rad, X.tail_cons]; exact hp
  have hl : Tendsto g l (𝓝 (Fold.early z)) := by
    rw [← unfoldCoord_cons]
    exact (unfoldCoord_reg hr).continuousAt.tendsto.comp hf
  apply mem_closure_of_tendsto hl
  filter_upwards [show ∀ᶠ a in l, a < 0 from self_mem_nhdsWithin,
    hf.eventually (right_fold hp), hl.eventually (h.eventually_gap_pos gy.1.2.1 hg),
    hl.eventually ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds h0))]
    with a ha he hg h0
  change foldCoord (g a) = X.cons a z at he
  have em := congrFun he 0
  rw [foldCoord, X.cons_zero, X.cons_zero] at em
  exact ⟨trim_mk h0.le (em.trans_lt ha) hg.le, em.trans_lt ha⟩

-- end internal

/-- Despite the cusp, the trim is thick: in the seam reduce to
strict seam labels by closure, then to negative μ points by closure. -/
theorem trim_thick : Thick E.trimSet := /-impl-/ by
  have hth := h.through_thick.relOpen h.trim_open
  refine hth.sandwich (fun _ hy => hy.1) ?_
  intro y hy
  rcases hy.2.1.lt_or_eq with hm | hm
  · exact subset_closure ⟨hy, hm⟩
  · obtain ⟨z, hz, rfl⟩ := h.mem_seam_iff.mpr ⟨hy, hm⟩
    have hc := (Fold.early_reg (h.seam_pos hz)).continuousAt
    refine closure_minimal ?_ isClosed_closure (mem_closure_image hc (h.seam_closure hz))
    rintro _ ⟨w, hw, rfl⟩
    exact h.seam_dense hw.1 hw.2

theorem trim_regular : E.trim.Regular 40 := /-impl-/
  h.regular_sub (h.trim_sub.trans h.through_closed.1) h.trim_thick (by decide)

theorem trim_lc : E.trim.LC := /-impl-/ by
  intro y _
  obtain ⟨K, hk, hc⟩ := exists_compact_mem_nhds (y : X 4)
  exact ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds hc) self_mem_nhdsWithin,
    inter_subset_right, hk.inter_right h.isClosed_trim⟩

end Regular

/-! ### Induced data -/

theorem pd_head (y : X 4) : (fun i => pd i (· 0) y) = dtCov := /-impl-/ by
  funext i
  rw [pd, (hasFDerivAt_apply 0 y).fderiv, ContinuousLinearMap.proj_apply, axis_pi]
  simp only [dtCov, Pi.single_apply, eq_comm]

theorem mix_time {g : Mat 4} {τ u v : X 4} {b : ℝ} (h : Oriented g τ) (hb : b ∈ Icc 0 1)
    (hu : b < 1 → IsTime g τ u) (hv : 0 < b → IsTime g τ v) :
    IsTime g τ ((1 - b) • u + b • v) := /-impl-/ by
  rcases hb.1.eq_or_lt with rfl | hl
  · simpa using hu zero_lt_one
  rcases hb.2.eq_or_lt with rfl | hr
  · simpa using hv zero_lt_one
  exact h.isTime_add ((hu hr).smul (sub_pos.mpr hr)) ((hv hl).smul hl)

namespace Regular

variable (h : E.Regular)
include h

/-- The rounded fold defining function is temporal: on `r≥.45`
we have temporal t; the rounding only uses τ when in the inner
region where it's temporal too. -/
theorem μ_time (hy : y ∈ zone) (hr : 0.45 ≤ rad y) :
    IsTime (E.g y) (orient y) (fun i => pd i μ y) := /-impl-/ by
  let b := deriv Fold.ramp (sCoord y)
  have em : (fun i => pd i μ y) = (1 - b) • (fun i => pd i t y) + b • dtCov := by
    rw [← pd_head y]
    funext i
    unfold pd μ
    have rp : 0 < rad y := lt_of_lt_of_le (by norm_num) hr
    rw [Fold.fderiv_height ((t_reg rp).differentiableAt (by simp))
      (hasFDerivAt_apply 0 y).differentiableAt]
    rfl
  rw [em]
  have p := h.useAt hy
  refine mix_time p.oriented (Fold.deriv_ramp_mem _) (fun _ => p.time_t hr) (fun hb => ?_)
  refine p.time_inner (le_of_not_gt fun hr' => hb.ne' ?_)
  have ht : rad y - y 0 < 0.49 := hy.2.1
  have hs : sCoord y ≤ -Fold.width := by
    unfold sCoord t Fold.r0 Fold.width
    linarith only [ht, hr']
  exact IsLocalMin.deriv_eq_zero (.of_forall fun x =>
    (Fold.ramp_eq_zero.mpr hs).le.trans (Fold.ramp_nonneg x))

/-- Fold spacelike: in fold coordinates it's the zero slice, so
has injective tangent map; its tangent space is killed by `dμ`. -/
theorem foldData_pos (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    (E.foldData.1 z).PosDef := /-impl-/ by
  have hp := nice_pos hz
  let y := Fold.early z
  have hy := early_zone hz
  have hr : 0.45 ≤ rad y := le_trans (by norm_num [Fold.r0])
    ((Fold.r_ge z).trans_eq (Fold.rad_early hp).symm)
  have ho := (h.useAt hy).oriented.oriented (h.μ_time hy hr)
  change ((E.g y).pull (jac Fold.early z)).PosDef
  refine ⟨ho.lorentz.symm.pull _, fun v hv => ?_⟩
  have he : foldCoord ∘ Fold.early =ᶠ[𝓝 z] X.cons 0 :=
    (continuous_len.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ => foldCoord_early
  have d := (foldCoord_reg (lt_of_lt_of_le (by norm_num) hr)).differentiableAt (by simp)
  have e : (jac foldCoord y).mv ((jac Fold.early z).mv v) = X.cons 0 v := by
    rw [← Mat.mm_mv, ← jac_comp d ((Fold.early_reg hp).differentiableAt (by simp)),
      jac_congr he, jac_cons_mv]
  have em : (fun i => pd i μ y) = jac foldCoord y 0 := by
    funext i
    rw [show μ = fun x => foldCoord x 0 from funext fun _ => (X.cons_zero ..).symm]
    exact pd_apply i d 0
  rw [Mat.pull_bil]
  apply ho.pos
  · intro ev
    rw [ev, Mat.mv_zero] at e
    exact hv (by rw [← X.tail_cons 0 v, ← e, X.tail_zero])
  · rw [em]
    exact (congrFun e 0).trans (X.cons_zero ..)

theorem foldData_symm (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    (E.foldData.2 z).Symm := /-impl-/
  induced_symm _ ((Fold.early_reg (nice_pos hz)).lower le_top)
    (MetricAt.lower (h.useAt (early_zone hz)).metric (by decide))

-- begin internal

private theorem fold_inner (hz : Fold.s z ∈ Ioo (-0.95) 0.02)
    (hr : rad (Fold.early z) < 0.75) :
    E.foldData.eval z = (induced Fold.early (E.pair .inner)).eval z :=
  induced_congr .rfl ((h.useAt (early_zone hz)).eq_inner (hr.trans (by norm_num)))
    (orient_inner hr.le)

private theorem fold_outer (hz : Fold.s z ∈ Ioo (-0.95) 0.02)
    (hr : 0.5 < rad (Fold.early z)) :
    E.foldData.eval z = (induced (cross .inner ∘ Fold.early) (E.pair .outer)).eval z := by
  have p := h.useAt (early_zone hz)
  have g := p.good_outer hr.le
  symm
  exact induced_postcomp (τ := orient) (τ' := fun _ => dtCov)
    (cross_cAt (lt_trans (by norm_num) hr)) ((Fold.early_reg (nice_pos hz)).lower le_top)
    (MetricAt.lower g.metricAt (by decide)) p.oriented g.temporal (p.eq_outer hr).symm
    (fun v => (p.future_outer hr.le v).mp) (h.foldData_pos hz)

-- end internal

omit h in
/-- Near any early fold point we can work in one cylinder's
coordinates, uniformly across metrics. The inducing map F is
metric-independent; the through-CH condition does involve the slab. -/
theorem fold_model (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    ∃ (s : Side) (F : X 3 → X 4),
      (∀ E : EarlySlab, E.Regular → z ∈ E.face → Through E.horizon s (F z)) ∧
      ∀ᶠ w in 𝓝 z, CAt ⊤ F w ∧ F w ∈ slab (early s) ∧
        ∀ E : EarlySlab, E.Regular →
          E.foldData.eval w = (induced F (E.pair s)).eval w := /-impl-/ by
  have he : ∀ᶠ w in 𝓝 z, Fold.s w ∈ Ioo (-0.95) 0.02 :=
    Fold.continuous_s.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)
  have cr := continuous_rad.continuousAt.comp (Fold.early_reg (nice_pos hz)).continuousAt
  rcases lt_or_ge (rad (Fold.early z)) 0.75 with hr | hr
  · refine ⟨.inner, Fold.early, fun _ _ _ e => (nomatch e), ?_⟩
    filter_upwards [he, cr.eventually (gt_mem_nhds hr)] with w hw hr
    exact ⟨Fold.early_reg (nice_pos hw), ⟨hr.le.trans (by norm_num), (early_zone hw).1⟩,
      fun _ h => h.fold_inner hw hr⟩
  · have hr' : 0.5 < rad (Fold.early z) := lt_of_lt_of_le (by norm_num) hr
    refine ⟨.outer, cross .inner ∘ Fold.early, ?_, ?_⟩
    · intro E h hz' _
      exact (h.gap_cross ((h.useAt (early_zone hz)).radial hr'.le)) ▸ (h.face_gap hz).mp hz'
    filter_upwards [he, cr.eventually (lt_mem_nhds hr')] with w hw hr
    exact ⟨(cross_cAt (lt_trans (by norm_num) hr)).comp w (Fold.early_reg (nice_pos hw)),
      zone_outer (early_zone hw) hr.le, fun _ h => h.fold_outer hw hr⟩

-- begin internal

private theorem model (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    ∃ (s : Side) (F : X 3 → X 4), (z ∈ E.face → Through E.horizon s (F z)) ∧
      (∀ᶠ w in 𝓝 z, CAt ⊤ F w) ∧ (∀ᶠ w in 𝓝 z, F w ∈ slab (early s)) ∧
      E.foldData.1 =ᶠ[𝓝 z] (induced F (E.pair s)).1 ∧
      E.foldData.2 =ᶠ[𝓝 z] (induced F (E.pair s)).2 ∧
      (pullMetric F (E.pair s) z).PosDef := by
  obtain ⟨s, F, ht, hw⟩ := fold_model hz
  have h1 : E.foldData.1 =ᶠ[𝓝 z] (induced F (E.pair s)).1 :=
    hw.mono fun _ hw => congrArg Prod.fst (hw.2.2 E h)
  have hp := h.foldData_pos hz
  rw [h1.eq_of_nhds] at hp
  exact ⟨s, F, ht E h, hw.mono (fun _ h => h.1), hw.mono (fun _ h => h.2.1), h1,
    hw.mono (fun _ hw => congrArg Prod.snd (hw.2.2 E h)), hp⟩

-- end internal

-- begin internal

omit h in
private theorem cont_eval {F : X 3 → X 4} {g : X 4 → Mat 4}
    (hr : CAt ⊤ F z) (hg : TemporalAt 100 g (F z)) (hp : (pullMetric F g z).PosDef) :
    ContinuousAt (induced F g).eval z := by
  obtain ⟨a, b⟩ := induced_reg (k := 99) (τ := fun _ => dtCov) (hr.lower le_top) hg.metricAt
    hg.temporal continuousAt_const hp
  exact a.continuousAt.prodMk b.continuousAt

omit h in
private theorem freq_s (hp : 0 < len z) : ∃ᶠ w in 𝓝 z, Fold.s z < Fold.s w := by
  let f (r : ℝ) := r • ang z
  have hf : Tendsto f (𝓝[>] (len z)) (𝓝 z) :=
    (show Tendsto f (𝓝[>] (len z)) (𝓝 (len z • ang z)) from
      (continuous_id'.smul continuous_const).continuousAt.mono_left nhdsWithin_le_nhds)
      |>.trans_eq (by rw [len_smul_ang])
  intro hn
  obtain ⟨r, hr, ge⟩ := (eventually_mem_nhdsWithin.and (hf.eventually hn)).exists
  apply ge
  rw [Fold.s, Fold.s, sub_lt_sub_iff_right]
  unfold f
  rw [Fold.len_radial (hp.trans hr).le hp]
  exact hr

-- end internal

/-- From tangency onwards the data are just those of the launch
slice, relabelled. By continuity it suffices to match data on the open
set just beyond the tangency, where the surfaces agree as germs up to
relabelling. -/
theorem foldData_eq (lo : Fold.width ≤ Fold.s z) (hi : Fold.s z < 0.02) :
    E.foldData.eval z = (E.data.pull Fold.launch).eval z := /-impl-/ by
  have hz : Fold.s z ∈ Ioo (-0.95) 0.02 := ⟨lt_of_lt_of_le (by norm_num [Fold.width]) lo, hi⟩
  have hp := nice_pos hz
  have hlo : -Fold.r0 < Fold.s z := lt_of_lt_of_le (by norm_num [Fold.width, Fold.r0]) lo
  let x := Fold.launch z
  let F := X.cons 0 ∘ Fold.launch
  have e : Fold.early z = F z := Fold.early_eq lo
  have hx : len x < 0.75 :=
    (Fold.len_launch hlo.le).trans_lt
      ((add_lt_add_right hi Fold.r0).trans (by norm_num [Fold.r0]))
  have hr : rad (Fold.early z) < 0.75 := by
    rw [Fold.early_eq lo, rad, X.tail_cons]
    exact hx
  have g := (h.useAt (early_zone hz)).good_inner (le_trans hr.le (by norm_num))
  have g' : GoodAt 100 (E.pair .inner) (F z) := e ▸ g
  have hd := Fold.det_launch hlo
  have con : CAt ⊤ (X.cons 0) x :=
    X.contDiff_cons.contDiffAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have pos := h.data_pos (le_trans hx.le (by norm_num))
  have reg := Fold.launch_reg hp
  -- RHS: induce along F. LHS: also work in this cylinder.
  have rhs : (induced F (E.pair .inner)).eval z = (E.data.pull Fold.launch).eval z :=
    induced_precomp (τ := fun _ => dtCov) (reg.lower le_top) hd (con.lower le_top)
      (MetricAt.lower g'.metricAt (by decide)) g'.temporal pos
  have lhs := h.fold_inner hz hr
  refine lhs.trans (Eq.trans ?_ rhs)
  -- Each induced pair has positive-definite first slot at z, by
  -- rewriting. Thus each is continuous.
  have hp1 := h.foldData_pos hz
  have hp2 := pos.pull hd
  change (E.foldData.eval z).1.PosDef at hp1
  change ((E.data.pull Fold.launch).eval z).1.PosDef at hp2
  rw [lhs] at hp1
  rw [← rhs] at hp2
  refine tendsto_nhds_unique_of_frequently_eq (cont_eval (Fold.early_reg hp) g hp1)
    (cont_eval (con.comp z reg) g' hp2) ?_
  -- On the open set s > s(z), inducing surface germs coincide.
  refine (freq_s hp).mono fun w hw => induced_congr ?_ .rfl rfl
  filter_upwards [Fold.continuous_s.continuousAt.eventually (lt_mem_nhds hw)]
    with u hu using Fold.early_eq (lo.trans hu.le)

end Regular

namespace Sound

variable {Λ : ℝ} {J : ℕ} (h : E.Sound Λ J)
include h

/-- The induced data attain full regularity, without losing
on restriction, by the spacelike trace hypothesis in `Sound`. -/
theorem foldData_hAt (hJ : 100 ≤ J) (hz : Fold.s z ∈ Ioo (-0.95) 0.02) :
    HAt J E.foldData.1 z ∧ HAt (J-1) E.foldData.2 z := /-impl-/ by
  obtain ⟨s, F, -, hr, hs, e1, e2, hp⟩ := h.model hz
  have g := h.good.good s _ hs.self_of_nhds
  obtain ⟨a, b⟩ := h.trace s F z hr.self_of_nhds hp hs
  rw [← hlAt_coe] at a
  have pd' (i) : HLAt ((J : ℕ∞)-1) (pd i (E.pair s) ∘ F) z := by
    exact_mod_cast hlAt_coe.mpr (b i)
  have hf : HLAt ((J : ℕ∞)+1) F z := hlAt_of_cAt (hr.mono fun _ h => h.lower le_top)
  obtain ⟨f1, f2⟩ := hlAt_induced (τ := fun _ => dtCov) (by norm_cast; omega) hf a pd'
    (MetricAt.lower g.metricAt (by decide)) g.temporal continuousAt_const hp
  refine ⟨hlAt_coe.mp (f1.congr e1), hlAt_coe.mp ?_⟩
  exact_mod_cast f2.congr e2

theorem foldData_constraints (hz : z ∈ E.face) (hi : Fold.s z < 0.02) :
    ConstraintsAt Λ E.foldData.1 E.foldData.2 z := /-impl-/ by
  have hw : Fold.s z ∈ Ioo (-0.95) 0.02 := ⟨lt_trans (by norm_num) (h.face_bound hz), hi⟩
  obtain ⟨s, F, ht, hr, hs, e1, e2, hp⟩ := h.model hw
  have g := h.good.good s _ hs.self_of_nhds
  have c := induced_constraints (τ := fun _ => dtCov) (hr.self_of_nhds.lower le_top)
    (MetricAt.lower g.metricAt (by decide)) g.temporal continuousAt_const hp
    (h.vac s _ hs.self_of_nhds (ht hz))
  exact c.congr e1 e2

end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab
