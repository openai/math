module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APILens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APICalibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra

/-!
# Compact cores: geometry and calibration curves

* Basics for the geometry in Primer, Blend, Pier.
* Degree statements for frame quantities along calibration curves
  (these require no equations or differentiability hypotheses).
* ODE identities on calibration curves (`Rig.Wheel`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Cartan
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Elementary

variable {k j : ℕ∞ω} {m : Model} {f : Rig} {l : Sleeve}
variable {c p q : V 4} {x : V 3} {r s t u : ℝ}

namespace Rig

lemma Regular.of_le (h : f.Regular k p) (hj : j ≤ k) : f.Regular j p :=
  { h with cd_raw := h.cd_raw.of_le hj, cd_B := h.cd_B.of_le hj }

lemma Exact.of_le (h : f.Exact k p) (hj : j ≤ k) : f.Exact j p :=
  ⟨h.toRegular.of_le hj, h.exact_⟩

/-! ## Common field regularity -/

lemma Regular.cd_A (h : f.Regular k p) : ContDiffAt ℝ k f.A p :=
  CEFE.cd_rawconn h.cd_raw

lemma Regular.cd_g (h : f.Regular k p) : ContDiffAt ℝ k f.g p :=
  CEFE.cd_rawmetric h.cd_raw

lemma Regular.cd_I (h : f.Regular k p) : ContDiffAt ℝ k f.I p :=
  CEFE.cd_rawTr h.cd_raw

lemma Regular.cd_Ω (h : f.Regular k p) : ContDiffAt ℝ k f.Ω p :=
  CEFE.cd_rawIΩ h.cd_raw

lemma Regular.cd_grad (h : f.Regular k p) (hj : j + 1 ≤ k) : ContDiffAt ℝ j f.grad p :=
  ((h.cd_g.of_le (le_self_add.trans hj)).matrix_inv h.sliced.det_ne).matrix_mulVec
    (contDiffAt_pi.mpr fun i => h.cd_Ω.pd i hj)

lemma metric_A (f : Rig) (p) : metric (f.A p) = f.g p :=
  CEFE.Raw.metric_conn (f.raw p)

lemma Regular.e_B (h : f.Regular k p) : e (f.B p) = e (f.A p) :=
  funext h.same_e

lemma Regular.coframe_B (h : f.Regular k p) : coframe (f.B p) = coframe (f.A p) := by
  rw [coframe, coframe, h.e_B]

lemma Regular.metric_B (h : f.Regular k p) : metric (f.B p) = f.g p := by
  rw [← metric_A, metric, metric, h.e_B]

lemma Regular.good_A (h : f.Regular k p) : Good (f.A p) where
  sk := CEFE.Raw.skew_conn (f.raw p)
  det := f.metric_A p ▸ h.sliced.det_ne

lemma Regular.good_B (h : f.Regular k p) : Good (f.B p) where
  sk := h.skew
  det := h.metric_B ▸ h.sliced.det_ne

lemma Regular.det_coframe_A (h : f.Regular k p) : (coframe (f.A p)).det ≠ 0 :=
  h.good_A.det_coframe

lemma Regular.det_coframe_B (h : f.Regular k p) : (coframe (f.B p)).det ≠ 0 :=
  h.good_B.det_coframe

end Rig

namespace Sleeve

lemma Regular.of_le (h : l.Regular k q) (hj : j ≤ k) : l.Regular j q :=
  ⟨h.cd_map.of_le hj, h.cd_factor.of_le hj, h.pos⟩

lemma Gauge.of_le (h : l.Gauge f k q) (hj : j ≤ k) : l.Gauge f j q :=
  ⟨h.toRegular.of_le hj, h.scale, h.value⟩

lemma Active.of_le (h : l.Active f k c) (hj : j ≤ k) : l.Active f j c :=
  ⟨h.1, h.2.1, fun t ht =>
    (h.2.2 t ht).mono fun _ ⟨a, b⟩ => ⟨a.of_le hj, b.of_le hj⟩⟩

/-! ## The two clocks -/

lemma ret_one (l : Sleeve) : l.ret 1 = l.early := by simp [ret]

lemma tick_early (l : Sleeve) : l.tick l.early = 1 := by simp [tick]

lemma ret_tick (l : Sleeve) (u) : l.ret (l.tick u) = u := by
  unfold ret tick
  rw [inv_inv]
  abel

lemma tick_ret (l : Sleeve) (s) : l.tick (l.ret s) = s := by
  unfold tick ret
  rw [show l.early - 1 + s⁻¹ - l.early + 1 = s⁻¹ by abel, inv_inv]

variable (l)

lemma tick_pos : 0 < l.tick u ↔ l.early - 1 < u := by
  rw [tick, inv_pos, ← sub_pos (b := l.early - 1)]
  rw [sub_sub_eq_add_sub, add_sub_right_comm]

lemma ret_lt_ret (ht : 0 < t) (hs : 0 < s) : l.ret t < l.ret s ↔ s < t := by
  rw [ret, ret, add_lt_add_iff_left, inv_lt_inv₀ ht hs]

lemma ret_le_ret (ht : 0 < t) (hs : 0 < s) : l.ret t ≤ l.ret s ↔ s ≤ t :=
  le_iff_le_iff_lt_iff_lt.mpr (l.ret_lt_ret hs ht)

lemma early_le_ret (hs : 0 < s) : l.early ≤ l.ret s ↔ s ≤ 1 :=
  l.ret_one ▸ ret_le_ret (l := l) zero_lt_one hs

lemma cd_ret (hs : s ≠ 0) : ContDiffAt ℝ k l.ret s :=
  contDiffAt_const.add (contDiffAt_id.inv hs)

lemma cd_tick (hu : l.early - 1 < u) : ContDiffAt ℝ k l.tick u :=
  ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const).inv
    (show u - l.early + 1 ≠ 0 from (inv_pos.mp (l.tick_pos.mpr hu)).ne')

lemma deriv_tick (hu : l.early - 1 < u) : HasDerivAt l.tick (-(l.tick u ^ 2)) u := by
  have hpos : (u - l.early + 1) ≠ 0 := (inv_pos.mp (l.tick_pos.mpr hu)).ne'
  simpa only [tick, neg_div, one_div, inv_pow] using!
    (((hasDerivAt_id' u).sub_const l.early).add_const 1).inv hpos

/-! ### Sleeve plot -/

lemma rim_eq (x) : l.rim x = tx l.early (dir x) := by
  rw [rim, plot, add_zero, one_smul]

lemma rim_dir (x) : l.rim (dir x) = l.rim x := by
  rw [rim_eq, rim_eq, dir_dir]

lemma rim_smul (hr : 0 < r) (x) : l.rim (r • x) = l.rim x := by
  rw [rim_eq, rim_eq, dir_smul hr]

lemma cd_rim (hx : x ≠ 0) : ContDiffAt ℝ k l.rim x := by
  rw [funext l.rim_eq]
  exact contDiffAt_const.tx (contDiffAt_dir hx)

end Sleeve

lemma plot_zero (u : ℝ) (x) : plot u 0 x = tx u (dir x) := by
  rw [plot, add_zero, one_smul]

lemma continuous_zed : Continuous zed :=
  (continuous_rad.comp continuous_sp).sub continuous_const

lemma zed_plot (hx : x ≠ 0) (hr : 0 ≤ 1 + r) (u) : zed (plot u r x) = r := by
  rw [zed, plot, sp_tx, rad_smul, abs_of_nonneg hr, rad_dir hx, mul_one, add_sub_cancel_left]

lemma Sleeve.zed_rim (l : Sleeve) (hx : x ≠ 0) : zed (l.rim x) = 0 :=
  zed_plot hx (by rw [add_zero]; exact zero_le_one) _

lemma plot_zed (q : V 4) : plot (q 0) (zed q) (sp q) = q := by
  rw [plot, zed, add_sub_cancel, rad_smul_dir, tx_sp]

lemma cd_plot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E}
    {u r : E → ℝ} {x : E → V 3} (hu : ContDiffAt ℝ k u e) (hr : ContDiffAt ℝ k r e)
    (hx : ContDiffAt ℝ k x e) (hne : x e ≠ 0) :
    ContDiffAt ℝ k (fun a => plot (u a) (r a) (x a)) e :=
  hu.tx ((contDiffAt_const.add hr).smul ((contDiffAt_dir hne).comp e hx))

lemma Sleeve.Gauge.Ω_zero (h : l.Gauge f k q) (hz : zed q = 0) : f.Ω (l.map q) = 0 :=
  (mul_eq_zero.mp (h.scale.trans hz)).resolve_left h.pos.ne'

lemma Sleeve.collar_mono (l : Sleeve) (h : r ≤ s) : l.Collar r ⊆ l.Collar s :=
  fun _ hq => ⟨hq.1.trans_le h, hq.2.trans_le h⟩

lemma Sleeve.isOpen_collar (l : Sleeve) (r) : IsOpen (l.Collar r) :=
  (isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_zed.abs continuous_const)

lemma Sleeve.rim_mem_collar (l : Sleeve) (hx : x ≠ 0) (hr : 0 < r) : l.rim x ∈ l.Collar r :=
  ⟨by simpa only [rim_eq, tx_zero, sub_self, abs_zero],
   by simpa only [l.zed_rim hx, abs_zero]⟩

/-! ## Model geometry -/

namespace Model

lemma Valid.of_le (h : m.Valid k) (hj : j ≤ k) (lo : 8 ≤ j) : m.Valid j :=
  { h with
    low := lo
    high := hj.trans h.high
    exact_ := fun hp => (h.exact_ hp).mono fun _ e => e.of_le hj
    cd_w := fun hp hw => (h.cd_w hp hw).mono fun _ cd => cd.of_le hj
    sleeve := fun hx => (h.sleeve hx).mono fun _ ⟨g, s⟩ => ⟨g.of_le hj, s⟩ }

lemma Margin.of_le (h : m.Margin k c) (hj : j ≤ k) : m.Margin j c :=
  { h with cd := h.cd.of_le hj, field := h.field.of_le hj }

lemma Margin.cd_pos (h : m.Margin k c) : ContDiffAt ℝ k m.line.pos c := h.cd.fst
lemma Margin.cd_lam (h : m.Margin k c) : ContDiffAt ℝ k m.line.lam c := h.cd.snd.fst
lemma Margin.cd_vel (h : m.Margin k c) : ContDiffAt ℝ k m.line.vel c := h.cd.snd.snd

lemma Coast.of_le (h : m.Coast k) (hj : j ≤ k) : m.Coast j :=
  { h with
    edge_cd := fun hx => (h.edge_cd hx).of_le hj
    margin := fun hc => (h.margin hc).mono fun _ mar => mar.of_le hj }

lemma Pad.of_le (h : m.Pad k r s) (hj : j ≤ k) : m.Pad j r s :=
  { h with
    margin := fun hc => (h.margin hc).of_le hj
    exact_ := fun hc => (h.exact_ hc).mono fun _ e => e.of_le hj
    sleeve := fun hq =>
      let ⟨mem, ex, g, still⟩ := h.sleeve hq
      ⟨mem, ex.of_le hj, g.of_le hj, still⟩ }

namespace Valid

lemma exact_mem (h : m.Valid k) (hp : p ∈ m.K) : m.f.Exact k p :=
  (h.exact_ hp).self_of_nhds

lemma time_pos (h : m.Valid k) (ht : m.Tip p) : 0 < p 0 :=
  ht.2 ▸ (h.cone ht.1).time_pos

lemma nonneg (h : m.Valid k) (hp : p ∈ m.K) :
    0 ≤ p 0 ∧ 0 ≤ m.f.Ω p ∧ 0 ≤ m.w p := by
  by_cases ht : m.Tip p
  · rw [h.no_top ht.1, ht.2]
    exact ⟨(h.cone ht.1).time_pos.le, (h.cone ht.1).Ω_zero.ge, zero_le_one⟩
  · exact (h.local_iff hp ht).self_of_nhds.mp hp

lemma time_nonneg (h : m.Valid k) (hp : p ∈ m.K) : 0 ≤ p 0 := (h.nonneg hp).1
lemma Ω_nonneg (h : m.Valid k) (hp : p ∈ m.K) : 0 ≤ m.f.Ω p := (h.nonneg hp).2.1
lemma w_nonneg (h : m.Valid k) (hp : p ∈ m.K) : 0 ≤ m.w p := (h.nonneg hp).2.2

lemma eventually_pos (h : m.Valid k) (hp : p ∈ m.K) (hw : 0 < m.w p) :
    ∀ᶠ q in 𝓝 p, 0 < m.w q :=
  let ⟨_, ha, he⟩ := h.gap hp hw
  he.mono fun _ => ha.trans

lemma rim_iff (h : m.Valid k) : p ∈ m.Rim ↔ p 0 = 0 ∧ p ∈ m.K ∧ m.f.Ω p = 0 := by
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr_right fun hp => ?_
  rw [← h.rim, ← hp, tx_sp]

lemma rim_mem (h : m.Valid k) (hp : p ∈ m.Rim) : p ∈ m.K := (h.rim_iff.mp hp).2.1
lemma rim_Ω (h : m.Valid k) (hp : p ∈ m.Rim) : m.f.Ω p = 0 := (h.rim_iff.mp hp).2.2

lemma rim_w (h : m.Valid k) (hp : p ∈ m.Rim) : 0 < m.w p :=
  (h.w_nonneg (h.rim_mem hp)).lt_of_ne'
    fun he => (h.transverse (h.rim_mem hp) he (h.rim_Ω hp)).1.ne' hp.1

lemma rim_not_tip (h : m.Valid k) (hp : p ∈ m.Rim) : ¬m.Tip p :=
  fun ht => (h.time_pos ht).ne' hp.1

lemma rim_ne (h : m.Valid k) (hp : p ∈ m.Rim) : sp p ≠ 0 :=
  rad_pos_iff.mp (hp.2.symm ▸ h.radius)

lemma rim_eq (h : m.Valid k) (hp : p ∈ m.Rim) : m.sl.map (m.sl.rim (sp p)) = p := by
  rw [h.plot_rim (h.rim_ne hp), ← hp.2, rad_smul_dir, ← hp.1, tx_sp]

lemma mem_rim (h : m.Valid k) (hx : x ≠ 0) : m.sl.map (m.sl.rim x) ∈ m.Rim := by
  rw [h.plot_rim hx]
  refine ⟨tx_zero .., ?_⟩
  rw [sp_tx, rad_smul, abs_of_pos h.radius, rad_dir hx, mul_one]

lemma compact_rim (h : m.Valid k) : IsCompact m.Rim :=
  h.compact.of_isClosed_subset
    ((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_rad.comp continuous_sp) continuous_const))
    (fun _ hp => h.rim_mem hp)

lemma mem_room (h : m.Valid k) (hp : p ∈ m.K) (hr : 0 < r) : p ∈ m.Room r :=
  ⟨Metric.self_subset_thickening hr _ hp, .inl (h.time_nonneg hp)⟩

end Valid

lemma room_mono (m : Model) (h : r ≤ s) : m.Room r ⊆ m.Room s :=
  fun _ ⟨hp, ht⟩ => ⟨Metric.thickening_mono h _ hp,
    ht.imp_right (fun h' => Metric.thickening_mono h _ h')⟩

lemma interior_room (hp : p ∈ Metric.thickening r m.K)
    (ht : 0 < p 0 ∨ p ∈ Metric.thickening r m.Rim) : p ∈ interior (m.Room r) := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  have hop : ∀ᶠ q in 𝓝 p, q ∈ Metric.thickening r m.K :=
    Metric.isOpen_thickening.mem_nhds hp
  rcases ht with ht | ht
  · filter_upwards [hop, (continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds ht)] with q h hq
    exact ⟨h, .inl (le_of_lt hq)⟩
  · filter_upwards [hop, Metric.isOpen_thickening.mem_nhds ht] with q h hq
    exact ⟨h, .inr hq⟩

lemma Valid.interior_room (h : m.Valid k) (hp : p ∈ m.K) (hz : m.f.Ω p = 0)
    (hr : 0 < r) : p ∈ interior (m.Room r) :=
  Model.interior_room (Metric.self_subset_thickening hr _ hp)
    ((h.time_nonneg hp).lt_or_eq.imp_right fun ht =>
      Metric.self_subset_thickening hr _ (h.rim_iff.mpr ⟨ht.symm, hp, hz⟩))

lemma face_tx : tx s x ∈ m.Face ↔ x ≠ 0 ∧ s ∈ Icc (m.edge x) 1 := by
  simp only [Face, mem_ofPred, sp_tx, tx_zero]

lemma arcs_tx : tx t x ∈ m.Arcs s ↔ x ≠ 0 ∧ t ∈ Ioo (m.edge x - s) (1 + s) := by
  simp only [Arcs, mem_ofPred, sp_tx, tx_zero]

lemma arcs_mono (m : Model) (h : r ≤ s) : m.Arcs r ⊆ m.Arcs s :=
  fun _ hp => ⟨hp.1, (sub_le_sub_left h _).trans_lt hp.2.1,
    hp.2.2.trans_le (add_le_add_right h _)⟩

lemma face_subset (m : Model) (h : 0 < s) : m.Face ⊆ m.Arcs s :=
  fun _ hp => ⟨hp.1, (sub_lt_self _ h).trans_le hp.2.1,
    hp.2.2.trans_lt (lt_add_of_pos_right _ h)⟩

lemma Pad.mono {a : ℝ} (h : m.Pad k r s) (hr : r ≤ t) (ha : a ≤ s) (hp : 0 < a) :
    m.Pad k t a where
  pos := hp
  lt := ha.trans_lt (h.lt.trans_le hr)
  small := ha.trans_lt h.small
  margin hc := h.margin (m.arcs_mono ha hc)
  exact_ hc := h.exact_ (m.arcs_mono ha hc)
  mem hc := interior_mono (m.room_mono hr) (h.mem (m.arcs_mono ha hc))
  sleeve hq :=
    let ⟨hx, hh⟩ := h.sleeve (m.sl.collar_mono ha hq)
    ⟨interior_mono (m.room_mono hr) hx, hh⟩

namespace Coast

lemma face_one (h : m.Coast k) (hx : x ≠ 0) : tx 1 x ∈ m.Face :=
  face_tx.mpr ⟨hx, (h.edge_lt hx).le, le_rfl⟩

lemma face_edge (h : m.Coast k) (hx : x ≠ 0) : tx (m.edge x) x ∈ m.Face :=
  face_tx.mpr ⟨hx, le_rfl, (h.edge_lt hx).le⟩

lemma arcs_seg (h : m.Coast k) (hs : 0 < s) (hc : c ∈ m.Arcs s)
    (ht : t ∈ uIcc (c 0) 1) : tx t (sp c) ∈ m.Arcs s :=
  let hu := (arcs_tx.mp (m.face_subset hs (h.face_one hc.1))).2
  arcs_tx.mpr ⟨hc.1, (lt_min hc.2.1 hu.1).trans_le ht.1,
    ht.2.trans_lt (max_lt hc.2.2 hu.2)⟩

lemma isOpen_arcs (h : m.Coast k) (s) : IsOpen (m.Arcs s) := by
  refine isOpen_iff_mem_nhds.mpr fun c hc => ?_
  have ce : ContinuousAt (fun p : V 4 => m.edge (sp p) - s) c :=
    ((h.edge_cd hc.1).continuousAt.comp continuous_sp.continuousAt).sub continuousAt_const
  have ct := (continuous_apply 0).continuousAt (x := c)
  filter_upwards [continuous_sp.continuousAt.eventually_ne hc.1,
    ce.eventually_lt ct hc.2.1, ct.eventually (gt_mem_nhds hc.2.2)] with q hq hl hu
  exact ⟨hq, hl, hu⟩

lemma edge_pos (h : m.Coast k) (hx : x ≠ 0) (hw : m.quiet = false) : 0 < m.edge x :=
  (h.edge_nonneg hx).lt_of_ne' fun he =>
    Bool.false_ne_true (hw.symm.trans ((h.edge_zero hx).mp he))

lemma early_lt (h : m.Coast k) (hx : x ≠ 0) (hw : m.quiet = false) :
    m.sl.early < m.late x :=
  m.sl.ret_one ▸ (m.sl.ret_lt_ret zero_lt_one (h.edge_pos hx hw)).mpr (h.edge_lt hx)

lemma late_cd (h : m.Coast k) (hx : x ≠ 0) (hw : m.quiet = false) :
    ContDiffAt ℝ k m.late x :=
  (m.sl.cd_ret (h.edge_pos hx hw).ne').comp x (h.edge_cd hx)

lemma strip_zero (h : m.Coast k) (hx : x ≠ 0) :
    m.Strip 0 u x ↔ tx (m.sl.tick u) x ∈ m.Face ∧ 0 < m.sl.tick u := by
  rw [Strip, sub_zero, add_zero, face_tx]
  have aux (ht : 0 < m.sl.tick u) :
      m.sl.early ≤ u ↔ m.sl.tick u ≤ 1 := by
    simpa only [m.sl.ret_tick] using m.sl.early_le_ret ht
  have aux' (hw : m.quiet = false) (ht : 0 < m.sl.tick u) :
      u ≤ m.late x ↔ m.edge x ≤ m.sl.tick u := by
    simpa only [m.sl.ret_tick, late] using m.sl.ret_le_ret ht (h.edge_pos hx hw)
  constructor
  · rintro ⟨hu, hu'⟩
    have ht := m.sl.tick_pos.mpr ((sub_lt_self _ zero_lt_one).trans_le hu)
    refine ⟨⟨hx, ?_, (aux ht).mp hu⟩, ht⟩
    cases hw : m.quiet
    · exact (aux' hw ht).mp (hu' hw)
    · exact (h.edge_zero hx).mpr hw ▸ ht.le
  · rintro ⟨⟨-, he, ho⟩, ht⟩
    exact ⟨(aux ht).mpr ho, fun hw => (aux' hw ht).mpr he⟩

lemma track_cd (h : m.Coast k) (hx : sp q ≠ 0) (hs : m.Strip 0 (q 0) (sp q)) :
    ContDiffAt ℝ k m.track q :=
  let ⟨hc, ht⟩ := (h.strip_zero hx).mp hs
  have cd := (m.sl.cd_tick (k := k) (m.sl.tick_pos.mp ht)).comp q
    (contDiff_apply ℝ ℝ 0).contDiffAt
  (h.margin hc).self_of_nhds.cd_pos.comp q (cd.tx contDiff_sp.contDiffAt)

end Coast

lemma Strip.mono (h : m.Strip r u x) (hs : r ≤ s) : m.Strip s u x :=
  ⟨(sub_le_sub_left hs _).trans h.1, fun hw => (h.2 hw).trans (add_le_add_right hs _)⟩

lemma lane_mono (m : Model) (h : r ≤ s) (R) : m.Lane r R ⊆ m.Lane s R :=
  fun _ hp => ⟨hp.1, hp.2.mono h⟩

end Model

lemma Blade.of_le {sec last : sph 2 → ℝ} {b : V 4 → ℝ} (h : Blade m k sec last b)
    (hj : j ≤ k) : Blade m j sec last b :=
  { h with optical := fun hp => (h.optical hp).mono fun _ ⟨cd, hr⟩ => ⟨cd.of_le hj, hr⟩ }

lemma FoldLens.of_le {sec last : sph 2 → ℝ} (h : FoldLens m k sec last) (hj : j ≤ k) :
    FoldLens m j sec last :=
  { h with
    sec_cd := h.sec_cd.of_le hj
    last_cd := h.last_cd.of_le hj
    horizon := h.horizon.imp fun _ hb => hb.of_le hj }

/-! ### Angle -/

lemma cd_slip (hx : sp p ≠ 0) : ContDiffAt ℝ k slip p :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.sub ((contDiffAt_rad hx).comp p contDiff_sp.contDiffAt)

lemma continuous_slip : Continuous slip :=
  (continuous_apply 0).sub (continuous_rad.comp continuous_sp)

lemma cd_angle (hx : sp p ≠ 0) : ContDiffAt ℝ k angle p :=
  (contDiffAt_dir hx).comp p contDiff_sp.contDiffAt

lemma Sleeve.cd_view (l : Sleeve) (hx : sp p ≠ 0) (h : l.early - 1 < slip p) :
    ContDiffAt ℝ k l.view p :=
  have ht := (l.cd_tick (k := k) h).comp p (cd_slip hx)
  ht.tx (cd_angle hx)

/-! ## Homogeneity

Positive spatial rescaling in lace coordinates. -/

/-- Stretch the angle by a scalar (typically positive). -/
def stretch (r : ℝ) (c : V 4) := tx (c 0) (r • sp c)

lemma stretch_time (r : ℝ) (c : V 4) : stretch r c 0 = c 0 := tx_zero ..

lemma stretch_sp (r : ℝ) (c : V 4) : sp (stretch r c) = r • sp c := sp_tx ..

lemma stretch_tx (r t : ℝ) (x) : stretch r (tx t x) = tx t (r • x) := by
  rw [stretch, sp_tx, tx_zero]

lemma stretch_inv (hr : r ≠ 0) (c) : stretch r⁻¹ (stretch r c) = c := by
  rw [stretch, stretch_time, stretch_sp, inv_smul_smul₀ hr, tx_sp]

lemma stretch_dir (c : V 4) : stretch (rad (sp c))⁻¹ c = tx (c 0) (angle c) := rfl

lemma cd_stretch (r) : ContDiff ℝ k (stretch r) :=
  (contDiff_apply ℝ ℝ 0).tx ((contDiff_const (c := r)).smul contDiff_sp)

namespace Rig

variable (f l)

lemma start_smul (hr : 0 < r) (x) : f.start l (r • x) = f.start l x := by
  unfold start
  rw [l.rim_smul hr]

lemma lives_stretch (hr : 0 < r) (c) : f.Lives l (stretch r c) ↔ f.Lives l c := by
  rw [Lives, stretch_sp, stretch_time, f.start_smul l hr]
  rfl

lemma state_stretch (hr : 0 < r) (c) :
    (f.cal l).state (stretch r c) = (f.cal l).state c := by
  rw [cal_state, curve, stretch_sp, stretch_time, f.start_smul l hr]
  rfl

lemma pos_stretch (hr : 0 < r) (c) : (f.cal l).pos (stretch r c) = (f.cal l).pos c :=
  congrArg Prod.fst (f.state_stretch l hr c)

lemma lam_stretch (hr : 0 < r) (c) : (f.cal l).lam (stretch r c) = (f.cal l).lam c :=
  congrArg (Prod.fst ∘ Prod.snd) (f.state_stretch l hr c)

lemma vel_stretch (hr : 0 < r) (c) : (f.cal l).vel (stretch r c) = (f.cal l).vel c :=
  congrArg (Prod.snd ∘ Prod.snd) (f.state_stretch l hr c)

end Rig

namespace Model

section
variable (m)

lemma pos_stretch (hr : 0 < r) (c) : m.line.pos (stretch r c) = m.line.pos c :=
  m.f.pos_stretch m.sl hr c

lemma lam_stretch (hr : 0 < r) (c) : m.line.lam (stretch r c) = m.line.lam c :=
  m.f.lam_stretch m.sl hr c

lemma vel_stretch (hr : 0 < r) (c) : m.line.vel (stretch r c) = m.line.vel c :=
  m.f.vel_stretch m.sl hr c

lemma track_stretch (hr : 0 < r) (q) : m.track (stretch r q) = m.track q := by
  rw [track, stretch_sp, stretch_time, ← stretch_tx, m.pos_stretch hr, track]

lemma runs_stretch (hr : 0 < r) (c) : m.Runs (stretch r c) ↔ m.Runs c := by
  simp only [Runs, stretch_sp, stretch_time, ← stretch_tx, m.f.lives_stretch m.sl hr,
    m.lam_stretch hr, m.pos_stretch hr]

lemma edge_smul (hr : 0 < r) (x) : m.edge (r • x) = m.edge x := by
  simp only [edge, ← stretch_tx, m.runs_stretch hr]

lemma edge_dir (x) : m.edge (dir x) = m.edge x := by
  by_cases hx : x = 0
  · rw [hx, dir_zero]
  · exact m.edge_smul (inv_pos.mpr (rad_pos_iff.mpr hx)) x

lemma late_smul (hr : 0 < r) (x) : m.late (r • x) = m.late x := by
  rw [late, m.edge_smul hr, late]

lemma late_dir (x) : m.late (dir x) = m.late x := by
  rw [late, m.edge_dir, late]

lemma strip_dir (s u : ℝ) (x) : m.Strip s u (dir x) ↔ m.Strip s u x := by
  rw [Strip, m.late_dir, Strip]

lemma face_stretch (hr : 0 < r) (c) : stretch r c ∈ m.Face ↔ c ∈ m.Face := by
  simp only [Face, mem_ofPred, stretch_sp, stretch_time, m.edge_smul hr,
    smul_ne_zero_iff_right hr.ne']

lemma arcs_stretch (hr : 0 < r) (c) : stretch r c ∈ m.Arcs s ↔ c ∈ m.Arcs s := by
  simp only [Arcs, mem_ofPred, stretch_sp, stretch_time, m.edge_smul hr,
    smul_ne_zero_iff_right hr.ne']

end

lemma Coast.late_bounded (h : m.Coast k) (hw : m.quiet = false) :
    ∃ C : ℝ, ∀ x, |m.late x| ≤ C := by
  have hc : ContinuousOn m.late {x | rad x = 1} :=
    fun _ hx => (h.late_cd (rad_pos_iff.mp (hx.symm ▸ zero_lt_one)) hw).continuousAt
      |>.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_rad_eq 1).exists_bound_of_continuousOn hc
  refine ⟨max C |m.late 0|, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx]
    exact le_max_right ..
  rw [← m.late_dir]
  exact le_max_of_le_left (hC _ (rad_dir hx))

end Model

/-! ### Differentiating homogeneous quantities -/

def stretchCLE (hr : r ≠ 0) : V 4 ≃L[ℝ] V 4 where
  toFun := stretch r
  invFun := stretch r⁻¹
  left_inv := stretch_inv hr
  right_inv c := by simpa only [inv_inv] using stretch_inv (inv_ne_zero hr) c
  map_add' c d := by
    rw [stretch, stretch, stretch, Pi.add_apply, sp_add, smul_add, tx_add]
  map_smul' a c := by
    change stretch r (a • c) = a • stretch r c
    rw [stretch, stretch, sp_smul, smul_comm r, ← tx_smul]
    rfl
  continuous_toFun := (cd_stretch (k := 0) _).continuous
  continuous_invFun := (cd_stretch (k := 0) _).continuous

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : V 4 → G}

lemma fderiv_stretch (hr : r ≠ 0) (h : ∀ c, F (stretch r c) = s • F c) (c v : V 4) :
    fderiv ℝ F (stretch r c) (stretch r v) = s • fderiv ℝ F c v := by
  have he : F ∘ (stretchCLE hr) = s • F := funext h
  have E := (stretchCLE hr).comp_right_fderiv (f := F) (x := c)
  rw [he, fderiv_const_smul_field] at E
  exact DFunLike.congr_fun E.symm v

lemma pd_zero_stretch (hr : r ≠ 0) (h : ∀ c, F (stretch r c) = s • F c) (c) :
    pd 0 F (stretch r c) = s • pd 0 F c := by
  rw [pd, pd, ← fderiv_stretch hr h, ← tx_single_zero, stretch_tx, smul_zero]

lemma pd_succ_stretch (hr : r ≠ 0) (h : ∀ c, F (stretch r c) = s • F c) (c) (i : Fin 3) :
    pd i.succ F (stretch r c) = (r⁻¹ * s) • pd i.succ F c := by
  have hpi : stretch r (Pi.single i.succ 1) = r • Pi.single i.succ 1 := by
    rw [← tx_single_succ, stretch_tx, ← tx_smul, mul_zero]
  rw [pd, pd, mul_smul, ← fderiv_stretch hr h, hpi, map_smul, inv_smul_smul₀ hr]

lemma pd_zero_stretch' (hr : r ≠ 0) (h : ∀ c, F (stretch r c) = F c) (c) :
    pd 0 F (stretch r c) = pd 0 F c := by
  simpa only [one_smul] using pd_zero_stretch (F := F) (s := 1) hr
    (fun d => by rw [h, one_smul]) c

lemma pd_succ_stretch' (hr : r ≠ 0) (h : ∀ c, F (stretch r c) = F c) (c) (i : Fin 3) :
    pd i.succ F (stretch r c) = r⁻¹ • pd i.succ F c := by
  simpa only [mul_one] using pd_succ_stretch (F := F) (s := 1) hr
    (fun d => by rw [h, one_smul]) c i

end

namespace Rig

variable (f l)

lemma I_stretch (hr : 0 < r) (c) : (f.cal l).I f (stretch r c) = (f.cal l).I f c :=
  congrArg f.I (f.pos_stretch l hr c)

lemma A_zero_stretch (hr : 0 < r) (c) :
    (f.cal l).A f (stretch r c) 0 = (f.cal l).A f c 0 := by
  simp only [Lace.A, pullback, f.pos_stretch l hr, jacmat_apply,
    pd_zero_stretch' hr.ne' (f.pos_stretch l hr)]

lemma A_succ_stretch (hr : 0 < r) (c) (i : Fin 3) :
    (f.cal l).A f (stretch r c) i.succ = r⁻¹ • (f.cal l).A f c i.succ := by
  simp only [Lace.A, pullback, f.pos_stretch l hr, jacmat_apply,
    pd_succ_stretch' hr.ne' (f.pos_stretch l hr),
    Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma D_zero_stretch {w : V 4 → V 6} (hr : 0 < r) (h : ∀ c, w (stretch r c) = s • w c) (c) :
    D ((f.cal l).A f) w (stretch r c) 0 = s • D ((f.cal l).A f) w c 0 := by
  rw [D, D, pd_zero_stretch hr.ne' h, f.A_zero_stretch l hr, h,
    Matrix.mulVec_smul, smul_add]

lemma D_succ_stretch {w : V 4 → V 6} (hr : 0 < r) (h : ∀ c, w (stretch r c) = s • w c)
    (c) (i : Fin 3) :
    D ((f.cal l).A f) w (stretch r c) i.succ = (r⁻¹ * s) • D ((f.cal l).A f) w c i.succ := by
  rw [D, D, pd_succ_stretch hr.ne' h, f.A_succ_stretch l hr, h,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_add, ← mul_smul]

lemma E_stretch (hr : 0 < r) (c) (i : Fin 3) :
    (f.cal l).E f (stretch r c) i = r⁻¹ • (f.cal l).E f c i := by
  have h (c) : (f.cal l).vel (stretch r c) = (1 : ℝ) • (f.cal l).vel c := by
    rw [f.vel_stretch l hr, one_smul]
  rw [Lace.E, Lace.E, f.D_succ_stretch l hr h, mul_one]

private lemma radial_cancel {g : V 6} (hr : 0 < r) (s : ℝ) :
    (r * s) ^ 2 • (r⁻¹ * r⁻¹) • g = s ^ 2 • g := by
  rw [← mul_smul, ← sq, ← mul_pow, mul_right_comm, mul_inv_cancel₀ hr.ne', one_mul]

lemma J_stretch (hr : 0 < r) (c) (i j : Fin 3) :
    (f.cal l).J f (stretch r c) i j = (f.cal l).J f c i j := by
  have h (c) : (f.cal l).E f (stretch r c) j = r⁻¹ • (f.cal l).E f c j :=
    f.E_stretch l hr c j
  rw [Lace.J, Lace.J, stretch_sp, rad_smul, abs_of_pos hr,
    f.D_succ_stretch l (w := fun d => (f.cal l).E f d j) hr h,
    radial_cancel hr]
  have hs (a : ℝ) (w : V 6) : (r • a) • r⁻¹ • w = a • w := by
    rw [smul_eq_mul, mul_comm r, mul_smul, smul_inv_smul₀ hr.ne']
  rw [f.E_stretch l hr c j, f.E_stretch l hr c i, Pi.smul_apply, Pi.smul_apply, hs, hs]

lemma N_stretch (hr : 0 < r) (c) :
    (f.cal l).N f (stretch r c) = (f.cal l).N f c := by
  simp only [Lace.N, f.J_stretch l hr]

lemma L_stretch (hr : 0 < r) (c) :
    (f.cal l).L f (stretch r c) = (f.cal l).L f c := by
  let b (d : V 4) (w : V 6) := ∑ i,
    pair w ((f.cal l).E f d i) • (f.cal l).E f d i
  have aux (w : V 6) : b (stretch r c) w = (r⁻¹ * r⁻¹) • b c w := by
    unfold b
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [f.E_stretch l hr, pair_smul_right, ← mul_smul, ← mul_smul, mul_right_comm]
  unfold Lace.L
  dsimp only
  unfold b at aux
  rw [f.I_stretch l hr, f.N_stretch l hr, f.vel_stretch l hr, stretch_sp,
    rad_smul, abs_of_pos hr, aux, radial_cancel hr]

lemma TF_stretch (hr : 0 < r) (c) (i j : Fin 3) :
    (f.cal l).TF f (stretch r c) i j = (f.cal l).TF f c i j := by
  rw [Lace.TF, Lace.TF, f.J_stretch l hr, f.N_stretch l hr, stretch_sp]
  rw [screen, screen, dir_smul hr]

lemma P_stretch (hr : 0 < r) (c) :
    (f.cal l).P f (stretch r c) = (f.cal l).P f c := by
  simp only [Lace.P, f.N_stretch l hr, f.TF_stretch l hr]

lemma Q_stretch (hr : 0 < r) (c) :
    (f.cal l).Q f (stretch r c) = (f.cal l).Q f c := by
  simp only [Lace.Q, f.L_stretch l hr, f.TF_stretch l hr]

lemma sigma_stretch (hr : 0 < r) (c) :
    (f.cal l).sigma f (stretch r c) = (f.cal l).sigma f c := by
  rw [Lace.sigma, Lace.sigma, stretch_time, f.P_stretch l hr, f.Q_stretch l hr]

lemma T_stretch (hr : 0 < r) (c) :
    (f.cal l).T f (stretch r c) = (f.cal l).T f c := by
  rw [Lace.T, Lace.T, stretch_time, f.L_stretch l hr, f.vel_stretch l hr, f.N_stretch l hr,
    f.I_stretch l hr]

end Rig

/-! ## Regularity of the frame -/

lemma Rig.Exact.parallel (h : f.Exact k p) (low : k ≠ 0) : D f.A f.I p = 0 := by
  apply (CEFE.E_eq_zero_iff (h.cd_raw.differentiableAt low) 0).mp
  rw [h.exact_.eqn]
  rfl

lemma Rig.Exact.grad_zero (h : f.Exact k p) (low : k ≠ 0) (hi : f.I p = 0) :
    f.grad p = 0 := by
  have e : (fun i => pd i f.Ω p) = 0 := by
    funext i
    have he : pd i f.I p = 0 := by
      have hD : D f.A f.I p i = 0 := congrFun (h.parallel low) i
      rwa [D, hi, Matrix.mulVec_zero, add_zero] at hD
    change pd i (fun q => f.I q 0) p = 0
    rw [pd_apply (h.cd_I.differentiableAt low), he]
    rfl
  rw [Rig.grad, Coord.gradUp, e, Matrix.mulVec_zero]

lemma Model.Margin.i_ne (h : m.Margin k c) (low : 1 ≤ k) : m.line.I m.f c ≠ 0 := by
  intro hi
  have hg := h.field.grad_zero (zero_lt_one.trans_le low).ne' hi
  have vp : pd 0 m.line.pos c ≠ 0 :=
    fun hv => h.past.ne (congrFun hv 0)
  rw [h.grad, smul_eq_zero, or_iff_left vp, mul_eq_zero, or_iff_left h.lam.ne',
    neg_eq_zero] at hg
  have he := h.ξ
  change m.f.I (m.line.pos c) = 0 at hi
  rw [Lace.ξ, hi, hg, zero_smul, add_zero] at he
  have hX : X ≠ 0 := fun hx =>
    one_ne_zero (show (1 : ℝ) = 0 from congrFun hx 1)
  exact smul_ne_zero h.lam.ne' hX he

lemma cd_screen (hx : x ≠ 0) : ContDiffAt ℝ k screen x :=
  contDiffAt_const.sub (contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_pi.mp (contDiffAt_dir hx) i).mul (contDiffAt_pi.mp (contDiffAt_dir hx) j))

namespace Lace

/-- Regularity at a lace point; sufficient to use frame there. -/
structure Regular (a : Lace) (f : Rig) (k : ℕ∞ω) (c : V 4) : Prop where
  hx : sp c ≠ 0
  cd : ContDiffAt ℝ k a.state c
  field : f.Regular k (a.pos c)
  i_ne : a.I f c ≠ 0

namespace Regular
variable {a : Lace} (h : a.Regular f k c)
include h

lemma of_le (hj : j ≤ k) : a.Regular f j c :=
  ⟨h.hx, h.cd.of_le hj, h.field.of_le hj, h.i_ne⟩

lemma cd_pos : ContDiffAt ℝ k a.pos c := h.cd.fst
lemma cd_lam : ContDiffAt ℝ k a.lam c := h.cd.snd.fst
lemma cd_vel : ContDiffAt ℝ k a.vel c := h.cd.snd.snd
lemma cd_ξ : ContDiffAt ℝ k a.ξ c := h.cd_lam.smul contDiffAt_const
lemma cd_I : ContDiffAt ℝ k (a.I f) c := h.field.cd_I.comp c h.cd_pos

lemma cd_A (hj : j + 1 ≤ k) : ContDiffAt ℝ j (a.A f) c :=
  cd_pullback (h.field.cd_A.of_le (le_self_add.trans hj)) (h.cd_pos.of_le hj)

lemma cd_E (hj : j + 1 ≤ k) (i : Fin 3) : ContDiffAt ℝ j (fun d => a.E f d i) c :=
  contDiffAt_pi.mp (cd_D (h.cd_A hj) (h.cd_vel.of_le hj)) _

variable (hj : j + 2 ≤ k)
include hj

omit h in
private lemma step : j + 1 ≤ k :=
  (add_le_add_right (by decide : (1 : ℕ∞ω) ≤ 2) _).trans hj

lemma cd_J (i l : Fin 3) : ContDiffAt ℝ j (fun d => a.J f d i l) c := by
  have hj' : j + 1 + 1 ≤ k := by rw [add_assoc]; exact hj
  have hr : ContDiffAt ℝ j (fun d : V 4 => rad (sp d) ^ 2) c :=
    (contDiff_sq_rad.comp contDiff_sp).contDiffAt
  have hx := contDiffAt_pi.mp ((contDiff_sp (m := j)).contDiffAt (x := c))
  have hD := contDiffAt_pi.mp (cd_D (h.cd_A (step hj)) (h.cd_E hj' l)) i.succ
  exact ((hr.smul hD).add ((hx i).smul (h.cd_E (step hj) l))).add
    ((hx l).smul (h.cd_E (step hj) i))

lemma cd_N : ContDiffAt ℝ j (a.N f) c :=
  contDiffAt_const.fun_smul (ContDiffAt.sum fun i _ => h.cd_J hj i i)

lemma cd_TF (i l : Fin 3) : ContDiffAt ℝ j (fun d => a.TF f d i l) c :=
  (h.cd_J hj i l).add ((contDiffAt_matrix.mp ((cd_screen h.hx).comp c
    contDiff_sp.contDiffAt) i l).smul (h.cd_N hj))

lemma cd_P : ContDiffAt ℝ j (a.P f) c :=
  contDiffAt_matrix.mpr fun i l => cd_pair (h.cd_N hj) (h.cd_TF hj i l)

lemma cd_L : ContDiffAt ℝ j (a.L f) c := by
  have hj' : j ≤ k := le_self_add.trans hj
  have hi := h.cd_I.of_le hj'
  have hv := h.cd_vel.of_le hj'
  have he := h.cd_E (step hj)
  have hn := h.cd_N hj
  have ne : a.I f c ⬝ᵥ a.I f c ≠ 0 := by
    rw [← rad_sq]
    exact pow_ne_zero _ (rad_pos_iff.mpr h.i_ne).ne'
  have hr : ContDiffAt ℝ j (fun d : V 4 => rad (sp d) ^ 2) c :=
    (contDiff_sq_rad.comp contDiff_sp).contDiffAt
  have hw := ((hi.dotProduct hi).inv ne).smul
    ((contDiffAt_const (c := tau)).matrix_mulVec hi)
  have hz := ((hw.sub ((cd_pair hw hv).smul (hn.sub hv))).sub
    ((cd_pair hw hn).smul hv)).sub (hr.smul (ContDiffAt.sum (s := Finset.univ)
      fun i _ => (cd_pair hw (he i)).smul (he i)))
  exact hz.sub (((cd_pair hz hz).div_const 2).smul hi)

lemma cd_Q : ContDiffAt ℝ j (a.Q f) c :=
  contDiffAt_matrix.mpr fun i l => cd_pair (h.cd_L hj) (h.cd_TF hj i l)

lemma cd_frame : ContDiffAt ℝ j (a.frame f) c :=
  (h.cd_I.of_le (le_self_add.trans hj)).prodMk
    ((contDiffAt_pi.mpr (h.cd_E (step hj))).prodMk
      ((h.cd_N hj).prodMk ((h.cd_L hj).prodMk ((h.cd_P hj).prodMk (h.cd_Q hj)))))

lemma cd_sigma (ht : c 0 ≠ 0) : ContDiffAt ℝ j (a.sigma f) c :=
  (((contDiff_apply ℝ ℝ 0).contDiffAt.inv ht).smul (h.cd_P hj)).sub (h.cd_Q hj)

lemma cd_T (ht : c 0 ≠ 0) : ContDiffAt ℝ j (a.T f) c := by
  have hi : j ≤ k := le_self_add.trans hj
  have ht' := (contDiff_apply ℝ ℝ (n := j) 0).contDiffAt (x := c)
  exact ((h.cd_L hj).add
    ((ht'.inv ht).smul ((h.cd_vel.of_le hi).sub (h.cd_N hj)))).add
    (((contDiffAt_const.mul (ht'.pow 2)).inv
      (mul_ne_zero two_ne_zero (pow_ne_zero _ ht))).smul (h.cd_I.of_le hi))

end Regular
end Lace

namespace Model

lemma Margin.regular (h : m.Margin k c) (hx : sp c ≠ 0) (low : 1 ≤ k) :
    m.line.Regular m.f k c :=
  ⟨hx, h.cd, h.field.toRegular, h.i_ne low⟩

lemma Margin.cd_frame (h : m.Margin k c) (hx : sp c ≠ 0) (low : j + 2 ≤ k) :
    ContDiffAt ℝ j (m.line.frame m.f) c :=
  have hlo : 1 ≤ k :=
    (show (1 : ℕ∞ω) ≤ 2 from by decide).trans (le_add_self.trans low)
  (h.regular hx hlo).cd_frame low

/-! ## From lane to arc -/

private lemma tick_sub_le {s t a : ℝ} (hs : s ∈ Ioc 0 2) (ht : t ∈ Ioc 0 2)
    (ha : 0 ≤ a) (h : t⁻¹ - s⁻¹ ≤ a) : s - t ≤ 4 * a := by
  calc
    _ = s * t * (t⁻¹ - s⁻¹) := by
      rw [mul_sub, mul_assoc, mul_inv_cancel₀ ht.1.ne', mul_one,
        mul_comm s, mul_assoc, mul_inv_cancel₀ hs.1.ne', mul_one]
    _ ≤ s * t * a := mul_le_mul_of_nonneg_left h (mul_nonneg hs.1.le ht.1.le)
    _ ≤ 4 * a := by
      have hm := mul_le_mul hs.2 ht.2 ht.1.le (by norm_num)
      norm_num at hm
      exact mul_le_mul_of_nonneg_right hm ha

lemma Strip.tick_bounds (h : m.Strip s u x) (hs : s ≤ 1 / 2) : m.sl.tick u ∈ Ioc 0 2 := by
  have hv : (2 : ℝ)⁻¹ ≤ u - m.sl.early + 1 := by linarith only [hs, h.1]
  have hp := (inv_pos.mpr zero_lt_two).trans_le hv
  exact ⟨inv_pos.mpr hp, (inv_le_comm₀ hp (by norm_num)).mpr hv⟩

lemma Coast.strip_arcs (h : m.Coast k) (hx : x ≠ 0) (hst : m.Strip s u x)
    (hp : 0 ≤ s) (hs : s ≤ 1 / 2) (hr : 4 * s < r) :
    tx (m.sl.tick u) x ∈ m.Arcs r := by
  have ht := hst.tick_bounds hs
  have hr0 := lt_of_le_of_lt (mul_nonneg (by norm_num) hp) hr
  rw [arcs_tx, mem_Ioo, sub_lt_comm, ← sub_lt_iff_lt_add']
  refine ⟨hx, ?_, ?_⟩
  · cases hw : m.quiet
    · have he : m.edge x ∈ Ioc 0 2 :=
        ⟨h.edge_pos hx hw, (h.edge_lt hx).le.trans (by norm_num)⟩
      refine (tick_sub_le he ht hp ?_).trans_lt hr
      have hu := hst.2 hw
      rw [late, Sleeve.ret] at hu
      rw [Sleeve.tick, inv_inv]
      linarith only [hu]
    · rw [(h.edge_zero hx).mpr hw]
      exact (sub_neg.mpr ht.1).trans hr0
  · refine (tick_sub_le ht ⟨zero_lt_one, by norm_num⟩ hp ?_).trans_lt hr
    rw [Sleeve.tick, inv_inv, inv_one]
    linarith only [hst.1]

open Ultra

lemma arc_iff {c : Hy (V 4)} : m.Arc s c ↔ ∃ d ∈ m.Arcs s, Near (𝓝 d) c := by
  simp only [Arc, near_nhds_iff, dist_eq_norm_sub]

lemma Coast.ev_arcs (h : m.Coast k) {c : Hy (V 4)} (hc : m.Arc s c) : Ev (c ∈ m.Arcs s) :=
  let ⟨_, hd, hn⟩ := arc_iff.mp hc
  hn.ev ((h.isOpen_arcs s).mem_nhds hd)

lemma Coast.arc_of_near (h : m.Coast k) {c : Hy (V 4)}
    (hc : Ev (c ∈ m.Arcs s)) (hs : s < r) {d : V 4} (hd : sp d ≠ 0)
    (hn : Near (𝓝 d) c) : m.Arc r c := by
  refine arc_iff.mpr ⟨d, ⟨hd, ?_, ?_⟩, hn⟩
  · refine lt_of_lt_of_le (sub_lt_sub_left hs _) ?_
    have he := (h.edge_cd hd).continuousAt.comp continuous_sp.continuousAt
    exact le_of_tendsto_of_tendsto ((hn.map he).tendsto.sub_const s)
      (hn.map (continuous_apply 0).continuousAt).tendsto
      (hc.mono fun hm => hm.2.1.le)
  · exact lt_of_le_of_lt
      (le_of_tendsto (hn.map (continuous_apply 0).continuousAt).tendsto
        (hc.mono fun hm => hm.2.2.le))
      (add_lt_add_right hs _)

lemma Coast.arc_of_unit (h : m.Coast k) {c : Hy (V 4)}
    (hc : Ev (c ∈ m.Arcs s)) (hs : s < r) (hu : Ev (rad (sp c) = 1)) : m.Arc r c := by
  let K := (txCLE 3) '' ((Icc (-s) (1 + s)) ×ˢ {x : V 3 | rad x = 1})
  have cp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_eq 1)).image (txCLE 3).continuous
  have mem : Ev (c ∈ K) := by
    filter_upwards [hc, hu] with i hi hr
    refine ⟨(c 0, sp c), ⟨⟨?_, hi.2.2.le⟩, hr⟩, tx_sp c⟩
    rw [← zero_sub]
    exact (sub_le_sub_right (h.edge_nonneg hi.1) _).trans hi.2.1.le
  obtain ⟨d, ⟨⟨u, x⟩, ⟨-, hx⟩, rfl⟩, hn⟩ := near_of_isCompact cp mem
  apply h.arc_of_near hc hs _ hn
  change sp (tx u x) ≠ 0
  rw [sp_tx, ← rad_pos_iff]
  exact (show rad x = 1 from hx) ▸ zero_lt_one

lemma Coast.view_arc (h : m.Coast k) {δ : ℝ} (δp : 0 < δ) (small : δ < 1 / 10)
    {p : Hy (V 4)} (hp : Ev (m.Strip (padding δ) (slip p) (angle p))) (hx : Ev (sp p ≠ 0)) :
    m.Arc δ (m.sl.view p) := by
  have hu : Ev (rad (sp (m.sl.view p)) = 1) := by
    filter_upwards [hx] with i hi
    rw [Sleeve.view, sp_tx, angle, rad_dir hi]
  refine h.arc_of_unit ?_ (half_lt_self δp) hu
  have hs : 0 < padding δ := div_pos δp (by norm_num)
  have hs' : padding δ ≤ 1 / 2 := by unfold padding; linarith only [small]
  have hr : 4 * padding δ < δ / 2 := by unfold padding; linarith only [δp]
  filter_upwards [hx, hp] with i hi hm
  exact h.strip_arcs (mt dir_eq_zero.mp hi) hm hs.le hs' hr

end Model
end Elementary

/-!
## Calibration curves: ODE identities

The primitive velocity equation in lace coordinates implies the
full tractor velocity law including the top tractor slot, and nullity.
Importantly this needs only exact scale tractor data at the start. In
particular applicable also in the presence of unsplit CEFE defects.

Use `Rig.Wheel` (throughout a segment of one generator);
`Rig.Wheel.dξ`. See Primer, `velocity`.
-/

variable {k : ℕ∞ω} {f : Rig} {l : Sleeve} {p c : V 4} {x : V 3}

/-! ### The hypotheses -/

namespace Rig

/-- A point on a calibration curve, with regularity from the start. -/
structure Wheel (f : Rig) (l : Sleeve) (k : ℕ∞ω) (c : V 4) : Prop where
  low : 1 ≤ k
  high : k ≤ ∞
  hx : sp c ≠ 0
  gauge : l.Gauge f k (l.rim (sp c))
  seed : f.Exact k (l.map (l.rim (sp c)))
  lives : f.Lives l c
  segment : ∀ t ∈ uIcc 1 (c 0), (f.cal l).lam (tx t (sp c)) ≠ 0 ∧
    f.Regular k ((f.cal l).pos (tx t (sp c)))

/-! ### Evolution and initial data -/

lemma good (f : Rig) : f.evo.Good := odeC_good _

lemma Lives.seg (h : f.Lives l c) {t} (ht : t ∈ uIcc 1 (c 0)) :
    f.Lives l (tx t (sp c)) := by
  rw [Lives, sp_tx, tx_zero]
  exact f.good.uIcc_life h ht

lemma Wheel.seg (h : f.Wheel l k c) {t} (ht : t ∈ uIcc 1 (c 0)) :
    f.Wheel l k (tx t (sp c)) := by
  refine ⟨h.low, h.high, ?_, ?_, ?_, h.lives.seg ht, ?_⟩
  · rw [sp_tx]
    exact h.hx
  · rw [sp_tx]
    exact h.gauge
  · rw [sp_tx]
    exact h.seed
  · rw [sp_tx, tx_zero]
    exact fun s hs => h.segment s (uIcc_subset_uIcc left_mem_uIcc ht hs)

lemma Wheel.field (h : f.Wheel l k c) : f.Regular k ((f.cal l).pos c) := by
  simpa only [tx_sp] using (h.segment _ right_mem_uIcc).2

lemma Wheel.lam (h : f.Wheel l k c) : (f.cal l).lam c ≠ 0 := by
  simpa only [tx_sp] using (h.segment _ right_mem_uIcc).1

lemma state_tx (f : Rig) (l : Sleeve) (t x) :
    (f.cal l).state (tx t x) = f.evo.flow 1 (f.start l x) t := by
  rw [cal_state, curve, sp_tx, tx_zero]

lemma state_one (f : Rig) (l : Sleeve) (x) :
    (f.cal l).state (tx 1 x) = f.start l x :=
  (f.state_tx ..).trans (f.evo.flow_self ..)

lemma pos_one (f : Rig) (l : Sleeve) (x) :
    (f.cal l).pos (tx 1 x) = l.map (l.rim x) :=
  congrArg Prod.fst (f.state_one l x)

lemma lam_one (f : Rig) (l : Sleeve) (x) :
    (f.cal l).lam (tx 1 x) = l.factor (l.rim x) :=
  congrArg (Prod.fst ∘ Prod.snd) (f.state_one l x)

lemma vel_one (f : Rig) (l : Sleeve) (x) :
    (f.cal l).vel (tx 1 x) = l.factor (l.rim x) • X - f.I (l.map (l.rim x)) :=
  congrArg (Prod.snd ∘ Prod.snd) (f.state_one l x)

lemma ξ_one (f : Rig) (l : Sleeve) (x) :
    (f.cal l).ξ (tx 1 x) = (f.cal l).I f (tx 1 x) + (f.cal l).vel (tx 1 x) := by
  rw [Lace.ξ, Lace.I, lam_one, vel_one, pos_one, add_sub_cancel]

lemma cd_start (hx : x ≠ 0) (hl : l.Regular k (l.rim x))
    (hf : f.Regular k (l.map (l.rim x))) : ContDiffAt ℝ k (f.start l) x :=
  have hp := hl.cd_map.comp x (l.cd_rim hx)
  have hr := hl.cd_factor.comp x (l.cd_rim hx)
  hp.prodMk (hr.prodMk ((hr.smul contDiffAt_const).sub (hf.cd_I.comp (g := f.I) x hp)))

end Rig

lemma along_eq (a : Fiber) (v : V 4) : along a v = evalOne a v := rfl

lemma cd_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {a : E → Fiber} {r : E → ℝ} {w : E → V 6}
    (ha : ContDiffAt ℝ k a z) (hr : ContDiffAt ℝ k r z) (hw : ContDiffAt ℝ k w z)
    (hd : (coframe (a z)).det ≠ 0) (hne : r z ≠ 0) :
    ContDiffAt ℝ k (fun y => velocity (a y) (r y) (w y)) z :=
  have hv := (hr.inv hne).fun_smul
    (((cd_coframe ha).matrix_inv hd).matrix_mulVec (cd_middle hw))
  have hb := cd_evalOne ha hv
  have hx := contDiffAt_pi.mp (hb.matrix_mulVec (contDiffAt_const (c := X))) 1
  hv.prodMk (((contDiffAt_pi.mp hw 1).sub (hr.mul hx)).prodMk (hb.matrix_mulVec hw).neg)

namespace Rig

lemma Regular.cd_rhs {z : State} (h : f.Regular k z.1) (hr : z.2.1 ≠ 0) :
    ContDiffAt ℝ k f.rhs z :=
  cd_velocity (h.cd_B.comp z contDiffAt_id.fst) contDiffAt_id.snd.fst contDiffAt_id.snd.snd
    h.det_coframe_B hr

lemma Regular.domain {z : State} (h : f.Regular k z.1) (hr : z.2.1 ≠ 0) (low : 1 ≤ k) (t) :
    (t, z) ∈ f.evo.domain :=
  have hc := h.cd_rhs (z := z) hr
  show ContDiffAt ℝ 1 (f.rhs ∘ Prod.snd) (t, z) from
    (hc.of_le low).comp (t, z) contDiffAt_id.snd

lemma Lives.eventually (h : f.Lives l c) (hc : ContinuousAt (f.start l) (sp c)) :
    ∀ᶠ d in 𝓝 c, f.Lives l d := by
  let input (d : V 4) := ((1 : ℝ), f.start l (sp d), d 0)
  have hct : ContinuousAt input c :=
    continuousAt_const.prodMk ((hc.comp continuous_sp.continuousAt).prodMk
      (continuous_apply 0).continuousAt)
  have hm : f.evo.flowSet ∈ 𝓝 (input c) := f.good.isOpen_flowSet.mem_nhds h
  exact hct hm

lemma wheel_one (hx : x ≠ 0) (hg : l.Gauge f k (l.rim x)) (hf : f.Exact k (l.map (l.rim x)))
    (low : 1 ≤ k) (high : k ≤ ∞) : f.Wheel l k (tx 1 x) where
  low := low
  high := high
  hx := by rw [sp_tx]; exact hx
  gauge := by rw [sp_tx]; exact hg
  seed := by rw [sp_tx]; exact hf
  lives := by
    rw [Lives, sp_tx, tx_zero]
    exact f.good.lives_refl (hf.toRegular.domain (z := f.start l x) hg.pos.ne' low 1)
  segment := by
    rw [sp_tx, tx_zero, uIcc_self]
    rintro t ht
    rw [mem_singleton_iff] at ht
    rw [ht, f.lam_one, f.pos_one]
    exact ⟨hg.pos.ne', hf.toRegular⟩

namespace Wheel

lemma cd_start (h : f.Wheel l k c) : ContDiffAt ℝ k (f.start l) (sp c) :=
  Rig.cd_start h.hx h.gauge.toRegular h.seed.toRegular

lemma cd (h : f.Wheel l k c) : ContDiffAt ℝ k (f.cal l).state c := by
  have cm : ContDiffAt ℝ k f.evo.flowMap (1, f.start l (sp c), c 0) := by
    refine f.good.contDiffAt_flowMap (D := f.evo.domain) (v := f.rhs ∘ Prod.snd) h.lives h.low
      (h.high.trans_lt (WithTop.coe_lt_top _)).ne ?_
    intro t ht
    change ContDiffAt ℝ k (f.rhs ∘ Prod.snd) (_, f.evo.flow ..)
    rw [← f.state_tx]
    exact ((h.segment t ht).2.cd_rhs (z := (f.cal l).state _) (h.segment t ht).1).comp
      (t, _) contDiffAt_id.snd
  have ci := h.cd_start.comp c contDiff_sp.contDiffAt
  have cp := cm.comp c (contDiffAt_const.prodMk (ci.prodMk (contDiff_apply ℝ ℝ 0).contDiffAt))
  exact cp

lemma lives_near (h : f.Wheel l k c) : ∀ᶠ d in 𝓝 c, f.Lives l d :=
  h.lives.eventually h.cd_start.continuousAt

lemma not_zero (h : f.Wheel l k c) : k ≠ 0 := (zero_lt_one.trans_le h.low).ne'

lemma diff (h : f.Wheel l k c) : DifferentiableAt ℝ (f.cal l).state c :=
  h.cd.differentiableAt h.not_zero

lemma diff_pos (h : f.Wheel l k c) : DifferentiableAt ℝ (f.cal l).pos c := h.diff.fst
lemma diff_lam (h : f.Wheel l k c) : DifferentiableAt ℝ (f.cal l).lam c := h.diff.snd.fst
lemma diff_vel (h : f.Wheel l k c) : DifferentiableAt ℝ (f.cal l).vel c := h.diff.snd.snd
lemma diff_ξ (h : f.Wheel l k c) : DifferentiableAt ℝ (f.cal l).ξ c :=
  h.diff_lam.smul (differentiableAt_const X)

lemma pd_state (h : f.Wheel l k c) :
    pd 0 (f.cal l).state c = f.rhs ((f.cal l).state c) := by
  have htx := hasDerivAt_tx_left (x := sp c) (t := c 0) (f := (f.cal l).state)
    (by rw [tx_sp]; exact h.diff)
  simp only [f.state_tx, tx_sp] at htx
  have hd := (f.good.sol_flow 1 (f.start l (sp c)) (c 0) h.lives).2.hasDerivAt
    ((f.good.isOpen_life 1 _).mem_nhds h.lives)
  exact htx.unique hd

lemma velocity_eq (h : f.Wheel l k c) :
    let a := f.cal l
    velocity (f.B (a.pos c)) (a.lam c) (a.vel c) =
      (pd 0 a.pos c, pd 0 a.lam c, pd 0 a.vel c) := by
  dsimp only
  rw [← pd_prodMk h.diff_lam h.diff_vel, ← pd_prodMk h.diff_pos (h.diff_lam.prodMk h.diff_vel)]
  exact h.pd_state.symm

end Wheel
end Rig

/-! ### Algebra of the velocity law -/

lemma of_velocity_eq {b : Fiber} (hb : Good b) {r : ℝ} (hr : r ≠ 0)
    {v : V 4} {r' : ℝ} {w w' : V 6} (h : velocity b r w = (v, r', w')) :
    r' • X + r • evalOne (e b) v = w - w 0 • Y₀ ∧
    w' + evalOne b v *ᵥ w = 0 := by
  dsimp only [velocity] at h
  rw [Prod.mk.injEq] at h
  obtain ⟨hv, he⟩ := h
  rw [Prod.mk.injEq, hv, along_eq] at he
  refine ⟨?_, he.2 ▸ neg_add_cancel _⟩
  refine slots_ext ?_ ?_ ?_
  · rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      evalOne_e, (skew_evalOne b hb.sk v).mulVec_X_zero,
      X_zero, smul_zero, smul_zero, Y₀_zero, smul_eq_mul, mul_one, sub_self, add_zero]
  · rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      evalOne_e, X_one, Y₀_one, smul_zero, sub_zero, smul_eq_mul, mul_one, ← he.1,
      smul_eq_mul, sub_add_cancel]
  · rw [middle_add, middle_sub, middle_smul, middle_smul, middle_smul,
      middle_X, middle_Y₀, smul_zero, smul_zero, sub_zero, zero_add, ← coframe_mulVec,
      ← hv, Matrix.mulVec_smul, mulVec_inv_mulVec₀ hb.det_coframe, smul_inv_smul₀ hr]

lemma velocity_eq_of {b : Fiber} (hb : Good b) {r : ℝ} (hr : r ≠ 0)
    {v : V 4} {r' : ℝ} {w w' : V 6}
    (hξ : r' • X + r • evalOne (e b) v = w)
    (hw : w' + evalOne b v *ᵥ w = 0) : velocity b r w = (v, r', w') := by
  have hv : r⁻¹ • ((coframe b)⁻¹ *ᵥ middle w) = v := by
    rw [← hξ, middle_add, middle_smul, middle_smul, middle_X, smul_zero, zero_add,
      ← coframe_mulVec, Matrix.mulVec_smul, inv_mulVec_mulVec₀ hb.det_coframe, inv_smul_smul₀ hr]
  dsimp only [velocity]
  rw [hv, along_eq, Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨rfl, ?_, (eq_neg_of_add_eq_zero_left hw).symm⟩
  rw [← hξ, Pi.add_apply, Pi.smul_apply, X_one, smul_eq_mul, mul_one,
    Pi.smul_apply, evalOne_e, smul_eq_mul, add_sub_cancel_right]

/-- Ray derivative in any slot, expressed with the solder form. -/
lemma D_ξ {a : Lace} (B : Conn) (h : DifferentiableAt ℝ a.lam c) (i) :
    D (pullback B a.pos) a.ξ c i =
      pd i a.lam c • X + a.lam c • evalOne (e (B (a.pos c))) (pd i a.pos c) := by
  unfold Lace.ξ
  rw [D_smul h (differentiableAt_const _), D_X, evalOne_e]
  rfl

/-- Scalar uniqueness along the tick. -/
lemma eq_zero_of_pd_tick (g h : V 4 → ℝ)
    (he : ∀ s ∈ uIcc 1 (c 0),
      let d := tx s (sp c)
      DifferentiableAt ℝ g d ∧ pd 0 g d = h d * g d ∧ ContinuousAt h d)
    (hi : g (tx 1 (sp c)) = 0) : g c = 0 := by
  let T (s : ℝ) := tx s (sp c)
  have hc : Continuous T := continuous_id.tx continuous_const
  have hcont : ContinuousOn (fun s => h (T s)) (uIcc 1 (c 0)) :=
    fun s hs => ((he s hs).2.2.comp (f := T) hc.continuousAt).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont
  have hb : ‖g (tx (c 0) (sp c))‖ ≤ gronwallBound 0 K 0 |c 0 - 1| := by
    apply norm_le_gronwall (f := fun s => g (T s)) (f' := fun s => pd 0 g (T s))
    · exact fun s hs => (hasDerivAt_tx_left (he s hs).1).hasDerivWithinAt
    · exact norm_le_zero_iff.mpr hi
    · intro s hs
      have hd : pd 0 g (T s) = _ := (he s hs).2.1
      rw [hd, norm_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (hK s hs) (norm_nonneg _)
  rwa [tx_sp, gronwallBound_ε0, zero_mul, norm_le_zero_iff] at hb

/-! ### The full identity -/

lemma Rig.Exact.norm_I (h : f.Exact k p) : pair (f.I p) (f.I p) = 0 :=
  (CEFE.Tcr.pair_vec ..).trans h.exact_.normEq

namespace Rig.Wheel

variable (h : f.Wheel l k c)
include h

local notation "vel" => Lace.vel (f.cal l)
local notation "ξ" => Lace.ξ (f.cal l)

lemma skew_B (i) : skew (pullback f.B (f.cal l).pos c i) :=
  skew_evalOne _ h.field.skew (pd i (f.cal l).pos c)

lemma cd_vel : ContDiffAt ℝ k vel c := h.cd.snd.snd
lemma cd_ξ : ContDiffAt ℝ k ξ c := h.cd.snd.fst.smul contDiffAt_const

lemma dvel : D (pullback f.B (f.cal l).pos) vel c 0 = 0 :=
  (of_velocity_eq h.field.good_B h.lam h.velocity_eq).2

private lemma dξ_aux :
    D (pullback f.B (f.cal l).pos) ξ c 0 = vel c - vel c 0 • Y₀ :=
  (D_ξ _ h.diff_lam _).trans (of_velocity_eq h.field.good_B h.lam h.velocity_eq).1

private lemma rim_I : f.I (l.map (l.rim (sp c))) 0 = 0 :=
  h.gauge.Ω_zero (l.zed_rim h.hx)

lemma null : pair (vel c) (vel c) = 0 := by
  apply eq_zero_of_pd_tick (fun d => pair (vel d) (vel d)) (fun _ => 0)
  · intro s hs
    have hd := h.seg hs
    refine ⟨(cd_pair hd.cd_vel hd.cd_vel).differentiableAt h.not_zero, ?_, continuousAt_const⟩
    rw [pd_pair_D (hd.skew_B 0) hd.diff_vel hd.diff_vel, hd.dvel,
      pair_zero_left, pair_zero_right, zero_mul, add_zero]
  · rw [vel_one]
    simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right]
    simp only [pair_X_left, pair_X_right, X_zero, h.rim_I, h.seed.norm_I, mul_zero, sub_zero]

private lemma pd_pair_ξ_vel :
    pd 0 (fun d => pair (ξ d) (vel d)) c =
      (-((f.cal l).lam c)⁻¹ * pair Y₀ (vel c)) * pair (ξ c) (vel c) := by
  rw [pd_pair_D (h.skew_B 0) h.diff_ξ h.diff_vel, h.dξ_aux, h.dvel, pair_zero_right,
    add_zero, pair_sub_left, h.null, pair_smul_left, Lace.ξ, pair_smul_left, pair_X_left,
    neg_mul, neg_mul, mul_mul_mul_comm, inv_mul_cancel₀ h.lam, one_mul, zero_sub,
    mul_comm (vel c 0)]

private lemma pair_ξ_vel : pair (ξ c) (vel c) = 0 := by
  apply eq_zero_of_pd_tick (fun d => pair (ξ d) (vel d))
    (fun d => -((f.cal l).lam d)⁻¹ * pair Y₀ (vel d))
  · intro s hs
    have hd := h.seg hs
    exact ⟨(cd_pair hd.cd_ξ hd.cd_vel).differentiableAt h.not_zero, hd.pd_pair_ξ_vel,
      (hd.diff_lam.continuousAt.inv₀ hd.lam).neg.mul
        (cd_pair contDiffAt_const hd.cd_vel).continuousAt⟩
  · rw [vel_one, Lace.ξ, pair_smul_left, pair_sub_right, pair_smul_right, pair_X_left,
      pair_X_left, X_zero, h.rim_I, mul_zero, sub_zero, mul_zero]

lemma orthogonal : pair X (vel c) = 0 := by
  have he := h.pair_ξ_vel
  rwa [Lace.ξ, pair_smul_left, mul_eq_zero, or_iff_right h.lam] at he

lemma dξ_B : D (pullback f.B (f.cal l).pos) ξ c 0 = vel c := by
  rw [h.dξ_aux, ← pair_X_left (vel c), h.orthogonal, zero_smul, sub_zero]

/-- Full velocity identity, also with the unsplit connection. -/
lemma dξ : D ((f.cal l).A f) ξ c 0 = vel c := by
  rw [← h.dξ_B, Lace.A, D_ξ f.A h.diff_lam, D_ξ f.B h.diff_lam, h.field.e_B]

lemma solder : vel c =
    pd 0 (f.cal l).lam c • X + (f.cal l).lam c •
      evalOne (e (f.A ((f.cal l).pos c))) (pd 0 (f.cal l).pos c) :=
  h.dξ.symm.trans (D_ξ f.A h.diff_lam 0)

end Rig.Wheel

lemma Lace.pair_dξ {a : Lace} (hd : DifferentiableAt ℝ a.lam c)
    (hg : Good (f.A (a.pos c))) (i j) :
    pair (D (a.A f) a.ξ c i) (D (a.A f) a.ξ c j) =
      a.lam c ^ 2 * bil (f.g (a.pos c)) (pd i a.pos c) (pd j a.pos c) := by
  have hz : pair X X = 0 := (pair_X_left X).trans X_zero
  have hl (v) : pair (evalOne (e (f.A (a.pos c))) v) X = 0 :=
    (Cartan.pair_comm ..).trans (hg.frame.eval v)
  simp only [A, D_ξ f.A hd, pair_add_left, pair_add_right,
    pair_smul_left, pair_smul_right, hz, hg.frame.eval, hl, mul_zero, zero_add]
  rw [pair_evalOne, ← metric, f.metric_A, sq, mul_assoc]

lemma Rig.Wheel.pos_null (h : f.Wheel l k c) :
    bil (f.g ((f.cal l).pos c)) (pd 0 (f.cal l).pos c) (pd 0 (f.cal l).pos c) = 0 := by
  have hn := h.null
  rwa [← h.dξ, Lace.pair_dξ h.diff_lam h.field.good_A, mul_eq_zero,
    or_iff_right (pow_ne_zero _ h.lam)] at hn

namespace Model
variable {m : Model}

lemma face_seg (hc : c ∈ m.Face) {t} (ht : t ∈ uIcc 1 (c 0)) : tx t (sp c) ∈ m.Face :=
  face_tx.mpr ⟨hc.1, uIcc_subset_Icc ⟨hc.2.1.trans hc.2.2, le_rfl⟩ hc.2 ht⟩

lemma Valid.low_one (h : m.Valid k) : 1 ≤ k := (show (1 : ℕ∞ω) ≤ 8 by decide).trans h.low

lemma Valid.gauge (h : m.Valid k) (hx : x ≠ 0) : m.sl.Gauge m.f k (m.sl.rim x) :=
  (h.sleeve hx).self_of_nhds.1

lemma Valid.seed (h : m.Valid k) (hx : x ≠ 0) : m.f.Exact k (m.sl.map (m.sl.rim x)) :=
  h.exact_mem (h.rim_mem (h.mem_rim hx))

lemma Valid.wheel_one (h : m.Valid k) (hx : x ≠ 0) : m.f.Wheel m.sl k (tx 1 x) :=
  Rig.wheel_one hx (h.gauge hx) (h.seed hx) h.low_one h.high

lemma Coast.wheel (h : m.Coast k) (hv : m.Valid k) (hc : c ∈ m.Face) :
    m.f.Wheel m.sl k c :=
  ⟨hv.low_one, hv.high, hc.1, hv.gauge hc.1, hv.seed hc.1, (h.margin hc).self_of_nhds.lives,
    fun _ ht =>
      have w := (h.margin (face_seg hc ht)).self_of_nhds
      ⟨w.lam.ne', w.field.toRegular⟩⟩

lemma Pad.wheel {ρ δ : ℝ} (h : m.Pad k ρ δ) (hv : m.Valid k) (co : m.Coast k)
    (hc : c ∈ m.Arcs δ) : m.f.Wheel m.sl k c :=
  ⟨hv.low_one, hv.high, hc.1, hv.gauge hc.1, hv.seed hc.1, (h.margin hc).lives, fun _ ht =>
    have w := h.margin (co.arcs_seg h.pos hc ((uIcc_comm 1 (c 0)) ▸ ht))
    ⟨w.lam.ne', w.field.toRegular⟩⟩

end Model

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
