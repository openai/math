module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.Relabel


open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open scoped FastNormed FastVector FastPacket ContDiff Topology

-- For uniformity the readiness hypothesis (and vector space assumptions
-- on outputs) may be in scope even on intermediate lemmas not needing them.

variable {p : CostBounds} [p.Ready] {c : Camera p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
## Lifting the angles

Use a tuple of angles through the core, one per lane. Lift a field
by selecting the angle according to height. Simultaneous generators
(single `Gen` index) apply all compensations.
-/

section Angles

abbrev Lane (c : Camera p) := Fin c.lanes
/-- One angle per lane. -/
abbrev Angles (c : Camera p) := Lane c → Ang
/-- Like `World`, with a tuple of angles. -/
abbrev Multi (c : Camera p) := R3 × Angles c

open ContinuousLinearMap in
def pick (c : Camera p) (d : Lane c) : Multi c →L[ℝ] World :=
  (ContinuousLinearMap.id ℝ R3).prodMap (proj d)

def lead (c : Camera p) (x : R3) := c.lane (x 2)

/-- Lift a single-angle field. -/
def byHeight (c : Camera p) (m : World → E) (x : Multi c) := m (x.1, x.2 (lead c x.1))

/-- Simultaneous generators on the tuple of angles. -/
def syncGen (c : Camera p) (i : Gen) : Multi c :=
  ((gens c 0 i).1, fun d => (c.gen d i).2)

omit [p.Ready] in
theorem pick_syncGen (c : Camera p) (d i) : pick c d (syncGen c i) = c.gen d i := by
  cases i <;> rfl

/-- Wide zoning: `m` is angle-independent away from `c.W 1000`.
This renders the choice of lane in `byHeight` irrelevant outside,
while near the wide zone the lane is locally constant. -/
abbrev Wide (c : Camera p) (m : World → E) := Zoned m (c.W 1000)

variable {m : World → E} {k n : ℕ} {S : Set R3} {A r : ℝ}

omit [p.Ready] in
/-- QC of a field ignoring all but the angle `d`. -/
theorem qc_pick (d) (hs : ContDiff ℝ ∞ m) :
    QC p k n (r • syncGen c) (m ∘ pick c d) S univ A ↔
      QC p k n (r • c.gen d) m S univ A := by
  have eq l := gdirs_comp (r • syncGen c) (r • c.gen d) l (pick c d).contDiff
    (fun _ i => by rw [ContinuousLinearMap.fderiv, Pi.smul_apply, map_smul, pick_syncGen]; rfl) hs
  constructor
  · intro h
    refine ⟨h.nonneg, hs, fun l hl b _ => ?_⟩
    have := h.bound l hl (fun _ => b) trivial
    rw [eq] at this
    exact this
  · intro h
    refine ⟨h.nonneg, hs.comp (pick c d).contDiff, fun l hl b _ => ?_⟩
    rw [eq]; exact h.bound l hl (b d) trivial

theorem near_center {x : R3} {z} (hx : x ∈ strip p z) :
    ∀ᶠ y : R3 in 𝓝 x, |y 2 - z| ≤ (p.a 814.5)⁻¹ := by
  have hh : Continuous (fun y : R3 => |y 2 - z|) := by fun_prop
  exact hh.continuousAt.eventually (ge_mem_nhds (hx.trans_lt (by spend [])))

variable (ok : c.Ok)
include ok

theorem lead_near {x : R3} (hx : x ∈ c.W 1000) {z} (hz : |x 2 - z| ≤ (p.a 814.5)⁻¹) :
    lead c x = c.lane z := by
  rw [abs_sub_comm] at hz
  exact (ok.lane hx (hz.trans (by spend []))).symm

section

omit [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem byHeight_pick (w : Wide c m) {z} {x} (hx : |x 2 - z| ≤ (p.a 814.5)⁻¹) (b) :
    byHeight c m (x, b) = m (x, b (c.lane z)) := by
  by_cases h : x ∈ c.W 1000
  · simp [byHeight, lead_near ok h hx]
  exact w _ h _ _

theorem byHeight_near (w : Wide c m) {z} {x : Multi c} (hx : x.1 ∈ strip p z) :
    byHeight c m =ᶠ[𝓝 x] m ∘ pick c (c.lane z) :=
  (continuous_fst.continuousAt.eventually (near_center hx)).mono
    (fun _ hy => byHeight_pick ok w hy _)

theorem byHeight_slice (w : Wide c m) {z x} (hx : x ∈ strip p z) (b) :
    slice (byHeight c m) b =ᶠ[𝓝 x] slice m (b (c.lane z)) :=
  (near_center hx).mono (fun _ hy => byHeight_pick ok w hy b)

end

/-- Smoothness extends from single-angle to tuple. -/
theorem smooth_byHeight (sm : ContDiff ℝ ∞ m) (w : Wide c m) :
    ContDiff ℝ ∞ (byHeight c m) :=
  contDiff_iff_contDiffAt.mpr (fun x =>
    (sm.comp (pick c (lead c x.1)).contDiff).contDiffAt.congr_of_eventuallyEq
      (byHeight_near ok w (mem_strip_center p.V_pos _)))

theorem good_byHeight [CompleteSpace E] {m : ℝ → World → E}
    (h : Good m) (w : ∀ t, Wide c (m t)) :
    Good (fun t => byHeight c (m t)) :=
  .spatial (fun x => ⟨_, h.comp (.of_contDiff (pick c (lead c x.1)).contDiff),
    (continuous_fst.continuousAt.eventually (near_center (mem_strip_center p.V_pos x.1))).mono
      (fun _ hy t => byHeight_pick ok (w t) hy _)⟩)

theorem sharp_byHeight (h : ∀ b, Sharp p k (slice m b) A) (w : Wide c m) (b) :
    Sharp p k (slice (byHeight c m) b) (2 * A) :=
  sharp_of_strips p.V_pos fun z => ((h (b (c.lane z))).subset (subset_univ _)).congr
    (fun _ hx => byHeight_slice ok w hx _)

theorem sharp_d_byHeight (h : ∀ b, Sharp p k (fderiv ℝ (slice m b)) A) (w : Wide c m) (b) :
    Sharp p k (fderiv ℝ (slice (byHeight c m) b)) (2 * A) :=
  sharp_of_strips p.V_pos fun z => ((h (b (c.lane z))).subset (subset_univ _)).congr
    (fun _ hx => (byHeight_slice ok w hx _).fderiv (𝕜 := ℝ))

/-- Global QC of the lift: gluing the estimates of `qc_pick`
with the lane chosen separately on each thin strip. -/
theorem qc_byHeight
    (h : ∀ z, QC p k n (r • gens c z) m (strip p z) univ A)
    (w : Wide c m) :
    QC p k n (r • syncGen c) (byHeight c m) univ univ (2 * A) :=
  QC.of_strips p.V_pos (fun z => ((qc_pick (c.lane z) (h z).smooth).mpr (h z)).congr
    (smooth_byHeight ok (h z).smooth w) (fun _ hx _ _ => byHeight_near ok w hx))

/-- Unscaled tuple QC to the usual solver depth. -/
abbrev MultiQC (c : Camera p) (k : ℕ) (m : Multi c → E) (A : ℝ) :=
  QC p k p.T (syncGen c) m univ univ A

theorem multiQC (h : Ultra c k m A) (w : Wide c m) :
    MultiQC c k (byHeight c m) (2 * A) := by
  rw [MultiQC, ← one_smul ℝ (syncGen c)]
  exact qc_byHeight ok (fun z => by rw [one_smul]; exact h z) w

theorem ultra_multiQC (sm : ContDiff ℝ ∞ m) (w : Wide c m)
    (h : MultiQC c k (byHeight c m) A) : Ultra c k m A := by
  intro z
  rw [← one_smul ℝ (c.gen _), ← qc_pick _ sm, one_smul]
  exact (h.subset (subset_univ _) subset_rfl).congr (sm.comp (pick _ _).contDiff)
    (fun _ hx _ _ => (byHeight_near ok w hx).symm)

omit ok

omit [p.Ready] in
theorem reach_pick {x : Multi c} (h : Reach (syncGen c) x r) (d) :
    Reach (c.gen d) (pick c d x) r := by
  induction h with
  | zero hd => rw [map_zero]; exact .zero hd
  | step _ i t ht ih =>
    rw [map_add, map_smul, pick_syncGen]
    exact ih.step i t ht

omit [p.Ready] in
theorem pick_delta {x x' : Multi c} (h : Reach (syncGen c) (x' - x) r) (d) :
    Reach (c.gen d) (pick c d x' - pick c d x) r := by
  rw [← map_sub]; exact reach_pick h d

theorem same_height {x x' : Multi c} (h : Reach (syncGen c) (x' - x) r) :
    x'.1 2 = x.1 2 := vertical (pick_delta h (c.lane 0))

end Angles

/-!
## Tuple-lifted wall and core

Map `multiY` on wall labels is a spacetime family of diffeomorphisms;
`site` gives `multiY` positions in old flat coordinates through the core;
`chart` uses flattened labels instead (the focused core chart). The latter two
extend as cheap maps in E even away from the core.
-/

section Core

namespace Scene

variable (s : Scene c) (t : ℝ)

/-- Tuple-lifted wall. -/
def multiY (x : Multi c) := s.Y t (x.1, x.2 (lead c (c.h x.1)))

/-- Inverse tuple wall. -/
def invY (x : Multi c) := invFun (slice (s.multiY t) x.2) x.1

/-- Tuple lift of the core geometry in flat labels. -/
def site := byHeight c (s.y t)

/-- After the horizontal relabeling. -/
def chart := byHeight c (s.focus t)

private theorem multiY_germ (x : R3) :
    ∀ᶠ y in 𝓝 x, ∀ t b, s.multiY t (y, b) = s.Y t (y, b (lead c (c.h x))) := by
  filter_upwards [s.ok.h.continuous.continuousAt.eventually
    (near_center (mem_strip_center p.V_pos (c.h x)))] with y hy t b
  by_cases ha : y ∈ c.e '' c.A 0
  · have hw : c.h y ∈ c.W 1000 := by
      obtain ⟨z, hz, rfl⟩ := ha
      rw [s.ok.left (s.active_core (by norm_num) hz)]
      exact s.active_wide (by norm_num) hz
    exact congrArg (fun d => s.Y t (y, b d)) (lead_near s.ok hw hy)
  exact s.look.zoned t _ ha _ _

private theorem multiY_slice (x b) :
    slice (s.multiY t) b =ᶠ[𝓝 x] slice (s.Y t) (b (lead c (c.h x))) :=
  (s.multiY_germ x).mono (fun _ hy => hy t b)

theorem multiY_good : Good s.multiY :=
  .spatial fun x => ⟨_, s.look.good.comp (.of_contDiff (pick c (lead c (c.h x.1))).contDiff),
    (continuous_fst.continuousAt.eventually (s.multiY_germ x.1)).mono (fun _ hy t => hy t _)⟩

omit [p.Ready] in
private theorem multiY_outer : ∃ r : ℝ, ∀ t x b, r < ‖x‖ → s.multiY t (x, b) = x :=
  s.look.outer.imp (fun _ h t x _ hx => h t x _ hx)

private theorem multiY_pos : ∃ ε, 0 < ε ∧ ∀ t x b, ε ≤ (fderiv ℝ (slice (s.multiY t) b) x).det :=
  s.look.pos.imp (fun _ h => ⟨h.1, fun t x b => by
    rw [(s.multiY_slice t x b).fderiv_eq]
    exact h.2 t (x, _)⟩)

theorem invY_good : Good s.invY := s.multiY_good.inv_joint s.multiY_outer s.multiY_pos

theorem multiY_moves (b) : Moves (fun t => slice (s.multiY t) b) :=
  Moves.slice s.multiY_good s.multiY_outer s.multiY_pos b

@[simp] theorem multiY_invY (x b) : s.multiY t (s.invY t (x, b), b) = x :=
  (s.multiY_moves b).right t x

@[simp] theorem invY_multiY (x b) : s.invY t (s.multiY t (x, b), b) = x :=
  (s.multiY_moves b).left t x

theorem gate (b) : Gate c (slice (s.multiY t) b) :=
  gate_of_moves s.ok (s.multiY_moves b) (t := t)
    ⟨fun x hx => ((s.look.space t _).jet x hx).congr (s.multiY_slice t x b),
      fun {x} hx => by rw [(s.multiY_slice t x b).fderiv_eq]; exact (s.look.space t _).inv hx⟩

omit [p.Ready] in
theorem multiY_core {x} (hx : x ∈ c.C 960) (b) :
    s.multiY t (c.e x, b) = s.site t (x, b) := by
  simp only [multiY, s.ok.left (s.ok.C.mono (by norm_num) hx)]
  exact s.look.flat t hx _

omit [p.Ready] in
theorem wide_y : Wide c (s.y t) :=
  (s.look.flat_zoned t).mono (s.active_wide (by norm_num))

theorem site_smooth : ContDiff ℝ ∞ (s.site t) :=
  smooth_byHeight s.ok (s.smooth_y t) (s.wide_y t)

theorem site_route (b) : Route p (slice (s.site t) b) := by
  have hd a : Sharp p 400 (fderiv ℝ (slice (s.y t) a)) (2 * p.a 878.3) :=
    static_sharp (s.look.qc_F t) a
  exact ⟨smooth_slice (s.site_smooth t) b,
    ((sharp_d_byHeight s.ok hd (s.wide_y t) b).order (by decide)).weaken (by spend [])⟩

omit [p.Ready] in
theorem site_angular {x} (hx : x ∈ c.C 950) (a b) :
    ‖s.site t (x, a) - s.site t (x, b)‖ ≤ (p.a 820 * s.R t)⁻¹ :=
  (s.look.static t (x := (x, b (lead c x))) hx).angular _

/-- Old label from flattened label and conversely. -/
def oldPt := byHeight c (s.leave t)
def newPt := byHeight c (s.enter t)

theorem old_height (x) : s.oldPt t x 2 = x.1 2 := s.leave_height t (_, _)
omit [p.Ready] in
theorem new_height (x) : s.newPt t x 2 = x.1 2 := s.enter_height t (_, _)

theorem old_id {x} (hx : x.1 ∉ c.A 0) : s.oldPt t x = x.1 :=
  s.leave_id t (x := (_, _)) hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem byHeight_back (m : World → E) (x) :
    byHeight c m (s.oldPt t x, x.2) = byHeight c (m ∘ s.back t) x := by
  simp only [byHeight, lead, s.old_height]; rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [p.Ready] in
theorem byHeight_into (m : World → E) (x) :
    byHeight c m (s.newPt t x, x.2) = byHeight c (m ∘ s.into t) x := by
  simp only [byHeight, lead, s.new_height]; rfl

@[simp] theorem old_new (x b) : s.oldPt t (s.newPt t (x, b), b) = x :=
  (s.byHeight_into t (s.leave t) (x, b)).trans (s.leave_enter t (x, _))

@[simp] theorem new_old (x b) : s.newPt t (s.oldPt t (x, b), b) = x :=
  (s.byHeight_back t (s.enter t) (x, b)).trans (s.enter_leave t (x, _))

theorem old_mem {x S} (h : c.A 0 ⊆ S) : s.oldPt t x ∈ S ↔ x.1 ∈ S :=
  s.leave_mem t (x := (_, _)) h
theorem new_mem {x S} (h : c.A 0 ⊆ S) : s.newPt t x ∈ S ↔ x.1 ∈ S :=
  s.enter_mem t (x := (_, _)) h

private theorem w_old : Wide c (s.leave t) :=
  (s.zoned_leave t).mono (s.active_wide (by norm_num))
omit [p.Ready] in
private theorem w_new : Wide c (s.enter t) :=
  (s.zoned_enter t).mono (s.active_wide (by norm_num))
private theorem w_chart : Wide c (s.focus t) :=
  (s.zoned_focus t).mono (s.active_wide (by norm_num))

theorem old_smooth : ContDiff ℝ ∞ (s.oldPt t) :=
  smooth_byHeight s.ok (s.smooth_leave t) (s.w_old t)

theorem new_smooth : ContDiff ℝ ∞ (s.newPt t) :=
  smooth_byHeight s.ok (s.smooth_enter t) (s.w_new t)

theorem old_route (b) : Route p (slice (s.oldPt t) b) :=
  ⟨smooth_slice (s.old_smooth t) b,
    (sharp_d_byHeight s.ok (s.sharp_leave t) (s.w_old t) b).weaken (by spend [])⟩

theorem new_route (b) : Route p (slice (s.newPt t) b) :=
  ⟨smooth_slice (s.new_smooth t) b,
    ((sharp_d_byHeight s.ok (s.sharp_enter t) (s.w_new t) b).order (by decide)).weaken (by spend [])⟩

theorem site_old (x b) : s.site t (s.oldPt t (x, b), b) = s.chart t (x, b) :=
  s.byHeight_back t (s.y t) (x, b)

theorem chart_new (x b) : s.chart t (s.newPt t (x, b), b) = s.site t (x, b) := by
  rw [← s.site_old, s.old_new]

theorem chart_qc : QC p 397 (2 * p.T) (Boost p • syncGen c)
    (s.chart t) univ univ (p.a 880.83) :=
  (qc_byHeight s.ok (s.qc_focus t) (s.w_chart t)).weaken (by spend [])

theorem chart_smooth : ContDiff ℝ ∞ (s.chart t) := (s.chart_qc t).smooth

theorem chart_sharp (b) : Sharp p 397 (slice (s.chart t) b) (p.a 880.42) :=
  (sharp_byHeight s.ok (s.sharp_focus t) (s.w_chart t) b).weaken (by spend [])

theorem chart_sharp_d (b) : Sharp p 397 (fderiv ℝ (slice (s.chart t) b)) (p.a 880.42) :=
  (sharp_d_byHeight s.ok (s.sharp_d_focus t) (s.w_chart t) b).weaken (by spend [])

theorem chart_comp (b) {g : R3 → E} {k A} (hk : k ≤ 397) (h : Sharp p k g A) :
    Sharp p k (g ∘ slice (s.chart t) b) (p.a 880.41 * A) := by
  have eq : g ∘ slice (s.chart t) b =
      (g ∘ slice (s.site t) b) ∘ slice (s.oldPt t) b :=
    funext fun _ => congrArg g (s.site_old t _ b).symm
  rw [eq]
  exact ((s.old_route t b).comp hk ((s.site_route t b).comp hk h)).weaken
    (by spend [h.nonneg univ_nonempty])

private theorem at_d (x) :
    jac (s.chart t) x = jac (s.focus t) (pick c (lead c x.1) x) :=
  (byHeight_slice s.ok (s.w_chart t) (mem_strip_center p.V_pos x.1) x.2).fderiv_eq

variable {x x' : Multi c} (hx : x.1 ∈ c.C 940)
include hx

theorem chart_inverse :
    ‖(jac (s.chart t) x).inverse‖ ≤ p.a 818.1 * s.R t := by
  rw [s.at_d]; exact s.focus_inverse t hx

theorem chart_short (hv : x'.1 2 = x.1 2) (hb : ‖x'.1 - x.1‖ ≤ (p.a 820)⁻¹) :
    ‖s.chart t x' - s.chart t x‖ ≤ (p.a 819 * s.R t)⁻¹ :=
  s.short t (x := (_, _)) (x' := (_, _)) hx hv hb

variable (h : Reach (syncGen c) (x' - x) (Boost p))
include h

theorem chart_rel :
    ‖(jac (s.chart t) x' - jac (s.chart t) x) * (jac (s.chart t) x).inverse‖ ≤ (p.a 701)⁻¹ := by
  simp only [s.at_d, lead, same_height h]
  exact s.relative t hx (pick_delta h _)

theorem chart_taper {l} (hl : l ∈ Icc (80 : ℝ) 920) :
    ‖s.chart t x' - s.chart t x‖ *
      ‖(fderiv ℝ (c.C.cut l) x.1).comp (jac (s.chart t) x).inverse‖ ≤ (p.a 701)⁻¹ := by
  rw [s.at_d]
  simp only [chart, byHeight, lead, same_height h]
  exact s.taper t (x := pick c (lead c x.1) x) hx (pick_delta h _) hl

end Scene

end Core

/-!
## Push through core chart

Flat to physical, through old or flattened coordinates. The extension
by zero is exact on the core, hence locally we have inverse charts too.
-/

section Send

namespace Scene

variable (s : Scene c) (t : ℝ)

variable (b : Angles c) {m : R3 → E}

/-- Old coordinates. -/
def pack (m : R3 → E) := c.push m ∘ slice (s.invY t) b

/-- Flattened coordinates. -/
def send (m : R3 → E) := s.pack t b (m ∘ slice (s.newPt t) b)

theorem pack_site (m : R3 → E) {x} (hx : x ∈ c.C 960) :
    s.pack t b m (s.site t (x, b)) = m x := by
  rw [pack, comp_apply, slice, ← s.multiY_core t hx, s.invY_multiY]
  exact s.ok.push_e _ (s.ok.C.mono (by norm_num) hx)

theorem pack_support (hm : support m ⊆ c.C 960) :
    support (s.pack t b m) ⊆ slice (s.site t) b '' support m := by
  intro y hy
  obtain ⟨x, hx, he⟩ := s.ok.push_support m (show s.invY t (y, b) ∈ _ from hy)
  exact ⟨x, hx, by rw [slice, ← s.multiY_core t (hm hx), he, s.multiY_invY]⟩

theorem send_chart (m : R3 → E) {x} (hx : x ∈ c.C 960) :
    s.send t b m (s.chart t (x, b)) = m x := by
  have ha : s.oldPt t (x, b) ∈ c.C 960 :=
    (s.old_mem t (s.active_core (by norm_num))).mpr hx
  rw [send, ← s.site_old, s.pack_site t b _ ha, comp_apply, slice, s.new_old]

omit [NormedSpace ℝ E] in
private theorem supp_new {l} (hl : 0 ≤ l) (hm : support m ⊆ c.C l) :
    support (m ∘ slice (s.newPt t) b) ⊆ c.C l :=
  fun x hx => (s.new_mem t (x := (x, b)) (s.active_core hl)).mp (hm hx)

theorem send_support (hm : support m ⊆ c.C 960) :
    support (s.send t b m) ⊆ slice (s.chart t) b '' support m := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := s.pack_support t b (s.supp_new t b (by norm_num) hm) hy
  exact ⟨s.newPt t (x, b), hx, s.chart_new t x b⟩

theorem pack_reach (hm : support m ⊆ c.C 960) :
    support (s.pack t b m) ⊆ closedBall 0 (reach p) :=
  (s.gate t b).export_reach (push_port s.ok (hm.trans (s.ok.C.mono (by norm_num))))

theorem send_reach (hm : support m ⊆ c.C 960) :
    support (s.send t b m) ⊆ closedBall 0 (reach p) :=
  s.pack_reach t b (s.supp_new t b (by norm_num) hm)

theorem pack_smooth (sm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (s.pack t b m) :=
  (s.ok.smooth_push sm).comp (smooth_slice (s.invY_good.smooth t) b)

theorem send_smooth (sm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (s.send t b m) :=
  s.pack_smooth t b (sm.comp (s.new_route t b).smooth)

private theorem send_chain (sm : ContDiff ℝ ∞ m) {x} (hx : x ∈ c.C 940) :
    fderiv ℝ (s.send t b m) (s.chart t (x, b)) ∘L jac (s.chart t) (x, b) = fderiv ℝ m x := by
  have h : s.send t b m ∘ slice (s.chart t) b =ᶠ[𝓝 x] m := by
    filter_upwards [s.ok.C.margin_mem (by constructor <;> norm_num) hx] with y hy
    exact s.send_chart t b m (s.ok.C.mono (by linarith only [p.tick_le]) hy)
  exact (fderiv_comp x ((s.send_smooth t b sm).differentiable (by simp) _)
    ((smooth_slice (s.chart_smooth t) b).differentiable (by simp) _)).symm.trans h.fderiv_eq

theorem send_d (sm : ContDiff ℝ ∞ m) {x} (hx : x ∈ c.C 940) :
    fderiv ℝ (s.send t b m) (s.chart t (x, b)) =
      fderiv ℝ m x ∘L (jac (s.chart t) (x, b)).inverse := by
  let d := jac (s.chart t) (x, b)
  have h : fderiv ℝ (s.send t b id) (s.chart t (x, b)) * d = 1 :=
    (s.send_chain t b contDiff_id hx).trans fderiv_id
  have hi : d.IsInvertible := by
    apply mat_isInvertible.mpr
    have hv := congrArg ContinuousLinearMap.det h
    rw [mat_det_mul, mat_det_one] at hv
    exact right_ne_zero_of_mul (ne_zero_of_eq_one hv)
  rw [← s.send_chain t b sm hx, ContinuousLinearMap.comp_assoc, hi.self_comp_inverse,
    ContinuousLinearMap.comp_id]

theorem send_d_support (hm : support m ⊆ c.C 940) :
    support (fderiv ℝ (s.send t b m)) ⊆ slice (s.chart t) b '' c.C 940 := by
  refine (subset_tsupport _).trans ((tsupport_fderiv_subset ..).trans (closure_minimal ?_ ?_))
  · exact (s.send_support t b (hm.trans (s.ok.C.mono (by norm_num)))).trans (image_mono hm)
  · have hc : IsCompact (c.C 940) :=
      s.ok.compact.of_isClosed_subset (s.ok.C.closed _) (s.ok.C.mono (by norm_num))
    exact (hc.image (smooth_slice (s.chart_smooth t) b).continuous).isClosed

variable {k : ℕ} {A : ℝ}

theorem pack_sharp (hk : k ≤ 397) (hm : support m ⊆ c.C 960) (h : Sharp p k m A) :
    Sharp p k (s.pack t b m) (p.a 880.42 * A) :=
  ((s.gate t b).export_sharp hk (push_port s.ok (hm.trans (s.ok.C.mono (by norm_num))))
    (h.push s.ok.toChartOk (by omega) (mapsTo_univ ..))).weaken (by spend [h.nonneg univ_nonempty])

theorem send_sharp (hk : k ≤ 397) (hm : support m ⊆ c.C 960) (h : Sharp p k m A) :
    Sharp p k (s.send t b m) (p.a 880.43 * A) :=
  (s.pack_sharp t b hk (s.supp_new t b (by norm_num) hm)
    ((s.new_route t b).comp hk h)).weaken (by spend [h.nonneg univ_nonempty])

open ContinuousLinearMap

private theorem pack_grad (hk : k ≤ 397) (sm : ContDiff ℝ ∞ m) (hm : support m ⊆ c.C 960)
    (h : Sharp p k (fderiv ℝ m) A) :
    Sharp p k (fderiv ℝ (s.pack t b m)) (p.a 880.43 * A) := by
  have j : Sharp p k (fderiv ℝ (c.push m)) (p.a 880.42 * A) := by
    rw [s.ok.push_fderiv (hm.trans (s.ok.C.mono (by norm_num))) sm]
    exact ((h.push s.ok.toChartOk
      (by omega) (mapsTo_univ ..)).bilin_one (compL ℝ R3 R3 E) (norm_compL_le ..)
      (s.ok.dh.order (by omega))).weaken (by spend [h.nonneg univ_nonempty])
  exact ((s.gate t b).export_gradient hk (s.ok.smooth_push sm)
    (push_port s.ok (hm.trans (s.ok.C.mono (by norm_num)))) j).weaken
      (by spend [h.nonneg univ_nonempty])

theorem send_grad (hk : k ≤ 397) (sm : ContDiff ℝ ∞ m) (hm : support m ⊆ c.C 960)
    (h : Sharp p k (fderiv ℝ m) A) :
    Sharp p k (fderiv ℝ (s.send t b m)) (p.a 880.44 * A) := by
  let f := slice (s.newPt t) b
  have hr : Route p f := s.new_route t b
  have j : Sharp p k (fderiv ℝ (m ∘ f)) (p.a 880.42 * A) := by
    rw [show fderiv ℝ (m ∘ f) = fun x => fderiv ℝ m (f x) ∘L fderiv ℝ f x from
      funext fun x => fderiv_comp x
        (sm.differentiable (by simp) _) (hr.smooth.differentiable (by simp) x)]
    exact ((hr.comp hk h).bilin_one (compL ℝ R3 R3 E) (norm_compL_le ..)
      (hr.sharp.order hk)).weaken (by spend [h.nonneg univ_nonempty])
  exact (s.pack_grad t b hk (sm.comp hr.smooth) (s.supp_new t b (by norm_num) hm)
    j).weaken (by spend [h.nonneg univ_nonempty])

end Scene

end Send

/-! ## Observations

Given physical fields with a section for each tuple, sample
at positions and cut at a window: the record. May flatten that record.
And may take the diagonal (same angle offset for all lanes), e.g.,
when querying a physical field independent of the angles.
-/

section Observe

def sync (c : Camera p) (a : Ang) : Angles c := fun _ => a

def diag (f : Multi c → E) (x : World) := f (x.1, sync c x.2)

section

omit [p.Ready]

theorem sync_smooth (c : Camera p) : ContDiff ℝ ∞ (sync c) :=
  contDiff_pi.mpr (fun _ => contDiff_id)

theorem smooth_diag {f : Multi c → E} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (diag f) :=
  h.comp (contDiff_fst.prodMk ((sync_smooth c).comp contDiff_snd))

theorem good_diag [CompleteSpace E] {f : ℝ → Multi c → E} (h : Good f) :
    Good (fun t => diag (f t)) :=
  h.comp (.of_contDiff (contDiff_fst.prodMk ((sync_smooth c).comp contDiff_snd)))

end

namespace Scene

variable (s : Scene c) (t : ℝ)
variable {k : ℕ} {A i : ℝ}

/-- Record through output mask. -/
def recordField (i : ℝ) (f : Multi c → E) (x : Multi c) :=
  c.C.cut i x.1 • f (s.site t x, x.2)

/-- Flatten tuple field. -/
def flat (m : Multi c → E) (x : Multi c) := m (s.oldPt t x, x.2)

theorem smooth_flat {m : Multi c → E} (h : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (s.flat t m) :=
  h.comp ((s.old_smooth t).prodMk contDiff_snd)

variable {f : Multi c → E}

theorem record_smooth (hi : window i) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (s.recordField t i f) :=
  ((cut_smooth s.ok.C hi.level).comp contDiff_fst).smul
    (h.comp ((s.site_smooth t).prodMk contDiff_snd))

theorem record_multiY (hi : window i) (f : Multi c → E) (x b) :
    s.recordField t i f (x, b) = c.C.cut i x • f (s.multiY t (c.e x, b), b) := by
  simp only [recordField]
  by_cases hx : c.C.cut i x = 0
  · simp [hx]
  rw [s.multiY_core t (s.ok.C.mono (by norm_num) (hi.support s.ok hx))]

theorem record_good [CompleteSpace E] {f : ℝ → Multi c → E} (hi : window i)
    (h : Good f) :
    Good (fun t => s.recordField t i (f t)) := by
  have g := s.multiY_good.comp (.of_contDiff ((s.ok.e.comp contDiff_fst).prodMk contDiff_snd))
  exact ((Good.of_contDiff ((cut_smooth s.ok.C hi.level).comp contDiff_fst)).smul
    (h.comp (g.prodMk (.of_contDiff contDiff_snd)))).congr (fun _ _ => s.record_multiY _ hi _ _ _)

theorem record_sharp (hi : window i) (hk : k ≤ 397) (b) (h : Sharp p k (slice f b) A) :
    Sharp p k (slice (s.recordField t i f) b) (p.a 880.43 * A) :=
  (((cut_sharp s.ok.C hi.level).order (hk.trans (by decide))).smul
    ((s.site_route t b).comp hk h)).weaken (by spend [h.nonneg univ_nonempty])

/-- Flattening preserves any mask that's constant on the inner zone. -/
theorem keep {θ : R3 → ℝ} {a} (h : ∀ x ∈ c.A 0, θ x = a) (x) :
    θ (s.oldPt t x) = θ x.1 := by
  by_cases hx : x.1 ∈ c.A 0
  · rw [h _ hx, h _ ((s.old_mem t subset_rfl).mpr hx)]
  rw [s.old_id t hx]

theorem keep_cut {n : Nest} (h : n.Ok c) (hi : i ∈ levels) (ha : c.A 0 ⊆ n i) (x) :
    n.cut i (s.oldPt t x) = n.cut i x.1 :=
  s.keep t (fun _ hx => (h.one hi (ha hx)).self_of_nhds) x

theorem record_flat (hi : window i) (f : Multi c → E) (x b) :
    s.flat t (s.recordField t i f) (x, b) = c.C.cut i x • f (s.chart t (x, b), b) := by
  simp [flat, recordField, s.keep_cut t s.ok.C hi.level (s.active_core hi.level.1), s.site_old]

/-- Recover single-angle QC from flattened tuple QC. -/
theorem recover (hk : k ≤ 397)
    {f : World → E} (hs : ContDiff ℝ ∞ f) (w : Wide c f)
    (h : MultiQC c k (s.flat t (byHeight c f)) A) :
    Ultra c k f (p.a 880.81 * A) := by
  refine s.unflatten t hk (ultra_multiQC s.ok (hs.comp (s.smooth_back t))
    (s.zoned_back t (s.active_wide (by norm_num)) w) ?_)
  rw [← show s.flat t (byHeight c f) = byHeight c (f ∘ s.back t) from
    funext (s.byHeight_back t f)]
  exact h

/-- Query at each single angle, through an output window. -/
def observe (i : ℝ) (f : R3 → E) (x : World) := c.C.cut i x.1 • f (s.y t x)

theorem observe_Y (hi : window i) (f : R3 → E) (x b) :
    s.observe t i f (x, b) = c.C.cut i x • f (s.Y t (c.e x, b)) :=
  s.record_multiY t hi (fun z => f z.1) x (sync c b)

theorem observe_cyclic (hi : window i) (f : R3 → E) : Cyclic (s.observe t i f) := by
  intro x b b' h; rw [s.observe_Y t hi, s.observe_Y t hi]
  exact congrArg (fun y => _ • f y) (s.look.cyclic t _ _ _ h)

theorem observe_quiet (hi : window i) (f : R3 → E) (r x) :
    s.observe t i f (probeShift r x) = s.observe t i f x := by
  rcases x with ⟨x, b⟩
  rw [probeShift, s.observe_Y t hi, s.observe_Y t hi]
  exact congrArg (fun y => c.C.cut i x • f y) (s.look.quiet t r (c.e x, b))

omit [p.Ready] in
theorem observe_zoned (i) (f : R3 → E) : Zoned (s.observe t i f) (c.A 0) :=
  fun x hx b b' => congrArg (fun y => c.C.cut i x • f y) (s.look.flat_zoned t _ hx b b')

theorem observe_good [CompleteSpace E] (hi : window i)
    {f : ℝ → R3 → E} (h : Good f) :
    Good (fun t => s.observe t i (f t)) :=
  good_diag (s.record_good hi (h.comp (.of_contDiff contDiff_fst)))

end Scene

end Observe

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
