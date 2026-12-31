module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Canvas.Canvas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorReset

/-!
# Horizontal picture of the canvas (VI §JC2)

Pass from canvas coordinates (retained for calculations, especially
the collar construction) to final slab coordinates. The change is
independent of any shot.

* `clock`: temporal time coordinate agreeing with height above the
  unbent graph near the graph.
* `out`: global diffeomorphism (time change only).
* `sky`, `world`, `horizon`: final-coordinate versions of the unphysical
  and physical metrics and the CH label.
* `solution`, `cross`: properties on the horizon for the limiting web.
* `joins`: bottom compatibility, by reading old data through the seam.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Horizontalization

To make bottom time identically zero while keeping the metric sliced,
we interpolate temporal functions with a switch in a thin uniform
band.
-/

namespace Canvas
variable (a : Canvas) {p q : V 4} {x : V 3}

/-- Map to the final slab coordinates. -/
def out : V 4 ≃ₜ V 4 :=
  letI : Nonempty (V 4 ≃ₜ V 4) := ⟨.refl _⟩
  Classical.epsilon (Reset.Fit ∞ (fun q => Cone.ofSlice (a.u.g q)) a.u.K a.u.depth)

@[expose] def clock (q : V 4) := a.out q 0

variable [Static.API] [Quiet.EdgeAPI]

private lemma fit : Reset.Fit ∞ (fun q => Cone.ofSlice (a.u.g q)) a.u.K a.u.depth a.out := by
  obtain ⟨d, hd, b⟩ := a.span.band
  obtain ⟨F, h, -⟩ := Reset.reset_graph (by simp) le_rfl a.span.cd_depth
    (b := a.u.b) (fun _ => rfl) (fun _ => a.span.b_range.1) hd
    (c := fun q => Cone.ofSlice (a.u.g q)) (fun p hp e => (b p hp e).2)
    (fun _ hp => (a.reg hp).sliced.temporal)
  exact Classical.epsilon_spec ⟨F, h⟩

lemma clock_cd : ContDiff ℝ ∞ a.clock := contDiff_pi.mp a.fit.cd 0

@[simp] lemma sp_out : sp (a.out q) = sp q := a.fit.sp_eq q

lemma tx_clock (q) : tx (a.clock q) (sp q) = a.out q := by
  rw [← a.sp_out, clock, tx_sp]

lemma clock_base : a.clock =ᶠ[𝓝 (a.u.base x)] a.u.depth := a.fit.low (by simp)

@[simp] lemma out_base : a.out (a.u.base x) = tx 0 x := by
  rw [← tx_clock, a.clock_base.eq_of_nhds, NP.Leg.depth_base, NP.Leg.sp_base]

lemma clock_nonneg : 0 ≤ a.out q 0 ↔ 0 ≤ a.u.depth q := by
  have h := (a.fit.strict (sp q)).le_iff_le (a := a.u.b (sp q)) (b := q 0)
  rw [tx_sp, ← NP.Leg.base, a.out_base, tx_zero] at h
  exact h.trans sub_nonneg.symm

lemma clock_zero : a.out q 0 = 0 ↔ a.u.depth q = 0 := by
  have h := (a.fit.strict (sp q)).injective.eq_iff (a := q 0) (b := a.u.b (sp q))
  rw [tx_sp, ← NP.Leg.base, a.out_base, tx_zero] at h
  exact h.trans sub_eq_zero.symm

lemma out_chart (q) : Chart ∞ a.out q := by
  rw [← funext a.tx_clock]
  exact Chart.tri (by simp) (Eventually.of_forall fun _ => a.clock_cd.contDiffAt)
    (zero_lt_one.trans_le (a.fit.vert q)).ne'

lemma dout (q v : V 4) :
    fderiv ℝ a.out q v 0 = grad a.clock q ⬝ᵥ v := by
  rw [← funext a.tx_clock, triangular (a.clock_cd.differentiable (by simp) q), tx_zero, d_dot]

omit [Static.API] [Quiet.EdgeAPI] in
lemma out_left (q) : a.out.symm ∘ a.out =ᶠ[𝓝 q] id := Eventually.of_forall a.out.symm_apply_apply

lemma back_chart (p) : Chart ∞ a.out.symm p := by
  obtain ⟨q, rfl⟩ := a.out.surjective p
  exact (a.out_chart _).inverse (a.out_left _)

lemma out_n (q) : Chart a.n a.out q := (a.out_chart q).mono a.n_one a.n_top

lemma back_n (p) : Chart a.n a.out.symm p := (a.back_chart p).mono a.n_one a.n_top

lemma base_near : a.out.symm =ᶠ[𝓝 (tx 0 x)] a.u.shift := by
  rw [← a.out_base]
  apply (a.out_chart _).transfer
  filter_upwards [a.clock_base] with q hq
  rw [Homeomorph.symm_apply_apply, ← a.tx_clock, hq, NP.Leg.shift_depth]

end Canvas

@[expose] section
open SmoothBranching.Extensions

/-!
## The metrics after horizontalization
-/

section
open SmoothBranching.Coord
variable {g : V 4 → Mat 4 4} {f : V 4 → ℝ} {p v : V 4}

lemma bil_grad (hs : (g p).det ≠ 0) (f) (v) :
    bil (g p) v (gradUp g f p) = fderiv ℝ f p v := by
  rw [d_dot]
  exact bil_raise_right hs _ _

/-- Future null generator minus-gradient of the horizon defining function. -/
structure Flag (g : V 4 → Mat 4 4) (f : V 4 → ℝ) (p v : V 4) : Prop where
  time : 0 < v 0
  null : bil (g p) v v = 0
  pair (w) : bil (g p) w v = -fderiv ℝ f p w

lemma Flag.eq (h : Flag g f p v) (hs : Sliced (g p)) : gradUp g f p = -v :=
  ext_bil_right hs.det_ne fun w => by rw [bil_grad hs.det_ne, bil_neg_right, h.pair, neg_neg]

lemma Flag.optical (h : Flag g f p v) (hs : Sliced (g p)) : Bichar.Optical g f p := by
  change grad f p ⬝ᵥ gradUp g f p = 0 ∧ gradUp g f p 0 < 0
  rw [h.eq hs, ← d_dot, ← bil_grad hs.det_ne, h.eq hs,
    bil_neg_left, bil_neg_right, neg_neg, Pi.neg_apply]
  exact ⟨h.null, neg_neg_of_pos h.time⟩

lemma Flag.ray (h : Flag g f p v) (hs : Sliced (g p)) :
    Eikonal.direction g f p = (v 0)⁻¹ • v := by
  change (gradUp g f p 0)⁻¹ • gradUp g f p = _
  rw [h.eq hs, Pi.neg_apply, inv_neg, neg_smul_neg]

lemma optical_scale {g' : V 4 → Mat 4 4} {t : ℝ} (h : Bichar.Optical g f p)
    (ht : 0 < t) (he : g' p = t • g p) : Bichar.Optical g' f p := by
  rw [Bichar.Optical, he, mat_inv_real_smul, smul_bil, h.1, mul_zero,
    Matrix.smul_mulVec, Pi.smul_apply]
  exact ⟨rfl, mul_neg_of_pos_of_neg (inv_pos.mpr ht) h.2⟩

lemma ray_scale {g' : V 4 → Mat 4 4} {t : ℝ} (ht : 0 < t) (he : g' p = t • g p) :
    Eikonal.direction g' f p = Eikonal.direction g f p := by
  unfold Eikonal.direction
  simp only [he, mat_inv_real_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (inv_ne_zero ht.ne'), mul_one]

namespace Canvas
variable (a : Canvas) {q : V 4} {x : V 3}

def sky := pullback a.out.symm a.u.g
def world := pullback a.out.symm a.u.physical
def horizon := a.h ∘ a.out.symm

@[simp] lemma horizon_out (q) : a.horizon (a.out q) = a.h q := by simp [horizon]

lemma world_scale (q) : a.world (a.out q) = (a.u.Ω q)⁻¹ ^ 2 • a.sky (a.out q) :=
  pull_scaled (by rw [a.out.symm_apply_apply]; rfl)

variable [Static.API] [Quiet.EdgeAPI]

lemma sky_out (q) : pullback a.out a.sky q = a.u.g q :=
  (a.out_chart q).pull_left (a.out_left q)

lemma world_out (q) : pullback a.out a.world q = a.u.physical q := (a.out_chart q).pull_left (a.out_left q)

lemma sky_bil (q u v) :
    bil (a.sky (a.out q)) (fderiv ℝ a.out q u) (fderiv ℝ a.out q v) = bil (a.u.g q) u v := by
  rw [← bil_pull, a.sky_out]

structure Light (q : V 4) : Prop where
  reg : a.Reg q
  up : (Cone.ofSlice (a.u.g q)).temporal (grad a.clock q)

lemma light (hq : q ∈ a.u.K) : ∀ᶠ p in 𝓝 q, a.Light p := by
  have h := a.reg hq
  have hc := h.metric.contDiffAt.continuousAt.tendsto.cone_ofSlice h.sliced h.metric.eventually_isSymm
  filter_upwards [a.regular hq, Reset.eventually_temp hc (by simp) a.clock_cd (a.fit.temp hq)]
  exact fun _ => Light.mk

variable {a : Canvas}

lemma Light.metric (h : a.Light q) : IsMetricAt a.k a.sky (a.out q) :=
  have hm : IsMetricAt a.k a.u.g (a.out.symm (a.out q)) := by
    rw [a.out.symm_apply_apply]; exact h.reg.metric.of_le a.kj
  hm.pullback (a.back_n _).cd (a.back_n _).det

lemma Light.sliced (h : a.Light q) : Sliced (a.sky (a.out q)) := by
  have hs : Sliced (a.u.g (a.out.symm (a.out q))) := by rw [a.out.symm_apply_apply]; exact h.reg.sliced
  refine sliced_iff_pos.mpr ⟨hs.toLorentz.pull (a.back_n _).det, ?_⟩
  intro v hv hz
  obtain ⟨v, rfl⟩ := (a.out_chart q).invertible.surjective v
  rw [a.sky_bil]
  exact h.reg.sliced.good.temporal_spacelikeKer h.up ((a.dout ..).symm.trans hv)
    (fun e => hz (by rw [e, map_zero]))

lemma Light.flag (h : a.Light q) (hf : Flag a.u.g a.h q v) (hd : DifferentiableAt ℝ a.h q) :
    Flag a.sky a.horizon (a.out q) (fderiv ℝ a.out q v) := by
  constructor
  · rw [dout]
    exact h.up v (h.reg.sliced.causal_iff.mpr ⟨hf.null.le, hf.time.le⟩)
      (fun e => hf.time.ne' (congrArg (fun w : V 4 => w 0) e))
  · rw [sky_bil, hf.null]
  intro w
  obtain ⟨w, rfl⟩ := (a.out_chart q).invertible.surjective w
  have hc : DifferentiableAt ℝ a.horizon (a.out q) :=
    DifferentiableAt.comp _ (by rwa [a.out.symm_apply_apply]) (a.back_n _).diff
  rw [sky_bil, hf.pair, eval_chain (h := a.h) hc (a.out_chart q).diff
    (Eventually.of_forall a.horizon_out)]

variable (a : Canvas)

def spear (q) := gradUp a.c.g a.box.w q

lemma flag (hq : q ∈ a.u.K) (hz : a.h q = 0) :
    ∀ᶠ p in 𝓝 q, Flag a.sky a.horizon (a.out p) (fderiv ℝ a.out p (a.spear p)) := by
  have hb := a.boxed_zero hq hz
  have hn : (a.j : ℕ∞ω) ≠ 0 := (zero_lt_one.trans_le (a.n_one.trans a.nj)).ne'
  filter_upwards [a.light hq, (a.span.seam hb).g, (a.h_box hb).eventuallyEq_nhds,
    (a.optical hb ((a.h_box hb).eq_of_nhds.symm.trans hz)).2] with p hp hg he ho
  have hd := (ho.1.differentiableAt hn).hasFDerivAt.const_sub a.box.a
  have hh := hd.congr_of_eventuallyEq he
  refine hp.flag ⟨ho.2.1, by rw [hg]; exact ho.2.2, fun w => ?_⟩ hh.differentiableAt
  rw [hg, spear, bil_grad (hg ▸ hp.reg.sliced.det_ne), hh.fderiv,
    neg_apply, neg_neg]

lemma horizon_label : Label a.k (a.out '' a.u.K) a.horizon := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨h, hn, hd⟩ := a.label hq
  rw [a.horizon_out]
  refine ⟨h, fun hz => (a.out_chart q).transfer ?_, fun hz => ?_⟩
  · simpa using hn hz
  · exact ContDiffAt.comp _ (by rw [a.out.symm_apply_apply]; exact (hd hz).of_le a.kj)
      ((a.back_n _).cd.of_le a.kn)

lemma solution (hq : q ∈ a.u.K) (hz : a.h q = 0) :
    Eikonal.Solution a.sky a.horizon (a.out q) := by
  have hl := a.light hq
  have hd := (a.horizon_label (mem_image_of_mem _ hq)).2.2 (by rwa [a.horizon_out])
  refine ⟨⟨hl.self_of_nhds.metric.contDiffAt.of_le a.ktwo,
    (a.out_chart q).transfer (hl.mono fun _ h => h.sliced)⟩,
    hd.of_le a.ktwo, (a.out_chart q).transfer ?_⟩
  filter_upwards [hl, a.flag hq hz]
  exact fun _ h hf => hf.optical h.sliced

lemma cross (hq : q ∈ a.u.K) (hz : a.h q = 0) (ho : a.u.Ω q = 0) :
    0 < fderiv ℝ (-(a.u.Ω ∘ a.out.symm)) (a.out q) (Eikonal.direction a.sky a.horizon (a.out q)) := by
  have hf := (a.flag hq hz).self_of_nhds
  have hl := (a.light hq).self_of_nhds
  have hb := a.boxed_zero hq hz
  have ht := (a.fold.shape.transverse hb.1 (a.optical hb ((a.h_box hb).eq_of_nhds.symm.trans hz)).1
    ((a.span.seam hb).Ω.eq_of_nhds.symm.trans ho)).2
  have hd := hl.reg.cd.differentiableAt (zero_lt_one.trans_le (a.n_one.trans a.nj)).ne'
  have hc : DifferentiableAt ℝ (a.u.Ω ∘ a.out.symm) (a.out q) :=
    DifferentiableAt.comp _ (by rwa [a.out.symm_apply_apply]) (a.back_n _).diff
  have hs : Sliced (a.c.g q) := (a.span.seam hb).g.eq_of_nhds ▸ hl.reg.sliced
  rw [hf.ray hl.sliced, map_smul]
  refine mul_pos (inv_pos.mpr hf.time) ?_
  rw [hc.hasFDerivAt.neg.fderiv, neg_apply, neg_pos,
    eval_chain (h := a.u.Ω) hc (a.out_chart q).diff (Eventually.of_forall fun _ =>
      congrArg a.u.Ω (a.out.symm_apply_apply _)),
    (a.span.seam hb).Ω.fderiv_eq, ← bil_grad hs.det_ne, bil_comm hs.isSymm]
  exact ht

lemma world_positive (hq : q ∈ a.u.K) (ho : 0 < a.u.Ω q) :
    ∀ᶠ p in 𝓝 (a.out q), ∃ t : ℝ, 0 < t ∧ a.world p = t • a.sky p :=
  (a.out_chart q).transfer ((a.Ω_pos hq ho).mono fun p hp =>
    ⟨_, sq_pos_of_pos (inv_pos.mpr hp), a.world_scale p⟩)

lemma world_optical (hq : q ∈ a.u.K) (hz : a.h q = 0) (ho : 0 < a.u.Ω q) :
    ∀ᶠ p in 𝓝 (a.out q), Bichar.Optical a.world a.horizon p := by
  filter_upwards [(a.solution hq hz).optical_near, a.world_positive hq ho]
  rintro p hp ⟨_, ht, he⟩
  exact optical_scale hp ht he

lemma world_regular [CurvatureAPI] (hq : q ∈ a.u.K) (ho : 0 < a.u.Ω q) :
    ∀ᶠ p in 𝓝 (a.out q), RicFlat a.k a.world p ∧ Sliced (a.world p) := by
  apply (a.out_chart q).transfer
  filter_upwards [a.light hq, a.Ω_pos hq ho] with p hp ho
  constructor
  · exact RicFlat.pull (by rw [Homeomorph.symm_apply_apply]; exact hp.reg.flat ho) a.ktwo (a.back_n _)
  · rw [world_scale]; exact hp.sliced.smul (by positivity)

end Canvas

end

/-!
## Reading both bottom data
-/

namespace Canvas
variable (a : Canvas) {p q : V 4} {x : V 3}

open SmoothBranching.Static SmoothBranching.Coord

variable [Static.API] [Quiet.EdgeAPI]
variable [SecondAPI]

lemma seed_data (hx : a.u.base x ∈ a.u.K) : sliceData a.world 0 =ᶠ[𝓝 x] a.row.leg.d := by
  have he := a.span.data hx
  rw [a.read_data] at he
  have eg := pullback_congr (a.base_near (x := x)) a.u.physical
  have ct : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id
  filter_upwards [ct.continuousAt.eventually eg.eventuallyEq_nhds, he]
  exact fun _ e h => (sliceData_congr e).trans h

lemma joins {b : Slab} {r : NP.Rig} {g : Fields}
    (hk : ∀ x, tx 0 x ∈ b.late.K → a.u.base x ∈ a.u.K)
    (hl : g.launch r = a.row.leg.seed.d) (hg : g.G = a.world) :
    Joins b g r a.row.sample a.row.mass := by
  constructor
  · intro x hx
    rw [hl]
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds
      (show rad x < 0.2 from hx.trans_lt (by norm_num)))).mono fun _ h => a.mark.launch h.le
  · intro x hx h
    rw [hg]
    refine (a.seed_data (hk _ hx)).trans ?_
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds
      (show rad x < 0.2 from h.trans (by norm_num)))).mono fun _ h => a.mark.fold h.le
  · intro x hx h
    rw [hg, hl]
    refine (a.seed_data (hk _ hx)).trans ?_
    exact (continuous_rad.continuousAt.eventually (lt_mem_nhds
      (show 0.126 < rad x from lt_trans (by norm_num) h))).mono fun _ h => a.leg.outer h.le

end Canvas

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
