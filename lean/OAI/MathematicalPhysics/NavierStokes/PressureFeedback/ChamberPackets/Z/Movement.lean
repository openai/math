module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.Tuples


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
## Parameter movements

QC through auxiliary parameters only. We test translations this way.
Push and pull on fixed charts preserve the estimates.
-/

section Param

variable {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {k n : ℕ} {A : ℝ}

def still (f : R3 → E) (x : R3 × B) := f x.1

section

variable {g : ι → B} {f : R3 × B → E} {d : Set B}

private theorem dirs_extra (hf : ContDiff ℝ ∞ f) (l) (x b) :
    gdirs (extra g) l f (x, b) = gdirs g l (fun a => f (x, a)) b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    rw [gdirs_cons, extra, gdir_extra (smooth_gdirs _ _ hf), funext ih]
    rfl

omit [p.Ready] in
theorem qc_still (g : ι → B) {f : R3 → E} (hf : ContDiff ℝ ∞ f) (ha : Sharp p k f A) :
    QC p k n (extra g) (still f) univ d A :=
  QC.of_spatial (.id ℝ R3) (fun _ => rfl) hf ha

def Scene.sendParam (s : Scene c) (t : ℝ) (b) (f : R3 × B → E) (z : R3 × B) :=
  s.send t b (slice f z.2) z.1

namespace Scene

variable (s : Scene c) (t : ℝ)

variable (b : Angles c)

private theorem sendParam_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (s.sendParam t b f) := by
  have sk := (smooth_slice (s.invY_good.smooth t) b).comp
    (contDiff_fst (F := B))
  exact (s.ok.edge.comp sk).smul
    (hf.comp (((s.new_route t b).smooth.comp (s.ok.h.comp sk)).prodMk contDiff_snd))

private theorem dirs_send (hf : ContDiff ℝ ∞ f) (l) (v) :
    slice (gdirs (extra g) l (s.sendParam t b f)) v =
      s.send t b (slice (gdirs (extra g) l f) v) := by
  funext x
  rw [slice, dirs_extra (s.sendParam_smooth t b hf)]
  let a := c.edge (s.invY t (x, b))
  let y := s.newPt t (c.h (s.invY t (x, b)), b)
  have hy := hf.comp (contDiff_const (c := y) |>.prodMk (contDiff_id (E := B)))
  change _ = a • gdirs (extra g) l f (y, v)
  rw [dirs_extra hf]
  exact congrFun (gdirs_map g l (a • ContinuousLinearMap.id ℝ E) hy) v

theorem qc_send (hk : k ≤ 397)
    (h : QC p k n (extra g) f univ d A) (hs : ∀ v, support (slice f v) ⊆ c.C 960) :
    QC p k n (extra g) (s.sendParam t b f) univ d (p.a 880.43 * A) where
  nonneg := by spend [h.nonneg]
  smooth := s.sendParam_smooth t b h.smooth
  bound l hl v hv := by
    rw [s.dirs_send t b h.smooth, mul_left_comm]
    refine s.send_sharp t b hk ?_ (h.bound l hl v hv)
    intro x hx; by_contra hz
    apply hx
    have eq : (fun v => f (x, v)) = fun _ => 0 :=
      funext fun v => by_contra (fun h => hz (hs v h))
    rw [slice, dirs_extra h.smooth, eq, gdirs_zero]

theorem family_send (hf : ContDiff ℝ ∞ f) (hs : ∀ v, support (slice f v) ⊆ c.C 960) :
    Family (s.sendParam t b f) (reach p) :=
  ⟨s.sendParam_smooth t b hf, fun v => s.send_reach t b (hs v)⟩

end Scene

def watch (y : R3 → R3) (f : R3 × B → E) (x : R3 × B) := f (y x.1, x.2)

omit [p.Ready] in
theorem qc_watch {y} (hy : ContDiff ℝ ∞ y)
    {P} (hp : 0 ≤ P)
    (hc : ∀ {f : R3 → E} {D}, Sharp p k f D → Sharp p k (f ∘ y) (P * D))
    (h : QC p k n (extra g) f univ d A) :
    QC p k n (extra g) (watch y f) univ d (P * A) := by
  have sm := h.smooth.comp ((hy.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨mul_nonneg hp h.nonneg, sm, fun l hl v hv => ?_⟩
  have eq : slice (gdirs (extra g) l (watch y f)) v = slice (gdirs (extra g) l f) v ∘ y :=
    funext fun x => (dirs_extra sm _ _ _).trans (dirs_extra h.smooth _ (y x) _).symm
  rw [eq, mul_left_comm]; exact hc (h.bound l hl v hv)

end

section

variable {g : ι → R3 × B} {f : R3 × B → E}

def play (b : B) (x : R3 × (R3 × B)) := (x.1, b) + x.2
/-- Joint translation of spatial and parameter variables about `b`.
Thus QC can equivalently be tested on samples at translation zero,
with the generators acting only on the translation parameter. -/
def sample (b : B) (f : R3 × B → E) := f ∘ play b

private theorem play_smooth (b : B) : ContDiff ℝ ∞ (play b) :=
  (contDiff_fst.prodMk contDiff_const).add contDiff_snd

private theorem play_gen (b : B) (x) (i) : fderiv ℝ (play b) x (extra g i) = g i := by
  have he := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk (hasFDerivAt_const b x)).add
    hasFDerivAt_snd).fderiv
  exact (DFunLike.congr_fun he (extra g i)).trans (zero_add _)

omit [p.Ready] in
theorem qc_sample (h : QC p k n g f univ univ A) (b) :
    QC p k n (extra g) (sample b f) univ univ A :=
  h.reparam (play_smooth b) (play_gen b)
    (fun v _ => ⟨b + v.2, trivial, v.1, fun _ => Prod.ext (add_comm ..) rfl, mapsTo_univ ..⟩)

omit [p.Ready] in
theorem qc_of_sample (hf : ContDiff ℝ ∞ f)
    (h : ∀ b, QC p k n (extra g) (sample b f) univ {0} A) :
    QC p k n g f univ univ A :=
  (qc_movement hf play (fun b _ => play_smooth b) (fun b _ => play_gen b)
    (fun _ _ _ => add_zero _)).mpr ⟨(h 0).nonneg, fun b _ => h b⟩

end

section

variable {g : ι → B} {f : R3 × B → E}

private theorem reach_extra {x r} (h : Reach (extra g) x r) :
    Reach g x.2 r := by
  induction h with
  | zero hd => exact .zero hd
  | step _ i t ht ih => exact ih.step i t ht

/-- Interpolate near zero for movement: rough QC globally for
boosted generators to double depth, plus tiny fixed-slice norm
through the boost reach, implies tiny unboosted QC at zero translation. -/
theorem tiny_zero [CompleteSpace E]
    (h : QC (micro p) 390 (2 * p.T) (extra (Boost p • g)) f univ univ (p.V ^ 2))
    (ha : ∀ v, Reach g v (Boost p) → Sharp (micro p) 390 (slice f v) (p.a 700.000001)⁻¹) :
    QC (micro p) 390 p.T (extra g) f univ {0} (p.a 700.0000001)⁻¹ := by
  rw [show extra (Boost p • g) = Boost p • extra g by ext <;> simp [extra]] at h
  let C := (p.a 700.000001)⁻¹
  have gap : Gap (2 * p.T) (p.V ^ 2) C := p.gap (by omega) p.double_T (by spend []) (by spend [])
  have bp : 0 < Boost p := by spend []
  refine (h.interp_shrink gap (fun _ _ => mapsTo_univ ..) ?_ le_rfl
    ((p.fee_top p.double_T (by decide)).trans (by spend []))).weaken (by spend [])
  rintro _ rfl z hz
  exact ha _ (by simpa using reach_extra (reach_resize bp hz))

end

end Param

/-!
## Movement geometry

Move positions and angles with a taper. Two regimes:
* standard generators, outer-core taper;
* shorter horizontal steps, free taper.

The derivative perturbation is tiny in supremum for moderate generator
displacements. Higher bounds in E use both direct fixed-parameter estimates
and QC, then interpolation. This allows movement along the large
compensated vectors.
-/

section Swing

variable {η : R3 → ℝ} {A : ℝ} {g : Gen → Multi c}

/-- Taper conditions associated with motion generators. -/
structure Taper (c : Camera p) (g : Gen → Multi c) (η : R3 → ℝ) : Prop where
  abs (x) : |η x| ≤ 1
  smooth : ContDiff ℝ ∞ η
  sharp : Sharp p 400 η (p.a 816)
  sharp_d : Sharp p 400 (fderiv ℝ η) (p.a 816)
  supp : support η ⊆ c.C 940
  thin (i) : ∃ r : ℝ, |r| ≤ 1 ∧ g i = r • syncGen c i
  kind : (∃ l ∈ Icc (80 : ℝ) 920, η = c.C.cut l) ∨
    (∀ v, Reach g v (Boost p) → ‖v.1‖ ≤ (p.a 820)⁻¹)

namespace Taper

theorem core (ok : c.Ok) {l} (hl : l ∈ Icc (80 : ℝ) 920) :
    Taper c (syncGen c) (c.C.cut l) := by
  have lev : l ∈ levels := ⟨(by norm_num : (0 : ℝ) ≤ 80).trans hl.1, hl.2.trans (by norm_num)⟩
  have h := ok.C.mem lev
  exact ⟨fun x => by rw [abs_of_nonneg (h x).1]; exact (h x).2, cut_smooth ok.C lev,
    (cut_sharp ok.C lev).weaken (by spend []),
    ((ok.C.grad lev).sharp p.V_pos 0).weaken (by spend []),
    ok.C.support lev (by linarith only [p.tick_le, hl.2]),
    fun _ => ⟨1, by simp, (one_smul ..).symm⟩, .inl ⟨l, hl, rfl⟩⟩

omit [p.Ready] in
theorem reach (h : Taper c g η) {x r} (hx : Reach g x r) :
    Reach (syncGen c) x r := by
  induction hx with
  | zero hd => exact .zero hd
  | step _ i t ht ih =>
    obtain ⟨a, ha, eq⟩ := h.thin i
    rw [eq, smul_smul]
    apply ih.step
    rw [abs_mul]; exact (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) ha)).trans ht

omit [p.Ready] in
theorem qc (h : Taper c g η) {k} {m : Multi c → E} (hm : MultiQC c k m A) :
    QC p k p.T g m univ univ A :=
  hm.gens h.thin

end Taper

namespace Scene

variable (s : Scene c) (t : ℝ)

variable (b : Angles c)

def jump := sample b (s.chart t) - still (slice (s.chart t) b)

def cue (η : R3 → ℝ) (x : R3 × Multi c) :=
  η x.1 • s.jump t b x

/-- Movement displacement: send the tapered chart change to physical space. -/
def swing (η : R3 → ℝ) := s.sendParam t b (s.cue t b η)

variable (h : Taper c g η)

private theorem jump_d (x v) :
    jac (s.jump t b) (x, v) =
      jac (s.chart t) ((x, b) + v) - jac (s.chart t) (x, b) := by
  have d a := (smooth_slice (s.chart_smooth t) a).differentiable (by simp)
  change fderiv ℝ (fun x => slice (s.chart t) (b + v.2) (x + v.1) - slice (s.chart t) b x) x = _
  rw [fderiv_fun_sub (show DifferentiableAt ℝ (fun x =>
      slice (s.chart t) (b + v.2) (x + v.1)) x from
        (d _ _).comp x (differentiableAt_id.add_const _)) (d _ _), fderiv_comp_add_right]
  rfl

private theorem jump_smooth (v) :
    ContDiff ℝ ∞ (slice (s.jump t b) v) :=
  ((smooth_slice (s.chart_smooth t) (b + v.2)).comp
    (contDiff_id.add (contDiff_const (c := v.1)))).sub (smooth_slice (s.chart_smooth t) b)

omit [p.Ready] in
private theorem cue_support (v) :
    support (slice (s.cue t b η) v) ⊆ support η :=
  fun _ hx he => hx (by rw [slice, cue, he, zero_smul])

include h

private theorem cue_d (x v) :
    jac (s.cue t b η) (x, v) =
      η x • jac (s.jump t b) (x, v) +
        (fderiv ℝ η x).smulRight (s.jump t b (x, v)) :=
  fderiv_fun_smul (h.smooth.differentiable (by simp) x)
    ((s.jump_smooth t b v).differentiable (by simp) x)

private theorem cue_smooth (v) :
    ContDiff ℝ ∞ (slice (s.cue t b η) v) :=
  h.smooth.smul (s.jump_smooth t b v)

private theorem cue_qc :
    QC p 397 (2 * p.T) (extra (Boost p • g)) (s.cue t b η) univ univ (p.a 880.84) := by
  have q : QC p 397 (2 * p.T) (Boost p • g) (s.chart t) univ univ (p.a 880.83) := by
    apply (s.chart_qc t).gens
    intro i
    obtain ⟨r, hr, e⟩ := h.thin i
    exact ⟨r, hr, by rw [Pi.smul_apply, e, Pi.smul_apply, smul_comm]⟩
  exact ((qc_still _ h.smooth (h.sharp.order (by decide))).smul
    ((qc_sample q b).sub (qc_still _ (smooth_slice (s.chart_smooth t) b)
      (s.chart_sharp t b)))).weaken (by push_cast; spend [])

omit [p.Ready] in
private theorem cue_core (v) :
    support (slice (s.cue t b η) v) ⊆ c.C 960 :=
  (s.cue_support t b v).trans (h.supp.trans (s.ok.C.mono (by norm_num)))

private theorem swing_rough :
    QC p 390 (2 * p.T) (extra (Boost p • g)) (jac (s.swing t b η)) univ univ (p.V ^ 2) :=
  (((s.qc_send t b le_rfl (s.cue_qc t b h)
    (s.cue_core t b h)).order (show 390 + 1 ≤ _ by decide)).deriv_spatial p.V_pos).weaken
      (by push_cast; spend [])

open ContinuousLinearMap

omit h in
private theorem shift_sub {f : Angles c → R3 → E}
    (hf : ∀ a, Sharp p 397 (f a) (p.a 880.42)) (v : Multi c) :
    Sharp p 397 (fun x => f (b + v.2) (x + v.1) - f b x) (p.a 880.43) := by
  simp_rw [add_comm _ v.1]
  exact (((hf _).shift (mapsTo_univ ..)).sub (hf b)).weaken (by spend [])

private theorem swing_sharp (v) :
    Sharp p 390 (slice (jac (s.swing t b η)) v) (p.a 880.5) := by
  have j : Sharp p 397 (slice (s.jump t b) v) (p.a 880.43) :=
    shift_sub b (s.chart_sharp t) v
  have jd : Sharp p 397 (slice (jac (s.jump t b)) v) (p.a 880.43) := by
    unfold slice
    simp only [s.jump_d]
    exact shift_sub b (s.chart_sharp_d t) v
  have cd : Sharp p 397 (slice (jac (s.cue t b η)) v) (p.a 880.44) := by
    unfold slice
    simp only [s.cue_d t b h]
    exact (((h.sharp.order (by decide)).smul jd).add
      ((h.sharp_d.order (by decide)).bilin_one (smulRightL ℝ R3 R3)
        norm_smulRightL_le j)).weaken (by spend [])
  exact ((s.send_grad t b le_rfl (s.cue_smooth t b h v) (s.cue_core t b h v) cd).order
    (by decide)).weaken (by spend [])

-- Key smallness: apply relative Jacobian control to the first term;
-- for the cutoff derivative term use taper control or shortness of
-- the horizontal step.
private theorem swing_sup {v} (hv : Reach g v (Boost p)) (y) :
    ‖jac (s.swing t b η) (y, v)‖ ≤ (p.a 700.1)⁻¹ := by
  by_cases hy : jac (s.swing t b η) (y, v) = 0
  · rw [hy, norm_zero]; spend []
  obtain ⟨x, hx, rfl⟩ := s.send_d_support t b ((s.cue_support t b v).trans h.supp) hy
  let B := (jac (s.chart t) (x, b)).inverse
  let w := s.jump t b (x, v)
  let d := jac (s.jump t b) (x, v)
  let C := fderiv ℝ η x
  have hr : Reach (syncGen c) (((x, b) + v) - (x, b)) (Boost p) := by simpa using h.reach hv
  have ha : ‖d * B‖ ≤ (p.a 701)⁻¹ := by
    rw [show d = _ from s.jump_d t b x v]; exact s.chart_rel t hx hr
  have hb : ‖w‖ * ‖C.comp B‖ ≤ (p.a 701)⁻¹ := by
    rcases h.kind with ⟨l, hl, rfl⟩ | hk
    · exact s.chart_taper t hx hr hl
    have hshort : ‖w‖ ≤ (p.a 819 * s.R t)⁻¹ :=
      s.chart_short t hx (same_height hr) (by simpa [play] using hk v hv)
    spend [hshort, h.sharp_d.norm_le (mem_univ x), s.depth t,
      show ‖B‖ ≤ _ from s.chart_inverse t hx, C.opNorm_comp_le B]
  have he : jac (s.swing t b η) (slice (s.chart t) b x, v) =
      jac (s.cue t b η) (x, v) ∘L B :=
    s.send_d t b (s.cue_smooth t b h v) hx
  rw [he, s.cue_d t b h]
  change ‖η x • (d * B) + (C.comp B).smulRight w‖ ≤ _
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smulRight_apply]
  spend [ha, hb, h.abs x]

theorem swing_support (v) :
    support (slice (s.swing t b η) v) ⊆ slice (s.chart t) b '' support η :=
  (s.send_support t b (s.cue_core t b h v)).trans (image_mono (s.cue_support t b v))

/-- On the plateau, the displacement keeps up exactly with chart
movement in the combined space/angle direction. -/
theorem swing_on {x} (hx : η x = 1) (v) :
    s.chart t (x, b) + s.swing t b η (s.chart t (x, b), v) = s.chart t ((x, b) + v) := by
  rw [swing, sendParam]
  dsimp only
  rw [s.send_chart t b _ (s.ok.C.mono (by norm_num) (h.supp (ne_zero_of_eq_one hx))),
    slice, cue]
  simp [hx, jump, still, slice, sample, play]

theorem movement : Movement p g (s.swing t b η) where
  family := s.family_send t b (s.cue_qc t b h).smooth (s.cue_core t b h)
  start := by
    have eq (x) : s.cue t b η (x, 0) = 0 := by simp [cue, jump, still, slice, sample, play]
    funext x
    simp [slice, swing, sendParam, send, pack, Camera.push, eq]
  small := by
    refine tiny_zero (qc_micro (s.swing_rough t b h)) ?_
    intro v hv
    exact (micro_gain ((s.swing_sharp t b h v).weaken (by spend []))
      (fun _ _ => s.swing_sup t b h hv _)).weaken (by spend [])

end Scene

end Swing

/-!
## Recording a response

A dynamic field is a physical field with good parametric QC after
swinging. This property survives application of whole-space kernels.
If we query in the flattened core through which the taper is 1,
we have ordinary QC in flattened labels (tuple-wide).
-/

section Dynamic

variable {k l : ℕ} {A i : ℝ} {K : Op E} {g : Gen → Multi c} {η : R3 → ℝ}

/-- Taper is 1 around target. -/
def Buffer (p : CostBounds) (η : R3 → ℝ) (U : Set R3) : Prop :=
  ∀ x ∈ U, ∀ y, dist y x ≤ (p.a 814.9)⁻¹ → η y = 1

theorem buffer_cut {n : Nest} (h : n.Ok c) {i j} (hi : i ∈ levels)
    (hj : j ∈ levels) (hl : i + p.tick ≤ j) :
    Buffer p (n.cut j) (n i) :=
  fun _ hx _ hy => (h.one hj (h.mono hl (h.margin hi hx (hy.trans (by spend []))))).self_of_nhds

omit [p.Ready] in
theorem Buffer.subset {U V} (h : Buffer p η V) (hu : U ⊆ V) : Buffer p η U :=
  fun _ hx => h _ (hu hx)

theorem window.buffer (hi : window i) (ok : c.Ok) {j} (hj : j ∈ levels)
    (hle : i + 2 * p.tick ≤ j) :
    Buffer p (c.C.cut j) (Function.support (c.C.cut i)) := by
  have ht := p.tick_pos
  exact (buffer_cut ok.C (i := i + p.tick)
    ⟨add_nonneg hi.level.1 ht.le, by linarith only [hj.2, hle, ht]⟩
    hj (by linarith only [hle])).subset (ok.C.supp hi.level)

/-- Translation in tuple parameters, leaving space fixed. -/
def modulate (b : Angles c) (f : Multi c → E) (z : R3 × Multi c) := f (z.1, b + z.2.2)

omit [p.Ready] in
theorem modulate_smooth {f : Multi c → E} (h : ContDiff ℝ ∞ f) (b) :
    ContDiff ℝ ∞ (modulate b f) :=
  h.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd.snd))

theorem small_translation (c : Camera p) :
    ∀ᶠ v : Multi c in 𝓝 0, ‖v.1‖ ≤ (p.a 814.9)⁻¹ :=
  continuous_fst.norm.continuousAt.eventually (ge_mem_nhds (by simpa using
    (by spend [] : (0 : ℝ) < (p.a 814.9)⁻¹)))

namespace Scene

variable (s : Scene c) (t : ℝ)

/-- A physical field tested in compensated translations. -/
structure Dynamic (g : Gen → Multi c) (η : R3 → ℝ) (k : ℕ)
    (f : Multi c → E) (A : ℝ) : Prop where
  taper : Taper c g η
  smooth : ContDiff ℝ ∞ f
  qc (b) : AtZero p k g (moved (s.swing t b η) (modulate b f)) A

theorem dynamic_kernel (hK : Kernel p k l K)
    {f : Multi c → R3} (hf : Family f (reach p)) (h : s.Dynamic t g η k f A) :
    s.Dynamic t g η l (applySlices K f) (p.a 880.81 * A) :=
  ⟨h.taper, hK.smooth_joint hf, fun b => hK.moving (s.movement t b h.taper)
    ⟨modulate_smooth h.smooth b, fun v => hf.supp (b + v.2)⟩ (h.qc b)⟩

variable {f : Multi c → E}

/-- After flattening, recording has QC against all simultaneous generators. -/
theorem record_multiQC (hi : window i) (hk : k ≤ 397)
    (hu : Buffer p η (support (c.C.cut i)))
    (h : s.Dynamic t (syncGen c) η k f A) :
    MultiQC c k (s.flat t (s.recordField t i f)) (p.a 880.5 * A) := by
  have sm := s.smooth_flat t (s.record_smooth t hi h.smooth)
  apply qc_of_sample sm
  intro b
  have hw := qc_watch (smooth_slice (s.chart_smooth t) b)
    (by spend []) (fun j => s.chart_comp t b hk j) (h.qc b)
  have mask := qc_sample (multiQC s.ok
    ((s.ok.C.ultra hi.level).order (show k ≤ 400 by omega)) (zoned_blank _)) b
  have q := (mask.subset subset_rfl (subset_univ {0})).smul hw
  refine (q.weaken (show _ ≤ p.a 880.5 * A by spend [(h.qc b).nonneg])).congr
    (sm.comp ((contDiff_fst.prodMk contDiff_const).add contDiff_snd)) ?_
  rintro x _ v hv
  change v = 0 at hv; subst v
  filter_upwards [continuous_snd.continuousAt.eventually (small_translation c)]
  rintro ⟨y, v⟩ hd
  change s.flat t _ (y + v.1, b + v.2) = c.C.cut i (y + v.1) •
    f (s.chart t (y, b) + s.swing t b η (s.chart t (y, b), v), b + v.2)
  rw [s.record_flat t hi]
  by_cases hz : c.C.cut i (y + v.1) = 0
  · simp [hz]
  rw [s.swing_on t b h.taper (hu _ hz y (by simpa using hd))]
  rfl

end Scene

end Dynamic

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
