module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Split estimate at the pin

The gap divided by the splitting height (and width) is known at the
pin angle on the zero seam. We use the transport formula, periodicity
and bunching to control its first jet also. This does not require
differentiability in the path parameter.

We then adjust the width for the new drive parameter, effectively
translating in height along the initial quadratic ribbon. The split
estimate ensures this is effective at the required order near the
pin. See `Seed.OK.advantage`: the linearized residual becomes strictly
more negative, to leading order. Here and for actual barriers we use
the negative second variation.

The width family extends to the whole path, with nonpositive rate
(strict except at zero) and the right margin on *both* sides at
tracking scale: see `Guide.OK.margin`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set _root_.Filter Graph
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type}

/-- A jet limit along a filter. -/
structure AtJet (l : Filter ι) (x : ι → E) (f : ι → E → F) (y : F) (D : E →L[ℝ] F) : Prop where
  value : Tendsto (fun i => f i (x i)) l (𝓝 y)
  diff : ∀ᶠ i in l, DifferentiableAt ℝ (f i) (x i)
  df : Tendsto (fun i => fderiv ℝ (f i) (x i)) l (𝓝 D)

namespace AtJet

variable {l : Filter ι} {x : ι → E} {f : ι → E → F} {y : F} {D : E →L[ℝ] F}

lemma of_tends {x₀ : E} {f₀ : E → F} (hf : TendsCAt 1 l f f₀ x₀)
    (hx : Tendsto x l (𝓝 x₀)) : AtJet l x f (f₀ x₀) (fderiv ℝ f₀ x₀) where
  value := hf.tendsto_apply hx
  df := (hf.fderiv_right (m := 0) (by simp)).tendsto_apply hx
  diff := ((tendsto_id.prodMk hx).eventually
    (hf.eventually_contDiffAt le_rfl (by decide))).mono
      fun i h => h.differentiableAt one_ne_zero

lemma andThen (h : AtJet l x f y D) {g : ι → F → G} {z : G} {A : F →L[ℝ] G}
    (k : AtJet l (fun i => f i (x i)) g z A) :
    AtJet l x (fun i => g i ∘ f i) z (A.comp D) where
  value := k.value
  diff := (h.diff.and k.diff).mono fun _ hi => hi.2.comp _ hi.1
  df := by
    refine ((continuous_fst.clm_comp continuous_snd).continuousAt.tendsto.comp
      (k.df.prodMk_nhds h.df)).congr' ?_
    filter_upwards [h.diff, k.diff] with i hi ki using (fderiv_comp _ ki hi).symm

lemma add (h : AtJet l x f y D) {g : ι → E → F} {z : F} {A : E →L[ℝ] F}
    (k : AtJet l x g z A) : AtJet l x (fun i => f i + g i) (y + z) (D + A) where
  value := h.value.add k.value
  diff := (h.diff.and k.diff).mono fun _ hi => hi.1.add hi.2
  df := (h.df.add k.df).congr' ((h.diff.and k.diff).mono fun _ hi => (fderiv_add hi.1 hi.2).symm)

lemma mul {f g : ι → E → ℝ} {a b : ℝ} {D A : E →L[ℝ] ℝ}
    (h : AtJet l x f a D) (k : AtJet l x g b A) :
    AtJet l x (fun i => f i * g i) (a * b) (a • A + b • D) where
  value := h.value.mul k.value
  diff := (h.diff.and k.diff).mono fun _ hi => hi.1.mul hi.2
  df := ((h.value.smul k.df).add (k.value.smul h.df)).congr'
    ((h.diff.and k.diff).mono fun _ hi => (fderiv_mul hi.1 hi.2).symm)

lemma unique [l.NeBot] (h : AtJet l x f y D) {z : F} {A : E →L[ℝ] F}
    (k : AtJet l x f z A) : y = z ∧ D = A :=
  ⟨tendsto_nhds_unique h.value k.value, tendsto_nhds_unique h.df k.df⟩

end AtJet
end

namespace Seed

variable {d : Drive} (s : Seed d)

/-- The gap, further scaled by `w`. -/
def scaled (u : Knob) (w : ℝ) (q : Q) := w * s.v u q
def seam (u : Knob) (w : ℝ) (x : Ang) := s.scaled u w (0, x)
def test (u : Knob) (w : ℝ) (x : Ang) :=
  max |s.seam u w x| ‖fderiv ℝ (s.seam u w) x‖

namespace OK

variable {s} (h : s.OK)
include h

lemma seam_cd (u w) {x} (hx : rad x = 1) : ContDiffAt ℝ 1 (s.seam u w) x :=
  contDiffAt_const.mul ((h.v_cd u (q := (0, x)) hx).comp x
    (contDiffAt_const.prodMk contDiffAt_id))

lemma max_val (u w) : ∃ x, rad x = 1 ∧
    ∀ y, rad y = 1 → |s.seam u w y| ≤ |s.seam u w x| := by
  obtain ⟨x, hx, hm⟩ := (isCompact_rad_eq 1).exists_isMaxOn (f := fun y => |s.seam u w y|)
    ⟨angle 0, rad_angle _⟩ fun y hy => (h.seam_cd u w hy).continuousAt.abs.continuousWithinAt
  exact ⟨x, hx, fun _ h => hm h⟩

lemma weight (u) :
    ∃ w ∈ Icc 0 1, (∀ x, rad x = 1 → s.test u w x ≤ 1) ∧
      ∃ x, rad x = 1 ∧ max w (s.test u w x) = 1 := by
  obtain ⟨x, hx, hm⟩ := (isCompact_rad_eq 1).exists_isMaxOn (f := s.test u 1)
    ⟨angle 0, rad_angle _⟩ fun y hy =>
      let c := h.seam_cd u 1 hy
      ContinuousAt.continuousWithinAt (c.continuousAt.abs.max (c.continuousAt_fderiv one_ne_zero).norm)
  by_cases hp : s.test u 1 x ≤ 1
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ hy => (hm hy).trans hp, x, hx, max_eq_left hp⟩
  replace hp := lt_of_not_ge hp
  let w := (s.test u 1 x)⁻¹
  have wx : w * s.test u 1 x = 1 := inv_mul_cancel₀ (zero_lt_one.trans hp).ne'
  have hw : w ∈ Icc 0 1 := ⟨inv_nonneg.mpr (zero_lt_one.trans hp).le, inv_le_one_of_one_le₀ hp.le⟩
  have e (y) (hy : rad y = 1) : s.test u w y = w * s.test u 1 y := by
    have e' : s.seam u w = fun z => w * s.seam u 1 z := by
      ext; simp [seam, scaled]
    rw [test, test, e', fderiv_const_mul ((h.seam_cd u 1 hy).differentiableAt one_ne_zero),
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1, mul_max_of_nonneg _ _ hw.1]
  refine ⟨w, hw, fun y hy => ?_, x, hx, ?_⟩
  · rw [e y hy]
    exact (mul_le_mul_of_nonneg_left (hm hy) hw.1).trans_eq wx
  · rw [e _ hx, wx, max_eq_right hw.2]

end OK

/-- Normalize by a weight and take an ultralimit. -/
structure Zoom {ι : Type} (l : Ultrafilter ι) (u : ι → Knob) (w : ι → ℝ) (a : ℝ) : Prop where
  seed : s.OK
  knob : Tendsto u l (𝓝[>] 0)
  weight : Tendsto w l (𝓝 a)
  nonneg : 0 ≤ a
  bound (i x) : rad x = 1 → s.test (u i) (w i) x ≤ 1
  tight (i) : ∃ x, rad x = 1 ∧ max (w i) (s.test (u i) (w i) x) = 1

lemma OK.zoom {ι : Type} {l : Ultrafilter ι} {u} {s : Seed d} (h : s.OK)
    (hu : Tendsto u l (𝓝[>] 0)) : ∃ w a, s.Zoom l u w a := by
  choose w hw b t using fun i => h.weight (u i)
  obtain ⟨a, ha, wa⟩ := compact_lim (u := l) isCompact_Icc (.of_forall hw)
  exact ⟨w, a, h, hu, wa, ha.1, b, t⟩

namespace Zoom

variable {s} {ι : Type} {l : Ultrafilter ι} {u w a} (h : s.Zoom l u w a)
include h

lemma jet {x} (hx : ∀ i, rad (x i) = 1) :
    ∃ v D, ‖D‖ ≤ 1 ∧ AtJet l x (fun i => s.seam (u i) (w i)) v D := by
  obtain ⟨v, -, hv⟩ := compact_lim (u := l) (x := fun i => s.seam (u i) (w i) (x i))
    (isCompact_Icc (a := (-1:ℝ))) (.of_forall fun i =>
      abs_le.mp (max_le_iff.mp (h.bound i _ (hx i))).1)
  obtain ⟨D, b, hd⟩ := compact_lim (u := l)
    (x := fun i => fderiv ℝ (s.seam (u i) (w i)) (x i))
    (isCompact_closedBall 0 1) (.of_forall fun i =>
      mem_closedBall_zero_iff.mpr (max_le_iff.mp (h.bound i _ (hx i))).2)
  exact ⟨v, D, mem_closedBall_zero_iff.mp b, hv, .of_forall fun i =>
    (h.seed.seam_cd _ _ (hx i)).differentiableAt one_ne_zero, hd⟩

variable [SpeedAPI]

lemma pinned {x} (hx : Tendsto x l (𝓝 d.src)) :
    Tendsto (fun i => s.seam (u i) (w i) (x i)) l (𝓝 a) := by
  have ht : Tendsto (fun i => s.seam (u i) (w i) d.src) l (𝓝 a) :=
    mul_one a ▸ h.weight.mul (h.seed.split.comp h.knob)
  obtain ⟨C, hC⟩ := exists_gt ‖fderiv ℝ angle d.src‖
  have nz' : d.src ≠ 0 := nz h.seed.drive.pin.dynamics.rad_src
  have ca := (contDiffAt_angle (k := 1) nz').continuousAt_fderiv one_ne_zero
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_ne_nhds nz').and (ca.norm.eventually (gt_mem_nhds hC)))
  refine ht.congr_dist (squeeze_zero' (by simp) ?_
    (show Tendsto (fun i => C * ‖x i - d.src‖) l (𝓝 0) by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul C))
  filter_upwards [hx.eventually (Metric.ball_mem_nhds _ hr)] with i hi
  rw [dist_comm, dist_eq_norm_sub]
  have e : s.seam (u i) (w i) = s.seam (u i) (w i) ∘ angle := by
    ext y; simp only [Function.comp, seam, scaled, v_angle]
  rw [e]
  have f (y) := (h.seed.seam_cd (u i) (w i) (rad_angle y)).differentiableAt one_ne_zero
  have g {y} (hy : dist y d.src < r) :=
    (contDiffAt_angle (k := 1) (hb hy).1).differentiableAt one_ne_zero
  refine (convex_ball d.src r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (f y).comp y (g hy)) (fun y hy => ?_) (Metric.mem_ball_self hr) hi
  rw [fderiv_comp y (f y) (g hy)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (max_le_iff.mp (h.bound i _ (rad_angle y))).2).trans
      (le_of_lt (hb hy).2)

lemma pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ι → E} {z : E} (hx : Tendsto x l (𝓝 z))
    (r : E → Q) (hr : ContDiffAt ℝ 1 r z) (hz : rad (r z).2 = 1)
    {v D} (initial : AtJet l (fun i => foot d (u i) (r (x i)))
      (fun i => s.seam (u i) (w i)) v D) :
    AtJet l x (fun i => s.scaled (u i) (w i) ∘ r)
      (s.m 0 (r z) * v)
      (s.m 0 (r z) • (D.comp (fderiv ℝ (foot d 0 ∘ r) z)) +
        v • fderiv ℝ (s.m 0 ∘ r) z) := by
  have fm := hr.tendsCAt.andThen ((h.seed.m_tends _ hz).reindex h.knob)
  have ff := hr.tendsCAt.andThen ((h.seed.foot_tends _ hz).reindex h.knob)
  have fe : TendsCAt 1 (l : Filter ι) (fun i y => w i * s.error (u i) (r y)) 0 z := by
    simpa using! (tendsCAt_const h.weight).mul
      (hr.tendsCAt.andThen ((h.seed.error_tends _ hz).reindex h.knob))
  have k := ((AtJet.of_tends fm hx).mul ((AtJet.of_tends ff hx).andThen initial)).add
    (AtJet.of_tends fe hx)
  rw [Pi.zero_apply, add_zero, fderiv_zero, Pi.zero_apply, add_zero] at k
  convert! k using 1
  ext i y
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp, seam, scaled]
  rw [h.seed.formula]
  ring

lemma recurrence {x z} (hx : Tendsto x l (𝓝 z)) (hz : rad z = 1)
    {v D} (endJet : AtJet l x (fun i => s.seam (u i) (w i)) v D)
    (n : ℕ) :
    ∃ y p A, (∀ i, rad (y i) = 1) ∧ AtJet l y (fun i => s.seam (u i) (w i)) p A ∧
      ‖A‖ ≤ 1 ∧ v = s.m 0 (n * d.P, z) * p ∧
      D = s.m 0 (n * d.P, z) • A.comp (fderiv ℝ (fun b => foot d 0 (n * d.P, b)) z) +
        p • fderiv ℝ (fun b => s.m 0 (n * d.P, b)) z := by
  let r : Ang → Q := fun b => (n * d.P, b)
  obtain ⟨p, A, b, j⟩ := h.jet fun i => h.seed.rad_foot (u i) (r (x i))
  have k := h.pull hx r (contDiffAt_const.prodMk contDiffAt_id) hz j
  have e : (fun i => s.scaled (u i) (w i) ∘ r) = fun i => s.seam (u i) (w i) := by
    ext i x
    have e := (h.seed.v_period (u i)).nsmul n (0, x)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, nsmul_eq_mul, zero_add, add_zero] at e
    exact congrArg (w i * ·) e
  rw [e] at k
  exact ⟨_, _, _, fun i => h.seed.rad_foot _ _, j, b, endJet.unique k⟩

/-- A nonzero limiting maximum absolute value can only occur near
the pin, by the zeroth-order recurrence. -/
lemma value_le {x} (hx : ∀ i, rad (x i) = 1)
    {v D} (j : AtJet l x (fun i => s.seam (u i) (w i)) v D) : |v| ≤ a := by
  choose b hb hm using fun i => h.seed.max_val (u i) (w i)
  obtain ⟨z, hz, bz⟩ := compact_lim (u := l) (isCompact_rad_eq 1) (.of_forall hb)
  obtain ⟨V, B, -, k⟩ := h.jet hb
  refine (le_of_tendsto_of_tendsto' j.value.abs k.value.abs (fun i => hm i _ (hx i))).trans ?_
  by_cases e : z = d.src
  · rw [tendsto_nhds_unique k.value (h.pinned (e ▸ bz)), abs_of_nonneg h.nonneg]
  obtain ⟨y, p, A, hy, jj, -, he, -⟩ := h.recurrence bz hz k 1
  have hlt := h.seed.m_lt (t := (1:ℕ) * d.P) (by simpa using h.seed.drive.P_pos) hz
    (by rwa [h.seed.pin_seam])
  apply le_of_not_gt
  intro hv
  have hp := le_of_tendsto_of_tendsto' jj.value.abs k.value.abs (fun i => hm i _ (hy i))
  have nn : 0 ≤ s.m 0 ((1:ℕ)*d.P, z) := (gain_pos ..).le
  exact (mul_lt_of_lt_one_left (h.nonneg.trans_lt hv) hlt).not_ge (by
    nth_rw 1 [he]
    rw [abs_mul, abs_of_nonneg nn]
    exact mul_le_mul_of_nonneg_left hp nn)

lemma derivative {x z} (hx : Tendsto x l (𝓝 z)) (hz : rad z = 1)
    {v D} (j : AtJet l x (fun i => s.seam (u i) (w i)) v D)
    (h0 : a = 0 ∨ z = d.src) : D = 0 := by
  by_contra ne
  obtain ⟨n, hn, hp⟩ := ((h.seed.seam_bunch (norm_pos_iff.mpr ne)).and (eventually_gt_atTop 0)).exists
  obtain ⟨y, p, A, hy, k, b, -, e⟩ := h.recurrence hx hz j n
  have tpos := mul_pos (Nat.cast_pos.mpr hp) h.seed.drive.P_pos
  have o : p • fderiv ℝ (fun b => s.m 0 (n*d.P, b)) z = 0 := by
    rcases h0 with ha|hz'
    · rw [abs_nonpos_iff.mp ((h.value_le hy k).trans_eq ha), zero_smul]
    · have ep : z = d.scene.pin (n*d.P) := by rwa [h.seed.pin_seam]
      rw [fderiv_fun_comp _ ((h.seed.m_tends (n*d.P, z) hz).contDiffAt.differentiableAt one_ne_zero)
        ((differentiableAt_const _).prodMk differentiableAt_id), ep, h.seed.dm_pin tpos]
      simp
  have nn : 0 ≤ s.m 0 (n*d.P, z) := (gain_pos ..).le
  apply (hn z hz).not_ge
  rw [e, o, add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left ((A.opNorm_comp_le _).trans
    (mul_le_of_le_one_left (norm_nonneg _) b)) nn

lemma pos : 0 < a := by
  refine h.nonneg.lt_of_ne' fun ha => ?_
  choose x hx e using h.tight
  obtain ⟨z, hz, xz⟩ := compact_lim (u := l) (isCompact_rad_eq 1) (.of_forall hx)
  obtain ⟨v, D, -, j⟩ := h.jet hx
  have hv := abs_nonpos_iff.mp ((h.value_le hx j).trans_eq ha)
  have e' := tendsto_nhds_unique
    ((h.weight.max (j.value.abs.max j.df.norm)).congr e) tendsto_const_nhds
  simp [hv, h.derivative xz hz j (Or.inl ha), ha] at e'

lemma terminal {t} (ht : 0 < t) {x} (hx : Tendsto x l (𝓝 (t, d.scene.pin t))) :
    AtJet l x (fun i => s.scaled (u i) (w i)) a 0 := by
  have hp := h.seed.drive.pin.rad_pin t
  obtain ⟨v, D, -, j⟩ := h.jet fun i => h.seed.rad_foot (u i) (x i)
  have y := ((h.seed.foot_tends (t, d.scene.pin t) hp).reindex h.knob).tendsto_apply hx
  rw [h.seed.foot_pin] at y
  have hd := h.derivative y h.seed.drive.pin.dynamics.rad_src j (Or.inr rfl)
  have hv := tendsto_nhds_unique j.value (h.pinned y)
  simpa [hv, hd, h.seed.m_pin, h.seed.dm_pin ht] using h.pull hx id contDiffAt_id hp j

end Zoom

namespace OK

variable [SpeedAPI] {s} (h : s.OK)
include h

theorem bound {M : ℝ} (hM : 1 < M) : ∀ᶠ u in 𝓝[>] 0, ∀ x, |s.v u (0, x)| < M := by
  refine ev_all_ultra (fun l hl x => ?_)
  obtain ⟨w, a, z⟩ := h.zoom (l := l) (tendsto_id.mono_left hl)
  obtain ⟨v, D, -, j⟩ := z.jet fun i => rad_angle (x i)
  have lt : |v| < a * M := (z.value_le (fun _ => rad_angle _) j).trans_lt
    (lt_mul_of_one_lt_right z.pos hM)
  filter_upwards [j.value.abs.eventually_lt (z.weight.mul_const M) lt,
    z.weight.eventually (lt_mem_nhds z.pos)] with u hu (hp : 0 < w u)
  simpa [seam, scaled, v_angle, abs_of_pos hp, hp] using hu

omit [SpeedAPI] in
private lemma vcd {p : Q} (hp : p.2 ≠ 0) (u) : ContDiffAt ℝ 1 (s.v u) p :=
  (h.gap_cd u).contDiffAt.comp p (contDiffAt_fst.prodMk
    ((contDiffAt_angle hp).comp p contDiffAt_snd))

private lemma pinned_pos {t} (ht : 0 < t) :
    TendsCAt 1 (𝓝[>] 0) s.v (fun _ => 1) (t, d.scene.pin t) := by
  let q : Q := (t, d.scene.pin t)
  let l := (𝓝[>] (0 : Knob)) ×ˢ 𝓝 q
  have c : ∀ᶠ p in l, ContDiffAt ℝ 1 (s.v p.1) p.2 :=
    (tendsto_snd.eventually (continuous_snd.continuousAt.eventually
      (eventually_ne_nhds (nz (h.drive.pin.rad_pin t))))).mono fun _ hp => h.vcd hp _
  suffices ∀ b : Ultrafilter (Knob × Q), ↑b ≤ l →
      Tendsto (fun p : Knob × Q => s.v p.1 p.2) b (𝓝 1) ∧
      Tendsto (fun p : Knob × Q => fderiv ℝ (s.v p.1) p.2) b (𝓝 0) by
    refine TendsCAt.succ (N := 0) ?_ (c.mono fun _ h => h.differentiableAt one_ne_zero)
      (.of_forall fun _ => differentiableAt_const _) ?_
    · exact (tendsto_iff_ultrafilter ..).mpr fun b hb => (this b hb).1
    · rw [fderiv_fun_const]
      exact TendsCAt.zero ((tendsto_iff_ultrafilter ..).mpr fun b hb => (this b hb).2)
        (c.mono fun _ h => h.continuousAt_fderiv one_ne_zero)
        (.of_forall fun _ => continuousAt_const)
  intro b hb
  obtain ⟨w, a, z⟩ := h.zoom (l := b) (tendsto_fst.mono_left hb)
  have j := z.terminal ht (tendsto_snd.mono_left hb)
  have n := z.weight.eventually (eventually_ne_nhds z.pos.ne')
  constructor
  · rw [← div_self z.pos.ne']
    refine (j.value.div z.weight z.pos.ne').congr' ?_
    filter_upwards [n] with p hp using mul_div_cancel_left₀ _ hp
  · rw [← smul_zero a⁻¹]
    refine ((z.weight.inv₀ z.pos.ne').smul j.df).congr' ?_
    filter_upwards [n, c.filter_mono hb] with p hp cp
    unfold scaled
    rw [fderiv_const_mul (cp.differentiableAt one_ne_zero), inv_smul_smul₀ hp]

/-- Joint convergence to value one and zero derivative at the pin. -/
theorem pinned (t) :
    TendsCAt 1 (𝓝[>] 0) s.v (fun _ => 1) (t, d.scene.pin t) := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul h.drive.P_pos (-t)
  let z := n • (d.P, (0:Ang))
  have k := h.pinned_pos (neg_lt_iff_pos_add'.mp hn)
  have e : (t + n • d.P, d.scene.pin (t + n • d.P)) = (t, d.scene.pin t) + z := by
    have p : d.scene.pin (t + n • d.P) = d.scene.pin t := h.drive.pin.pin_period.nsmul n t
    rw [p]
    simp [z]
  rw [e] at k
  exact ((tendsCAt_id.add (tendsCAt_fixed (c := z))).andThen k).congr
    (.of_forall fun p => (h.v_period p.1).nsmul n p.2) .rfl

end OK
end Seed

/-! ## A second-order limit -/

namespace Taylor

def secant (f : ℝ → ℝ) (p : ℝ × ℝ) := segDeriv f p.1 p.2 1

/-- The quadratic coefficient. -/
def coeff (f : ℝ → ℝ) := fderiv ℝ (secant f) (0, 0) (0, 1)

def remainder (f : ℝ → ℝ) (x : ℝ) := ((f x - f 0) / x - deriv f 0) / x

lemma diag (f x) : secant f (x, x) = deriv f x := by
  simp [secant, segDeriv_self]

/-- Second-order Taylor formula and the corresponding first-order
formula for the derivative. -/
lemma limits {ι : Type} {l : Filter ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (h : TendsCAt 2 l f g 0) {x : ι → ℝ} (hx : Tendsto x l (𝓝[≠] 0)) :
    Tendsto (fun i => remainder (f i) (x i)) l (𝓝 (coeff g)) ∧
    Tendsto (fun i => (deriv (f i) (x i) - deriv (f i) 0) / x i) l
      (𝓝 (2 * coeff g)) := by
  have hs : TendsCAt 1 l (fun i => secant (f i)) (secant g) (0, 0) := by
    have on : TendsCOn 2 l f g (segment ℝ 0 0) := by
      rw [segment_same]
      rintro _ rfl
      exact h
    exact (tendsCAt_fst.segDeriv tendsCAt_snd on le_rfl (by decide)).clm_apply tendsCAt_fixed
  have xt := hx.mono_right nhdsWithin_le_nhds
  have shift {y} (hy : Tendsto y l (𝓝 0)) :
      Tendsto (fun i => (secant (f i) (y i, x i) - secant (f i) (y i, 0)) / x i) l
        (𝓝 (coeff g)) := by
    simpa [div_eq_inv_mul] using! hs.tendsto_slope
      (hy.prodMk_nhds tendsto_const_nhds)
      (tendsto_const_nhds (x := ((0, 1) : ℝ × ℝ))) hx
  have e {a b} (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
      ∀ᶠ i in l, (b i - a i) * secant (f i) (a i, b i) = f i (b i) - f i (a i) := by
    filter_upwards [(tendsto_id.prodMk (ha.prodMk_nhds hb)).eventually
      (h.of_le (by decide)).eventually_segDeriv] with i hi
    dsimp at hi
    rw [← hi, secant, ← smul_eq_mul, ← map_smul]; simp
  have ne : ∀ᶠ i in l, x i ≠ 0 := hx.eventually self_mem_nhdsWithin
  constructor
  · refine (shift tendsto_const_nhds).congr' ?_
    filter_upwards [ne, e tendsto_const_nhds xt] with i hn he
    rw [remainder, diag, ← he, sub_zero, mul_div_cancel_left₀ _ hn]
  · rw [two_mul]
    refine ((shift xt).add (shift tendsto_const_nhds)).congr' ?_
    filter_upwards [ne, e tendsto_const_nhds xt, e xt tendsto_const_nhds] with i hn he hf
    have heq : secant (f i) (0, x i) = secant (f i) (x i, 0) :=
      mul_left_cancel₀ hn (by linear_combination he + hf)
    rw [diag, diag, heq]
    ring

end Taylor

/-! ## The residual as a function of the height level -/

lemma res_congr (g : MetricFn) {f h : Q → ℝ} {q : Q} (hq : rad q.2 = 1)
    (hf : DifferentiableAt ℝ f q) (hh : DifferentiableAt ℝ h q)
    (e : ∀ᶠ p in 𝓝 q, rad p.2 = 1 → f p = h p) :
    Aj.res (speed g) f q = Aj.res (speed g) h q := by
  have c := (Aj.cd_proj (m := 1) hq).differentiableAt one_ne_zero
  have k : f ∘ Aj.proj =ᶠ[𝓝 q] h ∘ Aj.proj := by
    have t : Tendsto Aj.proj (𝓝 q) (𝓝 q) :=
      by simpa [Aj.proj_eq hq] using c.continuousAt.tendsto
    exact (t.eventually e).mono fun p hp => hp (Aj.proj_mem p)
  have j := k.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rwa [Aj.proj_eq hq]) c, fderiv_comp _ (by rwa [Aj.proj_eq hq]) c,
    Aj.proj_eq hq] at j
  have tangent (v) : fderiv ℝ Aj.proj q (v 0, turn q.2 (h q) v) = (v 0, turn q.2 (h q) v) := by
    have a := (contDiffAt_angle (k := 1) (nz hq)).differentiableAt one_ne_zero
    have k := hasFDerivAt_fst (𝕜 := ℝ) (p := q) |>.prodMk (a.hasFDerivAt.comp q hasFDerivAt_snd)
    rw [show fderiv ℝ Aj.proj q = _ from k.fderiv]
    simp [fderiv_angle (nz hq), hq, turn_tangent]
  have n : normal q.2 (h q) (fderiv ℝ f q) = normal q.2 (h q) (fderiv ℝ h q) := by
    funext i
    dsimp only [normal]
    congr 1
    rw [← tangent, ← ContinuousLinearMap.comp_apply, j]
    rfl
  simp only [Aj.res, speed, speedAt, e.self_of_nhds hq, n]

open Graph.Elastic (pair)

namespace Drive

variable (d : Drive) (u : Knob) (L D : Q → ℝ) (q : Q)

/-- Height jet. -/
def curveJet (x : ℝ) : Jet :=
  (q, pair (d.r u) q - x • pair L q - x^2 • pair D q)

/-- The residual on the sheet (see `OK.curve_eq`). -/
def curve (x : ℝ) := speed (d.g u) (d.curveJet u L D q x)

/-- Linearized residual in direction minus L. -/
def linear (L : Q → ℝ) (q : Q) :=
  d.a u q * L q - fderiv ℝ L q (1, d.B u q)

lemma curveJet_zero : d.curveJet u L D q 0 = (d.Γ u).jet q := by
  simp [curveJet]; rfl

lemma linear_eq (L) (q) (hp : 0 < L q) :
    d.linear u L q = d.rate u L q * L q := by
  rw [linear, rate, Aj.rate, sub_mul, div_mul_cancel₀ _ hp.ne']

lemma derivJet : HasDerivAt (d.curveJet u L D q) (0, -pair L q) 0 := by
  simpa using! (hasDerivAt_const (0:ℝ) q).prodMk
    (((hasDerivAt_const _ (pair (d.r u) q)).sub ((hasDerivAt_id' _).smul_const (pair L q))).sub
      (((hasDerivAt_id' _).pow 2).smul_const (pair D q)))

end Drive

namespace Drive.OK

variable {d : Drive} (h : d.OK)
include h

lemma curveJet_eq (u) {L D} {q} (hl : DifferentiableAt ℝ L q) (hd : DifferentiableAt ℝ D q)
    (x) : d.curveJet u L D q x = (q, pair (Aj.sheet (d.r u) L D x) q) := by
  have hr := (h.r_cd u).differentiable (by norm_cast) q
  unfold curveJet pair Aj.sheet
  rw [fderiv_fun_sub (hr.fun_sub (hl.const_mul _)) (hd.const_mul _),
    fderiv_fun_sub hr (hl.const_mul _), fderiv_const_mul hl, fderiv_const_mul hd]
  rfl

lemma curve_zero (u L D) (q : Q) (hq : rad q.2 = 1) : d.curve u L D q 0 = 0 := by
  rw [curve, curveJet_zero, h.null _ _ hq]

lemma curve_eq (u) {L D} {q} (hl : DifferentiableAt ℝ L q) (hd : DifferentiableAt ℝ D q)
    (x) : d.curve u L D q x = Aj.res (speed (d.g u)) (Aj.sheet (d.r u) L D x) q := by
  rw [curve, h.curveJet_eq u hl hd]; rfl

section

variable {ι : Type} {l : Filter ι} {u : ι → Knob} {u₀ : Knob} {q : ι → Q} {q₀ : Q}
  {L D : ι → Q → ℝ} {L₀ D₀ : Q → ℝ}
  (hu : Tendsto u l (𝓝 u₀)) (hq : Tendsto q l (𝓝 q₀))
  (hl : TendsCAt 1 l L L₀ q₀) (hd : TendsCAt 1 l D D₀ q₀)
include hu hq hl hd

lemma jet_curve_tends :
    TendsCAt 2 l (fun i => d.curveJet (u i) (L i) (D i) (q i))
      (d.curveJet u₀ L₀ D₀ q₀) 0 := by
  have hr := (((h.jet_tends u₀ q₀).reindex hu).snd.tendsto_apply hq)
  have l' := (Elastic.pair_tends (k := 0) hl).tendsto_apply hq
  have d' := (Elastic.pair_tends (k := 0) hd).tendsto_apply hq
  exact (tendsCAt_const hq).prodMk (((tendsCAt_const hr).sub
    (tendsCAt_id.smul (tendsCAt_const l'))).sub ((tendsCAt_id.pow 2).smul (tendsCAt_const d')))

lemma curve_tends [SpeedAPI] (hp : rad q₀.2 = 1) :
    TendsCAt 2 l (fun i => d.curve (u i) (L i) (D i) (q i))
      (d.curve u₀ L₀ D₀ q₀) 0 := by
  have t : TendsCAt 2 l (fun i => speed (d.g (u i))) (speed (d.g u₀))
      (d.curveJet u₀ L₀ D₀ q₀ 0) := by
    rw [curveJet_zero]
    exact speed_tends (by decide) (nz hp) (h.pos _ hp) (h.sliced _ _)
      (((h.g_tends _ _).of_le (by norm_cast; omega)).reindex hu)
  exact (h.jet_curve_tends hu hq hl hd).andThen t
end

lemma curve_deriv [SpeedAPI] (u L D) (q : Q) (hq : rad q.2 = 1) :
    HasDerivAt (d.curve u L D q) (d.linear u L q) 0 := by
  have c : ContDiffAt ℝ 1 (speed (d.g u)) ((d.Γ u).jet q) :=
    speed_cd (by decide) (nz hq) (h.pos _ hq)
      (((h.g_cd _).of_le (by norm_cast; omega)).contDiffAt) (h.sliced _ _) _
  have df := c.differentiableAt one_ne_zero
  have j := d.derivJet u L D q
  have k := HasFDerivAt.comp_hasDerivAt (l := speed (d.g u)) 0
    (by rw [curveJet_zero]; exact df.hasFDerivAt) j
  convert! k using 1
  refine Eq.trans ?_ (fderiv_speed (h.pos u hq) (h.sliced _ _) df
    (-(L q)) (-(fderiv ℝ L q))).symm
  have b : d.B u q = d.b u q := HJ.Ambient.B_eq (t := q.1) hq
  rw [linear, b, neg_apply]
  change _ = -(fderiv ℝ L q (1, d.b u q)) - d.a u q * -(L q)
  ring

end Drive.OK

/-! ## Adjust the gauge near the pin -/

namespace Seed

variable {d : Drive} (s : Seed d)

/-- New width, used near parameter zero. -/
def adjust (u) (q) := s.L q + 2 * s.ht u * s.D q

/-- Current residual curve. -/
def R (u q) := d.curve u (s.adjust u) s.D q

/-- Its linear coefficient. -/
def lin (u q) := d.linear u (s.adjust u) q

/-- Quadratic coefficient for the initial residual. -/
def quad (q) := Taylor.coeff (s.R 0 q)

/-- Scaled mismatch at height zero, extended off the sphere. -/
def mismatch (u q) := (1 - s.v u q) * s.L q + s.ht u * s.D q

lemma adjust_zero : s.adjust 0 = s.L := by
  ext; simp [adjust, ht_zero]

namespace OK

variable {s} (h : s.OK)
include h

lemma D_cd : ContDiff ℝ (d.k + 4 : ℕ) s.D :=
  h.gauge.D_cd.of_le (by norm_cast; omega)

lemma D1 : ContDiff ℝ 1 s.D := h.D_cd.of_le (by norm_cast; omega)

lemma adjust_tends (u q) :
    TendsCAt (d.k + 4 : ℕ) (𝓝 u) s.adjust (s.adjust u) q :=
  h.width.cd.contDiffAt.tendsCAt.add
    ((tendsCAt_const ((s.ht_cont.tendsto u).const_mul 2)).mul h.D_cd.contDiffAt.tendsCAt)

lemma adjust1 (u) : ContDiff ℝ 1 (s.adjust u) :=
  contDiff_iff_contDiffAt.mpr fun q =>
    (h.adjust_tends u q).contDiffAt.of_le (by norm_cast; omega)

lemma L1 : ContDiff ℝ 1 s.L := s.adjust_zero ▸ h.adjust1 0

lemma adjust_period (u) : Function.Periodic (s.adjust u) (d.P, 0) := fun q => by
  rw [adjust, h.gauge.L_period, h.gauge.D_period]; rfl

lemma sheet_cd (u x) :
    ContDiff ℝ 1 (Aj.sheet (d.r u) (s.adjust u) s.D x) :=
  Aj.cd_sheet_fixed ((h.drive.r_cd u).of_le (by norm_cast; omega)) (h.adjust1 u) h.D1 x

lemma R_eq (u q x) :
    s.R u q x = Aj.res (speed (d.g u)) (Aj.sheet (d.r u) (s.adjust u) s.D x) q :=
  h.drive.curve_eq _ ((h.adjust1 u).differentiable one_ne_zero q)
    (h.D1.differentiable one_ne_zero q) _

lemma R_zero (u) (q : Q) (hq : rad q.2 = 1) : s.R u q 0 = 0 :=
  h.drive.curve_zero _ _ _ _ hq

/-- The new jet is the old jet at shifted level plus a correction
independent of the level, modulo jets invisible on the sphere. -/
lemma jet_compare {u} (hu : 0 < u) (q : Q) (hq : rad q.2 = 1) (x) :
    s.R u q x = speed (d.g u)
      (d.curveJet 0 (s.adjust 0) s.D q (x + s.ht u) +
        s.ht u • ((0, pair (s.mismatch u) q) : Jet)) := by
  let f := Aj.sheet (d.r 0) (s.adjust 0) s.D (x + s.ht u)
  have df := (h.sheet_cd 0 (x + s.ht u)).differentiable one_ne_zero q
  have dm : DifferentiableAt ℝ (s.mismatch u) q :=
    (((differentiableAt_const _).sub ((h.v_cd u hq).differentiableAt one_ne_zero)).mul
      (h.L1.differentiable one_ne_zero q)).add ((h.D1.differentiable one_ne_zero q).const_mul _)
  rw [h.R_eq, h.drive.curveJet_eq _ ((h.adjust1 _).differentiable one_ne_zero q)
    (h.D1.differentiable one_ne_zero q)]
  trans Aj.res (speed (d.g u)) (fun p => f p + s.ht u * s.mismatch u p) q
  · refine res_congr _ hq ((h.sheet_cd _ _).differentiable one_ne_zero q)
      (df.add (dm.const_mul _)) (.of_forall fun p hp => ?_)
    dsimp only [f]
    rw [adjust_zero, Aj.sheet, Aj.sheet, adjust, mismatch, v_eq _ _ hp, gap]
    have lp := (h.gauge.pos p).ne'
    have hn := (h.ht_pos hu).ne'
    field_simp
    ring
  · rw [Aj.res, fderiv_fun_add df (dm.const_mul _), fderiv_const_mul dm,
      Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    rfl

lemma lin_nonpos (q : Q) (hq : rad q.2 = 1) : s.lin 0 q ≤ 0 := by
  rw [lin, adjust_zero, Drive.linear_eq _ _ _ _ (h.gauge.pos _)]
  exact mul_nonpos_of_nonpos_of_nonneg (h.gauge.nonpos q hq) (h.gauge.pos q).le

lemma lin_pin (t) : s.lin 0 (t, d.scene.pin t) = 0 := by
  rw [lin, adjust_zero, Drive.linear_eq _ _ _ _ (h.gauge.pos _),
    Drive.rate, h.gauge.zero, zero_mul]

variable [SpeedAPI]

lemma R_deriv (u) (q : Q) (hq : rad q.2 = 1) :
    deriv (s.R u q) 0 = s.lin u q := (h.drive.curve_deriv _ _ _ _ hq).deriv

lemma R_tends {ι : Type} {l : Filter ι} {u u₀ q} {q₀ : Q}
    (hu : Tendsto u l (𝓝 u₀)) (hq : Tendsto q l (𝓝 q₀)) (hp : rad q₀.2 = 1) :
    TendsCAt 2 l (fun i => s.R (u i) (q i)) (s.R u₀ q₀) 0 :=
  h.drive.curve_tends hu hq (((h.adjust_tends _ _).of_le (by norm_cast; omega)).reindex hu)
    h.D1.contDiffAt.tendsCAt hp

lemma quad_pin (t) : s.quad (t, d.scene.pin t) < 0 := by
  let q := (t, d.scene.pin t)
  have hp : rad q.2 = 1 := h.drive.pin.rad_pin t
  have x : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := tendsto_id.mono_right (nhdsGT_le_nhdsNE _)
  have tr := h.R_tends (l := 𝓝[>] (0:ℝ)) (u₀ := 0) tendsto_const_nhds tendsto_const_nhds hp
  obtain ⟨c, hc, he⟩ := h.gauge.upper
  refine lt_of_le_of_lt (le_of_tendsto (Taylor.limits tr x).1 ?_) hc
  filter_upwards [he, self_mem_nhdsWithin] with y hy (yp : 0 < y)
  rw [Taylor.remainder, id_eq, h.R_zero _ _ hp, h.R_deriv _ _ hp, h.lin_pin,
    sub_zero, sub_zero, div_div, h.R_eq, adjust_zero]
  simpa [sq] using (div_le_iff₀ (sq_pos_of_pos yp)).mpr (hy q hp)

lemma mismatch_small (t) :
    TendsCAt 1 (𝓝[>] 0) s.mismatch 0 (t, d.scene.pin t) := by
  simpa using! (((tendsCAt_fixed (c := (1:ℝ))).sub (h.pinned t)).mul
      h.L1.contDiffAt.tendsCAt).add
    ((tendsCAt_const (h.ht_lim.mono_right nhdsWithin_le_nhds)).mul h.D1.contDiffAt.tendsCAt)

variable {ι : Type} {l : Filter ι} {u : ι → Knob} {q t}
  (hu : Tendsto u l (𝓝[>] 0)) (hq : Tendsto q l (𝓝 (t, d.scene.pin t)))
  (hp : ∀ᶠ i in l, rad (q i).2 = 1)
include hu hq hp

lemma compare :
    TendsCAt 1 l (fun i x => (s.ht (u i))⁻¹ *
      (s.R (u i) (q i) x - s.R 0 (q i) (x + s.ht (u i)))) 0 0 := by
  let q₀ := (t, d.scene.pin t)
  have h₀ : rad q₀.2 = 1 := h.drive.pin.rad_pin t
  let w i := s.ht (u i)
  have hw : Tendsto w l (𝓝 0) := (h.ht_lim.comp hu).mono_right nhdsWithin_le_nhds
  have wn : ∀ᶠ i in l, w i ≠ 0 := (hu.eventually self_mem_nhdsWithin).mono
    fun i hi => (h.ht_pos hi).ne'
  let j := d.curveJet 0 (s.adjust 0) s.D
  let A i x := j (q i) (x + w i)
  have ta : TendsCAt 1 l A (j q₀) 0 := by
    have th : TendsCAt 1 l (fun i x => x + w i) (fun x => x) 0 := by
      simpa using! tendsCAt_id.add (n := 1) (x := 0) (tendsCAt_const hw)
    exact th.andThen ((h.drive.jet_curve_tends tendsto_const_nhds hq
      (h.adjust1 0).contDiffAt.tendsCAt h.D1.contDiffAt.tendsCAt).of_le (by decide))
  let e (i) : Jet := (0, pair (s.mismatch (u i)) (q i))
  have he : Tendsto e l (𝓝 0) := by
    have t := (Elastic.pair_tends (k := 0) ((h.mismatch_small t).reindex hu)).tendsto_apply hq
    simp only [pair, fderiv_zero, Pi.zero_apply] at t
    exact tendsto_const_nhds.prodMk_nhds t
  let B i x := A i x + w i • e i
  have tb : TendsCAt 1 l B (j q₀) 0 := by
    simpa using! ta.add (tendsCAt_const (hw.smul he))
  have err : TendsCAt 1 l (fun i x => (w i)⁻¹ • (B i x - A i x)) (fun _ => 0) 0 := by
    refine (tendsCAt_const he).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually wn] with ⟨i,x⟩ hn
    simp [B, inv_smul_smul₀ hn]
  have tg (p) : TendsCAt 2 l (fun i => d.g (u i)) (d.g 0) p :=
    ((h.drive.g_tends 0 p).of_le (by norm_cast; omega)).reindex
      (hu.mono_right nhdsWithin_le_nhds)
  have ts : TendsCAt 2 l (fun i => speed (d.g (u i))) (speed (d.g 0)) (j q₀ 0) := by
    unfold j
    rw [Drive.curveJet_zero]
    exact speed_tends (by decide) (nz h₀) (h.drive.pos _ h₀) (h.drive.sliced _ _) (tg _)
  have metric : TendsCAt 1 l (fun i x => (w i)⁻¹ •
      (speed (d.g (u i)) x - speed (d.g 0) x)) (fun _ => 0) (j q₀ 0) := by
    unfold j
    rw [Drive.curveJet_zero]
    exact speed_negligible (by decide) (nz h₀) (h.drive.pos _ h₀) (h.drive.sliced _ _)
      ((tg _).of_le (by decide)) ((tg _).of_le (by decide)).contDiffAt.tendsCAt
      (((h.slow _).reindex hu).of_le (by decide))
  have sheet := ta.smul_sub_post tb err ts le_rfl (by decide)
  refine (sheet.add (ta.andThen metric)).congr ?_ (.of_forall fun _ => by simp)
  filter_upwards [tendsto_fst.eventually hp,
    tendsto_fst.eventually (hu.eventually self_mem_nhdsWithin)] with ⟨i,x⟩ hq hu
  rw [h.jet_compare hu _ hq, ← smul_add, sub_add_sub_cancel]
  rfl

/-- Strict rate advantage, to first order in the splitting height. -/
theorem advantage :
    Tendsto (fun i => (s.lin (u i) (q i) - s.lin 0 (q i)) / s.ht (u i))
      l (𝓝 (2 * s.quad (t, d.scene.pin t))) := by
  have hw : Tendsto (fun i => s.ht (u i)) l (𝓝[≠] 0) :=
    (h.ht_lim.comp hu).mono_right (nhdsGT_le_nhdsNE _)
  have tz := h.R_tends (u₀ := 0) tendsto_const_nhds hq (h.drive.pin.rad_pin t)
  have mv := (Taylor.limits tz hw).2
  have k := ((h.compare hu hq hp).deriv_right (m := 0) (by decide)).tendsto_apply tendsto_const_nhds
  rw [deriv_zero, Pi.zero_apply] at k
  rw [← zero_add (2 * _)]
  refine (k.add mv).congr' ?_
  filter_upwards [hp, (tendsto_id.prodMk (hw.mono_right nhdsWithin_le_nhds)).eventually
      (tz.eventually_differentiableAt (by decide))] with i qi di
  have a : HasDerivAt (s.R (u i) (q i)) (s.lin (u i) (q i)) 0 := h.drive.curve_deriv _ _ _ _ qi
  have b : HasDerivAt (fun x => s.R 0 (q i) (x + s.ht (u i)))
      (deriv (s.R 0 (q i)) (s.ht (u i))) 0 := by
    rw [← mul_one (deriv _ _)]
    exact HasDerivAt.comp 0 (by rw [zero_add]; exact di.hasDerivAt)
      ((hasDerivAt_id' _).add_const _)
  rw [((a.fun_sub b).const_mul _).deriv, h.R_deriv _ _ qi]
  ring

end OK
end Seed

/-! ## A continuous family of widths -/

namespace Drive

structure RegularFamily (d : Drive) (L : Knob → Q → ℝ) : Prop where
  tends (u q) : TendsCAt (d.k + 4 : ℕ) (𝓝 u) L (L u) q
  period (u) : Function.Periodic (L u) (d.P, 0)

def Strict (d : Drive) (u : Knob) (L : Q → ℝ) :=
  ∀ q : Q, rad q.2 = 1 → 0 < L q ∧ (0 < u → d.linear u L q < 0)

variable {d : Drive}

lemma linear_sum {ι : Type} {q} {L : ι → Q → ℝ} (h : ∀ i, DifferentiableAt ℝ (L i) q)
    (a : ι → ℝ) (t : Finset ι) (u) :
    d.linear u (fun p => ∑ i ∈ t, a i * L i p) q = ∑ i ∈ t, a i * d.linear u (L i) q := by
  unfold linear
  rw [fderiv_fun_sum (fun i _ => (h i).const_mul (a i)),
    sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul (h i), smul_apply, smul_eq_mul]
  ring

namespace OK

variable (h : d.OK)
include h

lemma linear_period (u) (L) (hl : Function.Periodic L (d.P, (0:Ang))) :
    Function.Periodic (d.linear u L) (d.P, 0) := fun q => by
  rw [linear, linear, h.a_period, hl, Aj.period_df hl, h.B_period]

lemma linear_tends [SpeedAPI] {L} (hl : d.RegularFamily L) (u) (q : Q) (hq : rad q.2 = 1) :
    TendsCAt 0 (𝓝 u) (fun v => d.linear v (L v)) (d.linear u (L u)) q :=
  (((h.a_tends u q hq).of_le bot_le).mul ((hl.tends _ _).of_le bot_le)).sub
    (((hl.tends u q).fderiv_right (m := 0) (by rw [zero_add]; norm_cast; omega)).clm_apply
      (tendsCAt_fixed.prodMk ((h.B_tends _ _).of_le bot_le)))

/-- Strictness near a parameter. In case the linear term is non-negative
at a limiting point, a special argument must give strict convergence. -/
lemma near [SpeedAPI] {L} (hl : d.RegularFamily L) (u)
    (hp : ∀ q : Q, rad q.2 = 1 → 0 < L u q)
    (hs : ∀ (l : Filter Knob), l ≤ 𝓝 u → (∀ᶠ v in l, 0 < v) →
      ∀ (p : Knob → Q) (q : Q), Tendsto p l (𝓝 q) → rad q.2 = 1 →
        (∀ᶠ v in l, rad (p v).2 = 1) → 0 ≤ d.linear u (L u) q →
        ∀ᶠ v in l, d.linear v (L v) (p v) < 0) :
    ∀ᶠ v in 𝓝 u, d.Strict v (L v) := by
  suffices ∀ᶠ v in 𝓝 u, ∀ q ∈ Aj.cycle d.P,
      0 < L v q ∧ (0 < v → d.linear v (L v) q < 0) by
    refine this.mono fun v hv => Aj.cycle_all h.P_pos (fun q => ?_) hv
    rw [hl.period, h.linear_period _ _ (hl.period _)]
  refine ev_all_ultra fun l lu p => Ultrafilter.eventually_imp.mpr fun pc => ?_
  obtain ⟨q, hq, pq⟩ := compact_lim (Aj.compact_cycle _) pc
  refine ((((hl.tends _ _).filter_mono lu).tendsto_apply pq).eventually
    (lt_mem_nhds (hp q hq.2))).and (Ultrafilter.eventually_imp.mpr fun pv => ?_)
  rcases lt_or_ge (d.linear u (L u) q) 0 with hn|hn
  · exact (((h.linear_tends hl u q hq.2).filter_mono lu).tendsto_apply pq).eventually
      (gt_mem_nhds hn)
  · exact hs l lu pv p q pq hq.2 (pc.mono fun _ e => e.2) hn

end OK
end Drive

namespace Seed.OK

variable {d : Drive} {s : Seed d} (h : s.OK)
include h

lemma initial_off (q : Q) (hq : rad q.2 = 1) (he : q.2 ≠ d.scene.pin q.1) :
    d.linear 0 s.L q < 0 := by
  rw [d.linear_eq _ _ _ (h.gauge.pos _)]
  exact mul_neg_of_neg_of_pos (h.gauge.neg q hq he) (h.gauge.pos _)

variable [SpeedAPI]

lemma adjust_strict : ∀ᶠ u in 𝓝 0, d.Strict u (s.adjust u) := by
  refine h.drive.near ⟨h.adjust_tends, h.adjust_period⟩ 0 (by
    rw [adjust_zero]; exact fun _ _ => h.gauge.pos _) ?_
  intro l lu pos p q pq hq hp nn
  rw [adjust_zero] at nn
  have eq : q.2 = d.scene.pin q.1 := by
    by_contra ne; exact (h.initial_off _ hq ne).not_ge nn
  have hu : Tendsto id l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left lu, pos⟩
  have k := h.advantage hu (t := q.1) (by rw [← eq]; exact pq) hp
  filter_upwards [pos, hp, k.eventually (gt_mem_nhds
    (mul_neg_of_pos_of_neg zero_lt_two (h.quad_pin q.1)))] with v hv hp lt
  exact (sub_neg.mp (neg_of_div_neg_left lt (h.ht_pos hv).le)).trans_le (h.lin_nonpos _ hp)

lemma candidates (u : Knob) : ∃ L, d.RegularFamily L ∧
    (u = 0 → L = s.adjust) ∧ ∀ᶠ v in 𝓝 u, d.Strict v (L v) := by
  rcases (show 0 ≤ u from u.prop.1).eq_or_lt with rfl|hu
  · exact ⟨_, ⟨h.adjust_tends, h.adjust_period⟩, fun _ => rfl, h.adjust_strict⟩
  obtain ⟨L, hl, hn⟩ := h.drive.exists_strict_width u hu
  have r : d.RegularFamily (fun _ => L) := ⟨fun _ _ => hl.cd.contDiffAt.tendsCAt, fun _ => hl.period⟩
  refine ⟨_, r, fun e => (hu.ne' e).elim, h.drive.near r u hl.pos ?_⟩
  intro _ _ _ _ q _ hq _ nn
  rw [d.linear_eq _ _ _ (hl.pos q hq)] at nn
  exact ((mul_neg_of_neg_of_pos (hn _ hq) (hl.pos _ hq)).not_ge nn).elim

end Seed.OK

private lemma bump {x : Knob} {P : Knob → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a : Knob → ℝ, Continuous a ∧ (∀ y, 0 ≤ a y) ∧ (∀ y, 0 < a y → P y) ∧
      (∀ᶠ y in 𝓝 x, a y = 1) ∧ (x ≠ 0 → ∀ᶠ y in 𝓝 0, a y = 0) := by
  have k : ∀ᶠ y in 𝓝 x, x ≠ 0 → y ≠ 0 := by
    by_cases e : x = 0
    · simp [e]
    · exact (eventually_ne_nhds e).mono fun _ hy _ => hy
  obtain ⟨s, hs, hc, sub⟩ := exists_mem_nhds_isClosed_subset (h.and k)
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp hs
  let a y := max 0 (min 1 (2 * (r - dist y x) / r))
  have n (y) : 0 ≤ a y := le_max_left ..
  have pos (y) (hy : 0 < a y) : y ∈ s := by
    simp [a] at hy
    exact he (Metric.mem_ball.mpr (by have := (lt_div_iff₀ hr).mp hy; linarith))
  refine ⟨a, by unfold a; fun_prop (disch := positivity), n,
    fun y hy => (sub (pos y hy)).1, ?_, fun e => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y (hy : dist y x < r / 2)
    unfold a
    rw [min_eq_left ((le_div_iff₀ hr).mpr (by linarith)), max_eq_right zero_le_one]
  · filter_upwards [hc.isOpen_compl.mem_nhds (show (0:Knob) ∈ sᶜ from
      fun hz => (sub hz).2 e rfl)] with y hy
    exact le_antisymm (not_lt.mp fun hp => hy (pos y hp)) (n y)

/-- Family of widths, strict away from zero and with correct adjustment
near zero, together with the seed. -/
structure Guide (d : Drive) where
  seed : Seed d
  L : Knob → Q → ℝ

namespace Guide

variable {d : Drive} (g : Guide d)

structure OK : Prop where
  seed : g.seed.OK
  reg : d.RegularFamily g.L
  strict (u) : d.Strict u (g.L u)
  near : g.L =ᶠ[𝓝 0] g.seed.adjust

theorem exists_guide [SpeedAPI] {s : Seed d} (h : s.OK) :
    ∃ g : Guide d, g.OK := by
  classical
  choose W hw eq hn using h.candidates
  choose a c n p o z using fun x => bump (hn x)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {u | a x u = 1}) (fun x _ => o x)
  have cover (u) : ∃ x ∈ t, a x u = 1 := by simpa using ht (mem_univ u)
  have zero : (0:Knob) ∈ t := by
    obtain ⟨x, hx, e⟩ := cover 0
    by_contra hz
    exact zero_ne_one ((z x (ne_of_mem_of_not_mem hx hz)).self_of_nhds.symm.trans e)
  let L u q := ∑ x ∈ t, a x u * W x u q
  have r : d.RegularFamily L := by
    refine ⟨fun u q => TendsCAt.sum (fun x _ =>
      (tendsCAt_const ((c x).tendsto u)).mul ((hw x).tends u q)), fun u q => ?_⟩
    exact Finset.sum_congr rfl fun x _ => by rw [(hw x).period]
  refine ⟨⟨s, L⟩, h, r, fun u q hq => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := cover u
    have ax : 0 < a x u := e.symm ▸ zero_lt_one
    have k := p x u ax q hq
    constructor
    · refine Finset.sum_pos' (fun y _ => ?_) ⟨x, hx, mul_pos ax k.1⟩
      rcases (n y u).eq_or_lt with ey|ay
      · rw [← ey, zero_mul]
      · exact (mul_pos ay (p y u ay q hq).1).le
    · intro hu
      have df (y) := ((hw y).tends u q).contDiffAt.differentiableAt (by norm_cast)
      change d.linear u (L u) q < 0
      unfold L
      rw [Drive.linear_sum df (fun y => a y u)]
      refine Finset.sum_neg' (fun y _ => ?_) ⟨x, hx, mul_neg_of_pos_of_neg ax (k.2 hu)⟩
      rcases (n y u).eq_or_lt with ey|ay
      · rw [← ey, zero_mul]
      · exact (mul_neg_of_pos_of_neg ay ((p y u ay q hq).2 hu)).le
  · have zz : ∀ᶠ u in 𝓝 0, ∀ x ∈ t.erase 0, a x u = 0 :=
      (Finset.eventually_all _).mpr fun x hx => z x (Finset.mem_erase.mp hx).1
    filter_upwards [o 0, zz] with u hu he
    funext q
    unfold L
    rw [Finset.sum_eq_single_of_mem 0 zero (fun x hx ne => by
        rw [he x (Finset.mem_erase.mpr ⟨ne, hx⟩), zero_mul]), hu, one_mul, eq 0 rfl]

def rate (u) := d.rate u (g.L u)

namespace OK
open scoped RealArith

variable {g} (h : g.OK)
include h

lemma drive : d.OK := h.seed.drive

lemma initial : g.L 0 = g.seed.L :=
  h.near.self_of_nhds.trans g.seed.adjust_zero

lemma width (u) : d.Width (g.L u) :=
  ⟨contDiff_iff_contDiffAt.mpr fun q => (h.reg.tends u q).contDiffAt,
   h.reg.period _, fun q hq => (h.strict u q hq).1⟩

lemma rate_nonpos (u) (q : Q) (hq : rad q.2 = 1) : g.rate u q ≤ 0 := by
  rcases (show 0 ≤ u from u.prop.1).eq_or_lt with rfl|hu
  · rw [rate, h.initial]; exact h.seed.gauge.nonpos _ hq
  · obtain ⟨pos, neg⟩ := h.strict u q hq
    rw [d.linear_eq _ _ _ pos] at neg
    exact le_of_not_gt fun hp => (neg hu).asymm (mul_pos hp pos)

lemma family [SpeedAPI] : HJ.Ambient.Family d.b g.rate d.P (d.k + 4) :=
  h.drive.family h.width h.reg.tends h.rate_nonpos

variable [SpeedAPI]

/-- Frozen margin. In particular works on both sides, since even
towards tangency the split advantage dominates the quadratic term. -/
theorem margin {ι : Type} {l : Filter ι} {u : ι → Knob} {u₀}
    (hu : Tendsto u l (𝓝 u₀)) (up : ∀ᶠ i in l, 0 < u i)
    {q : ι → Q} {q₀} (hq : Tendsto q l (𝓝 q₀))
    (hp : ∀ᶠ i in l, rad (q i).2 = 1) (hp₀ : rad q₀.2 = 1)
    {x : ι → ℝ} (hx : Tendsto x l (𝓝[≠] 0))
    (small : ∀ᶠ i in l, |x i| ≤ 1.6 * g.seed.ht (u i)) :
    ∃ c > 0, ∀ᶠ i in l,
      Aj.res (speed (d.g (u i)))
        (Aj.sheet (d.r (u i)) (g.L (u i)) g.seed.D (x i)) (q i) / x i < -c * |x i| := by
  let f v := d.curve v (g.L v) g.seed.D
  let a v := d.linear v (g.L v)
  let r i := Taylor.remainder (f (u i) (q i)) (x i)
  suffices ∃ c > 0, ∀ᶠ i in l, a (u i) (q i) + x i * r i < -c * |x i| by
    obtain ⟨c, hc, he⟩ := this
    refine ⟨c, hc, ?_⟩
    filter_upwards [he, hp, hx.eventually self_mem_nhdsWithin] with i lt qi (ne : x i ≠ 0)
    rw [← h.drive.curve_eq _ ((h.width _).cd.differentiable (by norm_cast) _)
      (h.seed.D1.differentiable one_ne_zero _)]
    refine lt_of_eq_of_lt ?_ lt
    unfold a r f
    rw [Taylor.remainder, h.drive.curve_zero _ _ _ _ qi,
      (h.drive.curve_deriv _ _ _ _ qi).deriv, sub_zero, mul_div_cancel₀ _ ne]
    ring
  have fr : Tendsto r l (𝓝 (Taylor.coeff (f u₀ q₀))) :=
    (Taylor.limits (h.drive.curve_tends hu hq
      (((h.reg.tends _ _).of_le (by norm_cast; omega)).reindex hu)
      h.seed.D1.contDiffAt.tendsCAt hp₀) hx).1
  by_cases neg : a u₀ q₀ < 0
  · refine ⟨1, one_pos, ?_⟩
    have xt := hx.mono_right nhdsWithin_le_nhds
    have atd := (((h.drive.linear_tends h.reg u₀ q₀ hp₀).reindex hu).tendsto_apply hq)
    refine (atd.add (xt.mul fr)).eventually_lt (xt.abs.const_mul _) ?_
    simpa using neg
  have u0 : u₀ = 0 := by
    by_contra ne
    exact neg ((h.strict _ _ hp₀).2 ((show 0 ≤ u₀ from u₀.prop.1).lt_of_ne' ne))
  subst u₀
  have pin : q₀ = (q₀.1, d.scene.pin q₀.1) := by
    unfold a at neg
    rw [h.initial] at neg
    exact Prod.ext rfl (by_contra fun ne => neg (h.seed.initial_off _ hp₀ ne))
  let b := g.seed.quad (q₀.1, d.scene.pin q₀.1)
  have hb : b < 0 := h.seed.quad_pin _
  let c := -b / 10
  have hc : 0 < c := by unfold c; rarith [hb]
  have k := h.seed.advantage (tendsto_nhdsWithin_iff.mpr ⟨hu, up⟩)
    (t := q₀.1) (by rw [← pin]; exact hq) hp
  have br : Tendsto r l (𝓝 b) := by
    unfold b Seed.quad Seed.R
    rw [← pin, ← h.near.self_of_nhds]
    exact fr
  have lt := k.eventually_lt ((br.abs.add_const c).const_mul (-1.6)) <| by
    change 2 * b < _
    rw [abs_of_neg hb]
    unfold c
    linarith only [hb]
  refine ⟨c, hc, ?_⟩
  filter_upwards [lt, up, hp, small, hu.eventually h.near] with i li ui qi si eq
  have lt' := (div_lt_iff₀ (h.seed.ht_pos ui)).mp li
  have nn := h.seed.lin_nonpos _ qi
  unfold a
  rw [eq]
  change g.seed.lin _ _ + _ < _
  rarith [lt', nn, mul_le_mul_of_nonneg_left si (show 0 ≤ |r i| + c by positivity),
    show x i * r i ≤ |x i| * |r i| by rw [← abs_mul]; exact le_abs_self _]

end OK
end Guide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track
