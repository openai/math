module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Red normalization and gate frames for marks

* The write phase has gradient normalized on the observer column.
* Its denominator is positive.
* Its smooth convergence only requires high regularity along
  the red ray.
* `FramesAPI` for the assembly of frames (including in plots).

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

/-- Normalization denominator. -/
def writeDen (j : Job) (g : Met) (z : Knob → ℝ) (e : Bichar.Phase) (a : Gate) : ℝ :=
  grad (redOptical j g e) (gateAt g z e a) ⬝ᵥ (rawFrame z a).col 0

theorem writePhase_eq (j : Job) (g z e a x) :
    writePhase j g z e a x = redOptical j g e x / writeDen j g z e a := rfl

theorem writePhase_grad (j : Job) (g z e a x) :
    grad (writePhase j g z e a) x =
      (writeDen j g z e a)⁻¹ • grad (redOptical j g e) x := by
  rw [← grad_const_smul]
  congr 1
  funext y
  rw [writePhase_eq, div_eq_inv_mul, smul_eq_mul]

def unitSlots (j : Job) (g : Met) (e : Bichar.Phase) :=
  Frame.readSlots j.a j.P g e Frame.unitNorms

/-- The optical phase on the red lift, before normalization. The
momentum relative to the phase ray has one constant scale factor. -/
structure RedOpticalFacts (j : Job) (g : Met) (e : Bichar.Phase) : Prop where
  zero (t) : redOptical j g e (Frame.point g e t) = 0
  optical (t) : ∀ᶠ y in 𝓝 (Frame.point g e t), Optical g (redOptical j g e) y
  grad (t) : grad (redOptical j g e) (Frame.point g e t) =
    rad (unitSlots j g e 0).ray.2 • cov g t (ray g 0 e t)
  pos : 0 < rad (unitSlots j g e 0).ray.2

section
variable {j : Job} {g : Met} {e : Bichar.Phase}

section
variable [Frame.ReadingAPI] [Frame.ZoomAPI]

theorem redOptical_facts (hr : Frame.Present j.a j.P g e)
    (hg : Frame.RayReg j.P g e (j.a + 5 : ℕ)) :
    RedOpticalFacts j g e := by
  let s := unitSlots j g e
  let r := Frame.read j.a j.P g e
  obtain ⟨hs, he⟩ : Frame.Ready j.P g r s ∧ Frame.seam s = e :=
    hr.ready hg Frame.unitNorms_OK
  have hz := hs.facts
  have hp (t) : (s t).pt t = Frame.point g e t := by rw [hs.toAligned.facts.pt, he]
  have hn : 0 < rad (s 0).ray.2 := rad_pos_iff.mpr ((hs.good 0).ok.normal_ne _)
  refine ⟨?_, ?_, ?_, hn⟩
  · intro t
    change Frame.coords g r s _ _ = _
    rw [← hp, hz.coords_zero]
    rfl
  · intro t
    rw [← hp]
    exact (hz.coordinatesAt t).mono fun _ h => h.null
  · intro t
    change grad (Frame.optical g r s) _ = _
    rw [← hp, (hz.coordinatesAt t).self_of_nhds.gradient,
      hz.pen_center, Frame.center, hs.toAligned.facts.ray_eq t, he,
      rescale_snd, rescale_snd, smul_smul,
      mul_left_comm (Real.exp _), ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, mul_one, hp, wav_smul _ _ hn.le]
    rfl

end

theorem gateAt_write {a : Gate} (ha : a.kind = .write) (g z e) :
    gateAt g z e a = Frame.point g e (z (.gateTime a)) :=
  ite_eq_left ha

structure WritePhaseFacts (j : Job) (g : Met) (z : Knob → ℝ)
    (e : Bichar.Phase) (a : Gate) : Prop where
  den_pos : 0 < writeDen j g z e a
  zero : writePhase j g z e a (gateAt g z e a) = 0
  normalized :
    grad (writePhase j g z e a) (gateAt g z e a) ⬝ᵥ (rawFrame z a).col 0 = 1
  optical : ∀ᶠ y in 𝓝 (gateAt g z e a), Optical g (writePhase j g z e a) y

variable [Frame.ReadingAPI] [Frame.ZoomAPI] {z : Knob → ℝ} {a : Gate}

theorem writePhase_facts (hr : Frame.Present j.a j.P g e)
    (hg : Frame.RayReg j.P g e (j.a + 5 : ℕ)) (ha : a.kind = .write)
    (ht : (Cone.ofSlice (g (gateAt g z e a))).time ((rawFrame z a).col 0)) :
    WritePhaseFacts j g z e a := by
  have h := redOptical_facts hr hg
  have ho : ∀ᶠ y in 𝓝 (gateAt g z e a), Wav (g y) (grad (redOptical j g e) y) := by
    rw [gateAt_write ha]
    exact (h.optical _).mono fun _ h => ⟨h.1,h.2⟩
  have hs : Sliced (g (gateAt g z e a)) := by
    rw [gateAt_write ha]
    exact (hr.facts.lives _).finish.1.sliced

  have hd : 0 < writeDen j g z e a :=
    hs.good.mono_dot_pos (ho.self_of_nhds.mono hs) ho.self_of_nhds.ne ht
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [writePhase_eq, gateAt_write ha, h.zero, zero_div]
  · rw [writePhase_grad, smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ hd.ne'
  · filter_upwards [ho] with y hy
    have h' := hy.smul (inv_pos.mpr hd)
    rw [Optical, writePhase_grad]
    exact ⟨h'.null,h'.neg⟩

theorem cd_redOptical {k : ℕ} (hk : 1 ≤ k) (hr : Frame.Present j.a j.P g e)
    (hg : Frame.RayReg j.P g e (k + j.a + 4 : ℕ)) (t : ℝ) :
    ContDiffAt ℝ k (redOptical j g e) (Frame.point g e t) := by
  let s := unitSlots j g e
  let r := Frame.read j.a j.P g e
  obtain ⟨hs, he⟩ : Frame.Ready j.P g r s ∧ Frame.seam s = e :=
    hr.ready (hg.mono (by exact_mod_cast (by omega : j.a+5 ≤ k+j.a+4))) Frame.unitNorms_OK
  have hd := hs.toAligned.cd_coords hk (he ▸ hg) t
  rw [hs.toAligned.facts.pt, he] at hd
  exact contDiffAt_pi.mp hd 0

theorem cd_writePhase {k : ℕ} (hk : 1 ≤ k) (hr : Frame.Present j.a j.P g e)
    (hg : Frame.RayReg j.P g e (k + j.a + 4 : ℕ)) (ha : a.kind = .write) (z) :
    ContDiffAt ℝ k (writePhase j g z e a) (gateAt g z e a) := by
  rw [gateAt_write ha]
  exact (cd_redOptical hk hr hg _).div_const _

end

/-- `Frame.Follow` with fixed job period. -/
abbrev Follows (j : Job) (k : ℕ)
    {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter ι) (g : ι → E → Met) (g₀ : E → Met)
    (e : ι → E → Bichar.Phase) (e₀ : E → Bichar.Phase) (x : E) :=
  Frame.Follow j.a k l (fun _ _ => j.P) g e (fun _ => j.P) g₀ e₀ x

section
open SmoothBranching.Extensions
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {l : Filter ι} {j : Job} {m k : ℕ}
  {g : ι → E → Met} {g₀ : E → Met}
  {e : ι → E → Bichar.Phase} {e₀ : E → Bichar.Phase} {x : E}
  {z : ι → E → Knob → ℝ} {z₀ : E → Knob → ℝ}
  [Frame.ReadingAPI]

theorem Follows.tends_ray (h : Follows j m l g g₀ e e₀ x)
    (hm : 2 ≤ m) (hk : k + 1 ≤ m)
    {t : ι → E → ℝ} {t₀} (ht : TendsCAt k l t t₀ x) :
    TendsCAt k l (fun i y => ray (g i y) 0 (e i y) (t i y))
      (fun y => ray (g₀ y) 0 (e₀ y) (t₀ y)) x := by
  have hf := h.facts hm
  have hr := Lives.tends_param (k := ((m-1 : ℕ) : ℕ∞ω)) (Gi := g) (l := l)
    (h.present.facts.lives (t₀ x))
    (by exact_mod_cast (by omega : 1 ≤ m-1)) (by simp)
    (fun u _ => (hf.plot_all u).of_le (by exact_mod_cast (by omega : m-1+1 ≤ m)))
  have ha := hr.1.of_le (Nat.cast_le.mpr (by omega : k ≤ m-1))
  exact (tendsCAt_id.prodMk (tendsCAt_fixed.prodMk ((hf.tends_e hk).prodMk ht))).andThen ha

theorem Follows.tends_point (h : Follows j m l g g₀ e e₀ x)
    (hm : 2 ≤ m) (hk : k + 1 ≤ m)
    {t : ι → E → ℝ} {t₀} (ht : TendsCAt k l t t₀ x) :
    TendsCAt k l (fun i y => Frame.point (g i y) (e i y) (t i y))
      (fun y => Frame.point (g₀ y) (e₀ y) (t₀ y)) x :=
  (ht.prodMk (h.tends_ray hm hk ht).fst).post (contDiffAt_fst.tx contDiffAt_snd)

variable [Frame.ZoomAPI]

theorem Follows.tends_redOptical (h : Follows j m l g g₀ e e₀ x)
    (hk : 1 ≤ k) (hm : k + j.a + 4 ≤ m) (t : ℝ) :
    TendsCAt k l (fun i y => redOptical j (g i y.1) (e i y.1) y.2)
      (fun y => redOptical j (g₀ y.1) (e₀ y.1) y.2) (x, Frame.point (g₀ x) (e₀ x) t) := by
  obtain ⟨hs, he⟩ := h.present.ready
    ((h.facts (by omega)).rayReg.self_of_nhds.mono (Nat.cast_le.mpr (by omega)))
    Frame.unitNorms_OK
  have hd := ((h.zoomPlot hk hm tendsCAt_fixed Frame.unitNorms_OK).facts hk).tends_coords t
  rw [hs.toAligned.facts.pt, he] at hd
  exact hd.apply 0

theorem Follows.tends_writeDen (h : Follows j m l g g₀ e e₀ x)
    (hm : k + j.a + 5 ≤ m)
    {a : Gate} (ha : a.kind = .write)
    (ht : TendsCAt k l (fun i y => z i y (.gateTime a)) (fun y => z₀ y (.gateTime a)) x)
    (hc : TendsCAt k l (fun i y => (rawFrame (z i y) a).col 0)
      (fun y => (rawFrame (z₀ y) a).col 0) x) :
    TendsCAt k l
      (fun i y => writeDen j (g i y) (z i y) (e i y) a)
      (fun y => writeDen j (g₀ y) (z₀ y) (e₀ y) a) x := by
  have hp := h.tends_point (by omega) (by omega) ht
  have hd := h.tends_redOptical (k := k+1) (by omega) (by omega) (z₀ x (.gateTime a))
  simp only [writeDen, grad_dot, gateAt_write ha]
  exact ((tendsCAt_id.prodMk hp).andThen (hd.fderiv2 (by simp))).clm_apply hc

theorem Follows.tends_writePhase (h : Follows j m l g g₀ e e₀ x)
    (hm : k + j.a + 5 ≤ m)
    {a : Gate} (ha : a.kind = .write)
    (time : (Cone.ofSlice (g₀ x (gateAt (g₀ x) (z₀ x) (e₀ x) a))).time ((rawFrame (z₀ x) a).col 0))
    (ht : TendsCAt k l (fun i y => z i y (.gateTime a)) (fun y => z₀ y (.gateTime a)) x)
    (hc : TendsCAt k l (fun i y => (rawFrame (z i y) a).col 0)
      (fun y => (rawFrame (z₀ y) a).col 0) x) :
    TendsCAt k l
      (fun i y => writePhase j (g i y.1) (z i y.1) (e i y.1) a y.2)
      (fun y => writePhase j (g₀ y.1) (z₀ y.1) (e₀ y.1) a y.2)
      (x, gateAt (g₀ x) (z₀ x) (e₀ x) a) := by
  have hd := h.tends_redOptical (k := k+1) (by omega) (by omega) (z₀ x (.gateTime a))
  have hn := writePhase_facts h.present
    ((h.facts (by omega)).rayReg.self_of_nhds.mono (Nat.cast_le.mpr (by omega)))
    ha time
  rw [gateAt_write ha]
  exact (hd.of_le (by simp)).div (h.tends_writeDen hm ha ht hc).fst' hn.den_pos.ne'

end

/-- Dummy parameters from ordinary convergence. -/
theorem follows_dummy {ι : Type} {l : Filter ι} {j m} {g g₀ e e₀}
    (hm : 2 ≤ m) (hr : Frame.Present j.a j.P g₀ e₀)
    (hg : TendsMetric j m (Frame.point g₀ e₀ '' Icc 0 j.P) l g g₀)
    (he : Tendsto e l (𝓝 e₀))
    (hf : ∀ᶠ i in l, Frame.Fixed j.P (g i) (e i)) :
    Follows j m l (fun i _ => g i) (fun _ => g₀) (fun i _ => e i) (fun _ => e₀) (0 : ℝ) := by
  have hp := hg.dummy hm (0 : ℝ)
  exact ⟨⟨hp.periodic,hp.eventuallyPeriodic,tendsCAt_fixed⟩, hr,
    fun _ ht => hp.plot _ (mem_image_of_mem _ ht), .of_forall fun _ => hr.toFixed,
    tendsto_fst.eventually hf, continuousAt_const, he.comp tendsto_fst⟩

/-! ## Frames -/

structure FramesFacts (j : Job) (g : Met) (z : Knob → ℝ)
    (e : Bichar.Phase) : Prop where
  seed_pos :
    Spin.Pos (g (Frame.point g e (z .initTime))) (ray g 0 e (z .initTime)).2
      (seedScreen g z e)
  screen_pos (t) :
    Spin.Pos (g (Frame.point g e t)) (ray g 0 e t).2 (redScreen g z e t)
  tetrad {a} (ha : a ∈ j.c.gates) :
    Tetrad (g (gateAt g z e a)) (gateFrame g z e a) (gateScale g z e a)
  col {a} (ha : a ∈ j.c.gates) :
    (gateFrame g z e a).col 0 = (rawFrame z a).col 0
  write_cov {a} (ha : a ∈ j.c.writes) :
    ∃ c : ℝ, 0 < c ∧
      (gateFrame g z e a)ᵀ *ᵥ
        cov g (z (.gateTime a)) (ray g 0 e (z (.gateTime a))) = c • red
  write_grad (hr : Frame.RayReg j.P g e (j.a + 5 : ℕ))
      {a} (ha : a ∈ j.c.writes) :
    (gateFrame g z e a)ᵀ *ᵥ grad (writePhase j g z e a) (gateAt g z e a) = red

section

variable {ι : Type} (j : Job)

structure TendsFrames (l : Filter ι) (g : ι → Met) (g₀ : Met)
    (z : ι → Knob → ℝ) (z₀ : Knob → ℝ)
    (e : ι → Bichar.Phase) (e₀ : Bichar.Phase) : Prop where
  ok : ∀ᶠ i in l, FramesOK j (g i) (z i) (e i)
  seed : Tendsto (fun i => seedScreen (g i) (z i) (e i)) l (𝓝 (seedScreen g₀ z₀ e₀))
  screen {t t₀} (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i => redScreen (g i) (z i) (e i) (t i)) l (𝓝 (redScreen g₀ z₀ e₀ t₀))
  gate {a} (ha : a ∈ j.c.gates) :
    Tendsto (fun i => gateAt (g i) (z i) (e i) a) l (𝓝 (gateAt g₀ z₀ e₀ a))
  scale {a} (ha : a ∈ j.c.gates) :
    Tendsto (fun i => gateScale (g i) (z i) (e i) a) l (𝓝 (gateScale g₀ z₀ e₀ a))
  frame {a} (ha : a ∈ j.c.gates) :
    Tendsto (fun i => gateFrame (g i) (z i) (e i) a) l (𝓝 (gateFrame g₀ z₀ e₀ a))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (k : ℕ) (l : Filter ι)
  (g : ι → E → Met) (g₀ : E → Met)
  (z : ι → E → Knob → ℝ) (z₀ : E → Knob → ℝ)
  (e : ι → E → Bichar.Phase) (e₀ : E → Bichar.Phase) (x : E)

structure TendsFramesAt : Prop where
  ok : ∀ᶠ y in 𝓝 x, FramesOK j (g₀ y) (z₀ y) (e₀ y)
  eventually_ok : ∀ᶠ y in l ×ˢ 𝓝 x, FramesOK j (g y.1 y.2) (z y.1 y.2) (e y.1 y.2)
  seed : TendsCAt k l (fun i y => seedScreen (g i y) (z i y) (e i y))
    (fun y => seedScreen (g₀ y) (z₀ y) (e₀ y)) x
  screen (t) : TendsCAt k l
    (fun i y => redScreen (g i y.1) (z i y.1) (e i y.1) y.2)
    (fun y => redScreen (g₀ y.1) (z₀ y.1) (e₀ y.1) y.2) (x,t)
  gate {a} (ha : a ∈ j.c.gates) :
    TendsCAt k l
      (fun i y => gateAt (g i y) (z i y) (e i y) a)
      (fun y => gateAt (g₀ y) (z₀ y) (e₀ y) a) x
  scale {a} (ha : a ∈ j.c.gates) :
    TendsCAt k l
      (fun i y => gateScale (g i y) (z i y) (e i y) a)
      (fun y => gateScale (g₀ y) (z₀ y) (e₀ y) a) x
  frame {a} (ha : a ∈ j.c.gates) :
    TendsCAt k l
      (fun i y => gateFrame (g i y) (z i y) (e i y) a)
      (fun y => gateFrame (g₀ y) (z₀ y) (e₀ y) a) x

/-- The part of the input metric convergence needed at the logic gates. -/
structure TendsLogicAt : Prop where
  sliced {a} (ha : a ∈ j.c.emitters) :
    ∀ᶠ y in 𝓝 x, Sliced (g₀ y (logicEvent (z₀ y) a))
  eventually_sliced {a} (ha : a ∈ j.c.emitters) :
    ∀ᶠ y in l ×ˢ 𝓝 x, Sliced (g y.1 y.2 (logicEvent (z y.1 y.2) a))
  eval {a} (ha : a ∈ j.c.emitters) :
    TendsCAt k l
      (fun i y => g i y (logicEvent (z i y) a))
      (fun y => g₀ y (logicEvent (z₀ y) a)) x

end

class FramesAPI : Prop where
  facts {j : Job} {g z e}
      (hr : Frame.Present j.a j.P g e)
      (hs : ∀ a ∈ j.c.emitters, Sliced (g (logicEvent z a)))
      (h : FramesOK j g z e) :
    FramesFacts j g z e

  weak {ι : Type} {j : Job} {l : Filter ι} {U} {g : ι → Met} {g₀}
      {z : ι → Knob → ℝ} {z₀} {e e₀}
      (hr : Frame.Present j.a j.P g₀ e₀)
      (he : Tendsto e l (𝓝 e₀))
      (hu : ∀ t, Frame.point g₀ e₀ t ∈ U)
      (hl : Lite l g g₀ U)
      (hg : ∀ t, TendsCAt 1 l g g₀ (Frame.point g₀ e₀ t))
      (hz : TendsKnobs j l z z₀)
      (hs : ∀ a ∈ j.c.emitters, Sliced (g₀ (logicEvent z₀ a)) ∧
        (∀ᶠ i in l, Sliced (g i (logicEvent (z i) a))) ∧
        Tendsto (fun i => g i (logicEvent (z i) a)) l (𝓝 (g₀ (logicEvent z₀ a))))
      (h : FramesOK j g₀ z₀ e₀) :
    TendsFrames j l g g₀ z z₀ e e₀

  plot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {j : Job} {k} {l : Filter ι} {g g₀ z z₀ e e₀} {x : E}
      (hf : Follows j (k + 2) l g g₀ e e₀ x)
      (hz : TendsKnobsAt j k l z z₀ x)
      (hl : TendsLogicAt j k l g g₀ z z₀ x)
      (h : FramesOK j (g₀ x) (z₀ x) (e₀ x)) :
    TendsFramesAt j k l g g₀ z z₀ e e₀ x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
