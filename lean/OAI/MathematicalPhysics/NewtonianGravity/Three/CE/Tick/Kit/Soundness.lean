module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Kit.Signal
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Kit

open Filter NC Mask Two Final
open CC (Packet)
open scoped FastNormed FastCore

variable {D : Dim}

open Metric

section ComparisonBounds

variable (B : Kit D) (i : Row D)

abbrev cmp (v) := (B.comparison i).map v
abbrev cmpRead (v) := readout (B.sym i) (B.cmp i v)
private abbrev cmpTime := (B.comparison i).time (B.a i) (B.sym i)

/-- Readout computed from a possibly noisy level signal. -/
private def noisy (v x) (e : Reading D.d) :=
  B.converted i x (B.signal i v (B.intoLevel i x) + e)

/-! ### Centering K and yaw -/

private abbrev origin :=
  ((B.center i).2.1 + B.turn i * B.l.j, (B.center i).2.2 - B.turn i)

namespace Here

variable {B i} (g : B.Here i)
include g

private theorem longitude :
    ‖(B.origin i).2 - B.X i (-0.99)‖ ≤ B.X i (-1.004) :=
  g.trace.calibrated.longitude

private theorem turns : ‖B.turn i‖ ≤ B.b i 30090 := by
  let y := (B.center i).2.2
  let t := B.turn i
  let a := B.X i (-0.99)
  have e : B.turn i = y - a - (y - t - a) := by dsimp only [t]; est
  have h : ‖y - t - a‖ ≤ _ := g.longitude
  rw [e]
  power_bound g.hb [g.center_bound, h]
  cost

private theorem origin_le : ‖B.origin i‖ ≤ B.b i 30080 := by
  power_bound g.hb [g.spin, g.turns, g.center_bound]
  cost

private theorem cmp_center : (B.cmpRead i 0 (B.o i)).2 = B.origin i := by
  have ho : B.intoLevel i (B.o i) = B.o i := Prod.ext rfl (smul_zero _)
  have h := g.boxTrial.level_signal g (mem_ball_self (by positivity))
  simp only [Prod.fst_zero, Prod.snd_zero, boxes_zero, signal_zero] at h
  rw [← ho] at h
  rw [cmpRead, cmp, (g.comparison_reads g.inner_a h).eq, converted, g.center_fst]
  have : B.h i • (B.o i).2 = 0 := smul_zero _
  rw [this, sub_self, mul_zero, mul_zero, sub_zero, add_zero]
  rfl

private theorem time_eq : B.cmpTime i = (B.origin i).1 + B.l.j * (B.origin i).2 := by
  rw [← g.cmp_center]; rfl

private theorem time_lower : P i B.k.ρ ≤ B.cmpTime i := by
  rw [g.time_eq]
  suffices hh : P i B.k.ρ ≤ (B.center i).2.1 + B.l.j * (B.center i).2.2 by
    refine hh.trans_eq ?_
    dsimp only [origin]; est
  exact (g.trace.full rfl).duration

private theorem time_upper : B.cmpTime i ≤ P i B.k.tiny := by
  rw [g.time_eq]
  power_bound g.hb [g.origin_le, g.spin]
  cost

end Here

namespace Trial

variable {B i} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {x : E → Loc D.d} {t : E} {r μ : ℝ}
    (h : B.Trial i (fun y => B.intoLevel i (x y)) v t r μ) (g : B.Here i)
include h g

private theorem compare {y} (hy : y ∈ ball t r) :
    Reads (B.sym i) (B.sym i) (B.cmp i (v y)) (x y) (B.noisy i (v y) (x y) 0) := by
  rw [noisy, add_zero]
  exact g.comparison_reads (x := x y) (h.inner g hy) (h.level_signal g hy)

/-! ### Conversion on the trial -/

private theorem noisy_bounds {e : E → Reading D.d}
    (he : ABound r e t (P i μ)) :
    ABound r (fun y => B.noisy i (v y) (x y) (e y)) t (P i 1) ∧
    ABound r (fun y => (B.noisy i (v y) (x y) (e y)).2 - B.origin i)
      t (P i (μ + B.k.lo 30060)) := by
  let w y := B.signal i (v y) (B.intoLevel i (x y)) + e y
  have hd : ABound r (fun y => w y - B.center i) t (P i (μ + B.k.lo 30070)) :=
    (((h.variation g).add he).mono (by spend g)).congr fun _ _ => (sub_add_eq_add_sub ..).symm
  have hf : ABound r (fun y => (w y).1) t (P i (μ + B.k.lo 30070)) := by
    refine hd.fst.congr fun y _ => ?_
    dsimp only
    rw [Prod.fst_sub, g.center_fst, sub_zero]
  have hp : ABound r (fun y => (x y).1 - B.l.ref) t (B.l.rad / 2) := h.param g
  have hs := g.calm.scale_comp hp
  have hj := g.calm.sj_comp hp
  let diff y := pau (B.h i • (x y).2) - pau (w y).1
  have hdif : ABound r diff t (P i μ) := by
    refine ((ab_pau (ab_offset h.chart)).sub (ab_pau hf)).mono ?_
    power_bound g.hb [(norm_norm (Prim.bil (0 : Rn D.d))).trans_le g.bil]
    cost [h.hi]
  have ht : ABound r (fun y => B.turn i * ((x y).1.1 - B.l.j))
      t (B.b i 30090 * P i μ) :=
    ((ABound.const _).mono g.turns).mul h.chart.fst.fst
  have hky : ABound r (fun y => (B.converted i (x y) (w y)).2 - B.origin i)
      t (P i (μ + B.k.lo 30060)) := by
    have hdk : ABound r (fun y => (w y).2 - (B.center i).2) t _ := hd.snd
    refine ((((hdk.fst.add (hs.mul hdif)).add ht).prodMk
      (hdk.snd.sub (hj.mul hdif))).mono ?_).congr fun y _ => ?_
    · spend g
    · refine Prod.ext ?_ ?_ <;>
        simp only [Prod.fst_sub, Prod.snd_sub, converted, origin, diff] <;> est
  refine ⟨ab_pair (((ABound.const (B.h i)⁻¹).smul hf).mono ?_) ?_, hky⟩
  · power_bound g.hb [] [B.h_ge i]
    · positivity
    · cost [h.hi]
  · refine ((hky.add ((ABound.const _).mono g.origin_le)).mono ?_).congr
      fun _ _ => (sub_add_cancel ..).symm
    power_bound g.hb; cost [h.hi]

private theorem cmp_var :
    ABound r (fun y => (B.cmpRead i (v y) (x y)).2 - B.origin i)
      t (P i (μ + B.k.lo 30060)) := by
  refine (h.noisy_bounds g (ABound.zero.mono (by positivity))).2.congr fun y hy => ?_
  dsimp only [cmpRead]
  rw [(h.compare g hy).eq]

/-! ### The three comparison estimates -/

private theorem cmp_angle :
    ABound r (fun y => (B.cmp i (v y)).yaw (B.sym i) (x y) - B.X i (-0.99))
      t (P i (μ + B.k.lo 30040)) := by
  refine (((h.cmp_var g).snd.add ((ABound.const _).mono g.longitude)).mono ?_).congr
    fun y _ => (sub_add_sub_cancel ..).symm
  power_bound g.hb; cost [h.lo]

private theorem cmp_clock :
    ABound r (fun y => (B.cmp i (v y)).clock (B.sym i) (x y) - B.cmpTime i)
      t (P i (μ + B.k.lo 30040)) := by
  have hdj : ABound r (fun y => (x y).1.1 - B.l.j) t (P i μ) := h.chart.fst.fst
  have hj : ABound r (fun y => (x y).1.1) t (B.b i 44000) := by
    refine ((hdj.add ((ABound.const _).mono g.spin)).mono ?_).congr
      fun _ _ => (sub_add_cancel ..).symm
    power_bound g.hb; cost [h.hi]
  let k y := (B.cmp i (v y)).K (x y)
  let u y := (B.cmp i (v y)).yaw (B.sym i) (x y)
  have hp : ABound r (fun y => (k y, u y) - B.origin i) t _ := h.cmp_var g
  refine (((hp.fst.add (hj.mul hp.snd)).add
    (hdj.mul ((ABound.const _).mono g.origin_le).snd)).mono (by spend g)).congr fun y _ => ?_
  simp only [Arr.clock, Prod.fst_sub, Prod.snd_sub, g.time_eq, k, u]
  est

private theorem cmp_reduced :
    ABound r (fun y => (B.cmp i (v y)).f (x y) - (x y).2 -
        (B.comparison i).transl (B.a i) (B.h i) (x y).1)
      t (B.X i (-0.5)) := by
  refine (((ABound.const (B.h i)⁻¹).smul (h.reduced g)).mono ?_).congr fun y hy => ?_
  · power_bound g.hb [] [B.h_ge i]
    · positivity
    · cost
  · have e : (B.cmp i (v y)).f (x y) = (B.noisy i (v y) (x y) 0).1 :=
      congrArg Prod.fst (h.compare g hy).eq
    dsimp only
    rw [e, noisy, add_zero, converted, smul_sub, smul_sub, intoLevel,
      inv_smul_smul₀ (B.h_pos i).ne']
    rfl

end Trial

/-! ### Tick book -/

private abbrev chartExp (q : ℝ) := (q - 1) * B.k.A + B.k.lo 45000

namespace Here

variable {B i} (g : B.Here i)
include g

/-- Apply the trial estimates in the comparison domain, where the two
radii are different. -/
private theorem mixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {x : E → Loc D.d} {t : E} {r q : ℝ} (hq : q ∈ Set.Icc 0 0.04325)
    (hp : ABound r (fun y => (x y).1 - B.a i) t (P i (-B.k.A) * 2))
    (hz : ABound r (fun y => (x y).2) t (B.X i q * 2))
    (hv : ABound r v t (B.maxPacket i)) :
    B.Trial i (fun y => B.intoLevel i (x y)) v t r (B.chartExp q) := by
  have ha : 0 ≤ B.k.A := by cost
  have hlo := mul_nonneg hq.1 ha
  have hhi := mul_le_mul_of_nonneg_right hq.2 ha
  refine ⟨by cost [hlo], by cost [hhi], ?_, hv⟩
  refine ((hp.prodMk ((ABound.const (B.h i)).smul hz)).mono ?_).congr
    fun _ _ => Prod.ext rfl (sub_zero _)
  power_bound g.hb [B.h_le i]
  cost [hlo]

private theorem bounds {q} (hq : q ∈ Set.Icc 0 0.04325) :
    (B.comparison i).Bounds B.k (scaleL i.1) (B.a i) (B.h i) (B.sym i) q := by
  let x (p : ℝ × Loc D.d) := Comparison.chart B.k (scaleL i.1) (B.a i) q p.2
  have h : B.Trial i (fun y => B.intoLevel i (x y)) Prod.fst 0 2 (B.chartExp q) := by
    have hid : ABound 2 (fun p : ℝ × Loc D.d => p) 0 2 :=
      ABound.sub_center.congr fun _ _ => (sub_zero _).symm
    have hc (e : ℝ) : ABound 2 (fun _ : ℝ × Loc D.d => P i e) 0 (P i e) :=
      (ABound.const _).mono (Real.norm_of_nonneg (by positivity)).le
    refine g.mixed hq ?_ ((hc _).smul hid.snd.snd) (hid.fst.mono (by spend g))
    exact ((hc _).smul hid.snd.fst).congr fun _ _ => add_sub_cancel_left (B.a i) _
  exact ⟨fun p hp => (h.compare g (mem_ball_zero_iff.mpr hp)).reg,
    h.cmp_reduced g, (h.cmp_angle g).mono (by spend g), (h.cmp_clock g).mono (by spend g)⟩

private theorem book_good :
    (B.book i).Good B.k (scaleL i.1) (B.track i) (B.a i) (B.h i) (B.l.longDom i.1) := by
  refine ⟨g.book_short, g.long_lt, g.long_mem, ?_, g.time_lower, g.time_upper,
    g.turns.trans (by spend g), fun _ => g.bounds⟩
  have h : (B.book i).cmp.response.Good (B.b i 30100) :=
    g.trace.calibrated.good
  exact ⟨h.small.trans (by spend g), h.left_small.trans (by spend g), h.left_apply, h.spin⟩

end Here

/-! ### Comparison sensitivity for prediction

Use a halo of the comparison domain. On it we can use the level-signal
calculation, with inputs in the middle domain and lab range. Errors in that
signal and changes to the input have controlled effects on the result.
-/

/-- Level-signal argument for which the lab quantities and the core
readout at the packet-shifted point can be queried. -/
structure CanSend (s : State) (x : Loc D.d) : Prop where
  inner : dist x.1 B.l.ref ≤ B.l.rad / 2
  domain :
    B.send i (B.value i s) x ∈ ResetPlan.domain B.l B.k i.1 (B.p i)

namespace Trial

variable {B i} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : State} {x : E → Loc D.d} {t : E} {r μ : ℝ}

theorem canSend (h : B.Trial i x (fun _ => B.value i s) t r μ)
    (g : B.Here i) {y} (hy : y ∈ ball t r) :
    B.CanSend i s (x y) := by
  refine ⟨h.inner g hy, mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm]
  exact ((h.send_bound g).bound _ hy).trans (by spend g)

end Trial

abbrev cmpRegion := cmpDom (D := D) B.k i.1 (B.a i)

@[expose] def Halo (x : Loc D.d) : Prop :=
  ∃ x₀ ∈ B.cmpRegion i, dist x₀ x ≤ P i (-100)

abbrev cmpValue (s) := B.cmpRead i (B.value i s)

private abbrev test (s) (y : Loc D.d × Reading D.d) :=
  B.noisy i (B.value i s) y.1 y.2

private abbrev small {D : Dim} (i : Row D) := P i (-1)

namespace Here

variable {B i} (g : B.Here i) {x₀} (hx : x₀ ∈ B.cmpRegion i) (s : State)
include g

private theorem less : P i (-100) < small i := by spend g

include hx

private theorem cmp_trial :
    B.Trial i (fun y : Loc D.d × Reading D.d => B.intoLevel i y.1)
      (fun _ => B.value i s) (x₀, 0) (small i) (B.chartExp 0.04325) := by
  have hp : ‖x₀.1 - B.a i‖ ≤ P i (-B.k.A) :=
    (dist_eq_norm ..).symm.trans_le (mem_closedBall.mp hx.1)
  have hz : ‖x₀.2‖ ≤ B.X i 0.04325 := mem_closedBall_zero_iff.mp hx.2
  have ht : ABound (small i) (fun y : Loc D.d × Reading D.d => y.1 - x₀) (x₀, 0) (small i) :=
    (ABound.sub_center (x := (x₀, (0 : Reading D.d)))).fst
  refine g.mixed ⟨by norm_num, le_rfl⟩ ?_ ?_
    ((ABound.const _).mono ((g.value s).trans (by spend g)))
  · refine ((ht.fst.add ((ABound.const _).mono hp)).mono ?_).congr
      fun _ _ => (sub_add_sub_cancel ..).symm
    rw [mul_two]
    exact add_le_add (by spend g) le_rfl
  · refine ((ht.snd.add ((ABound.const _).mono hz)).mono ?_).congr
      fun _ _ => (sub_add_cancel ..).symm
    rw [mul_two]
    exact add_le_add (by spend g) le_rfl

private theorem test_bound : ABound (small i) (B.test i s) (x₀, 0) (P i 1) := by
  refine ((g.cmp_trial hx s).noisy_bounds g ?_).1
  exact ((ABound.sub_center.mono (by spend g)).snd).congr
    fun _ _ => (sub_zero _).symm

private theorem test_lip {y z : Loc D.d × Reading D.d}
    (hy : dist y (x₀, 0) ≤ P i (-100))
    (hz : dist z (x₀, 0) ≤ P i (-100)) :
    dist (B.test i s y) (B.test i s z) ≤ P i (100 - 1) * dist y z := by
  have hh : P i (-100) ≤ small i / 2 := by
    power_bound g.hb
    · positivity
    · cost
  refine ((g.test_bound hx s).lip (half_lt_self (by positivity))
    (mem_closedBall.mpr (hy.trans hh)) (mem_closedBall.mpr (hz.trans hh))).trans ?_
  rw [sub_half]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  power_bound g.hb
  · positivity
  · cost

private theorem test_center : B.cmpValue i s x₀ = B.test i s (x₀, 0) :=
  ((g.cmp_trial hx s).compare g (mem_ball_self (by positivity))).eq

theorem cmp_bound : ‖B.cmpValue i s x₀‖ ≤ P i 100 := by
  rw [g.test_center hx]
  exact ((g.test_bound hx s).norm_le (by positivity)).trans (by spend g)

omit hx in
private theorem halo_eq {x} (hz : B.Halo i x) :
    B.CanSend i s (B.intoLevel i x) ∧ B.cmpValue i s x = B.test i s (x, 0) := by
  obtain ⟨x₀, hx, h⟩ := hz
  have hmem : (x, (0 : Reading D.d)) ∈ ball (x₀, 0) (small i) := by
    rw [mem_ball, dist_comm, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact h.trans_lt g.less
  exact ⟨(g.cmp_trial hx s).canSend g hmem, ((g.cmp_trial hx s).compare g hmem).eq⟩

theorem cmp_lip {x} (h : dist x₀ x ≤ P i (-100)) :
    dist (B.cmpValue i s x₀) (B.cmpValue i s x) ≤ P i (100 - 1) * dist x₀ x := by
  rw [g.test_center hx, (g.halo_eq s ⟨_, hx, h⟩).2]
  have he : dist (x₀, (0 : Reading D.d)) (x, 0) = dist x₀ x := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  rw [← he]
  exact g.test_lip hx s (by rw [dist_self]; positivity) (by rwa [dist_comm, he])

omit hx

variable {x} (hz : B.Halo i x)
include hz

theorem canSend : B.CanSend i s (B.intoLevel i x) := (g.halo_eq s hz).1

theorem cmp_noise {w : Reading D.d}
    (hw : dist (B.signal i (B.value i s) (B.intoLevel i x)) w ≤ P i (-100)) :
    dist (B.cmpValue i s x) (B.converted i x w) ≤
      P i (100 - 1) * dist (B.signal i (B.value i s) (B.intoLevel i x)) w := by
  let e := w - B.signal i (B.value i s) (B.intoLevel i x)
  have he : B.test i s (x, e) = B.converted i x w := by
    dsimp only [test, noisy, e]; rw [add_sub_cancel]
  have he' : dist e 0 = dist (B.signal i (B.value i s) (B.intoLevel i x)) w := by
    rw [dist_zero_right, dist_comm, dist_eq_norm]
  rw [(g.halo_eq s hz).2, ← he, ← he']
  obtain ⟨x₀, hx, h⟩ := hz
  rw [dist_comm] at h
  refine (g.test_lip hx s ?_ ?_).trans_eq ?_
  · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact h
  · rw [Prod.dist_eq, he']; exact max_le h hw
  · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]

end Here

end ComparisonBounds

/-!
## Interpolating through erasures

At a slot the given task is to interpolate its readout in the state
memory, more precisely to interpolate segment erasures outside a
mandatory set. Two steps:

* Drive the packet-value argument of `sample` by an interpolation. Freeze
  the other state argument of `sample`. By the already established small
  variation of `sample`, this step more than suffices in reset slots
  (including the long slot, with its especially small allowance for
  variation); there is no other state dependence in those slots.
* In packet-block slots we unfreeze. At common input to the block (given
  by the interpolation carried out in step one), we must account for
  changing the raw block itself. In the bridge formula for its readout,
  all biases cancel out of this change, so it suffices to interpolate the
  corresponding change to the strict reduced and contact outputs. This
  uses packet locality.
-/

variable (B : Kit D) (i : Row D)

private abbrev Subsets := Finset (CC.Seg B.k)

private abbrev Dials := CC.Seg B.k → ℝ

private abbrev Stage := B.Dials × Loc D.d

private abbrev erase (x) (s) := CC.deletion B.k i.1 s x

private def cue (s : B.Subsets) (x : Loc D.d) : B.Stage := (Mask.mute (B.δ i) s, x)

private def dial (y : B.Stage) : B.Dials := B.δ i • y.1

private abbrev scene (y : B.Stage) := B.boxes i y.2

private abbrev via (z) (v : B.Stage → ℝ) (y) := B.port i z (v y) (B.scene i y)

private def run (z) (m) (x) (v : B.Stage → ℝ) (y) :=
  B.sample i z x m (v y) (B.scene i y)

private structure Drive (x : State) (v : B.Stage → ℝ) : Prop where
  bound : ABound 1 v 0 1
  plays : ∀ s w, B.value i (B.erase i x s) = v (B.cue i s w)

private theorem dial_cue (s w) : B.dial i (B.cue i s w) = Mask.mute (B.δ i ^ 2) s := by
  exact (Mask.mute_square _ _).symm

variable {B i}

private theorem on_stage : ABound 1 (fun y : B.Stage => y) 0 1 :=
  ABound.sub_center.congr fun _ _ => (sub_zero _).symm

private theorem erase_valid {x} (hx : (B.M i).Valid x) (s) :
    (B.M i).Valid (B.erase i x s) :=
  ⟨hx.1, size_retain ..⟩

namespace Here

variable (g : B.Here i)
include g

private theorem dial_small : ABound 1 (B.dial i) 0 (B.r i 39000) := by
  refine ((ABound.const _).smul on_stage.fst).mono ?_
  have : 0 ≤ B.δ i := by unfold δ CC.δ; positivity
  rw [mul_one, Real.norm_of_nonneg this]
  exact g.tiny

private theorem drive (x) : ∃ v, B.Drive i x v := by
  obtain ⟨u, hu, hv⟩ := g.erasable x
  refine ⟨fun y => u (B.dial i y), hu.comp_zero g.dial_small (by spend g), fun s w => ?_⟩
  rw [dial_cue]
  exact hv _

private theorem boxes_wide {w} (hw : ‖w‖ < 1) :
    B.boxes i w ∈ ball (B.o i) (B.wide i) := by
  rw [mem_ball, dist_eq_norm, boxes, box, o, add_sub_cancel_left]
  power_bound g.hb [hw.le]
  cost

private theorem via_inner (z v s) {w} (hw : ‖w‖ < 1) :
    dist (B.via i z v (B.cue i s w)).1 B.l.ref ≤ B.l.rad / 2 :=
  (g.standard 0).inner g (y := B.boxes i w) (g.boxes_wide hw)

private theorem stage_trial {x v} (hv : B.Drive i x v) :
    B.Trial i (B.scene i) v 0 1 B.maxExp where
  lo := by cost
  hi := le_rfl
  chart := g.boxTrial.chart.comp_zero (f := fun y => (v y, y.2))
    (ab_pair hv.bound on_stage.snd) (by spend g)
  value := hv.bound.mono (by spend g)

end Here

/-! ### First step and rule for adding a correction -/

variable (B i)

private abbrev localAt (x : State) (j : ℕ) (u : B.Subsets) :=
  Interpolates (B.book i) B.k (scaleL i.1) (B.track i) (B.a i) j u (B.δ i)
    (fun s => B.trail i (B.erase i x s))

private abbrev limit (j : ℕ) :=
  if j = (B.book i).long then B.r i 30100 else B.r i 39400

private abbrev rawTag (z m x) :=
  (B.raw i z x).tag m

private abbrev rawRead (z m x) :=
  readout (B.g i) ((B.raw i z x).loc m)

namespace Here

variable {B i} (g : B.Here i)
include g

private theorem run_bound {x v} (hv : B.Drive i x v) {x'} (hx' : (B.M i).Valid x')
    {z m} (hm : m < B.len i z) :
    ABound 1 (B.run i z m x' v) 0 (B.b i 30070) :=
  (g.stage_trial hv).sample_bound g hx' hm.le

private theorem run_variation {x v} (hv : B.Drive i x v) {x'} (hx' : (B.M i).Valid x')
    {z m} (hm : m < B.len i z) :
    ABound 1 (fun y => B.run i z m x' v y - B.run i z m x' v 0) 0 (B.X i (-0.0006)) := by
  have hd : ABound 1 (fun y => B.run i z m x' v y - B.sample i z x' m 0 (B.o i))
      0 (B.X i (-0.0007)) :=
    (g.sample_variation hx' hm.le).comp_zero (f := fun y => (v y, y.2))
      (ab_pair hv.bound on_stage.snd) one_lt_two
  exact ((hd.variation le_rfl).mono (by rw [mul_one, div_one]; spend g)).congr
    fun y _ => (sub_sub_sub_cancel_right ..).symm

private theorem interpolate {x v} (hx : (B.M i).Valid x) (hv : B.Drive i x v)
    {j z m} (hc : B.cut i j = (z, m)) (hm : m < B.len i z)
    {u : B.Subsets} (R : B.Stage → Reading D.d) (hR : ABound 1 R 0 (B.limit i j))
    (tag : ∀ s, Disjoint u s →
      B.rawTag i z m (B.erase i x s) = B.rawTag i z m (B.erase i x ∅))
    (correct : ∀ s, Disjoint u s → ∀ w, ‖w‖ < 1 →
      let y := B.cue i s w
      let p := B.via i z v y
      B.rawRead i z m (B.erase i x s) p =
        B.rawRead i z m (B.erase i x ∅) p + R y) :
    B.localAt i x j u := by
  have ha := erase_valid hx ∅
  refine ⟨fun s hs => ?_, fun y => B.run i z m (B.erase i x ∅) v y + R y, ?_, ?_, ?_⟩
  · rw [g.tag (erase_valid hx s) hc, g.tag ha hc]
    exact tag s hs
  · refine ((g.run_bound hv ha hm).add hR).mono ?_
    unfold limit; split <;> spend g
  · refine (((g.run_variation hv ha hm).add (hR.variation le_rfl)).mono ?_).congr
      fun _ _ => add_sub_add_comm ..
    rw [mul_one, div_one]
    unfold limit; split <;> spend g
  · intro s hs w hw
    let y := B.cue i s w
    change readout (B.g i) _ (B.boxes i w) = B.run i _ _ _ v y + R y
    rw [g.loc (erase_valid hx s) hc,
      g.piece_readout (erase_valid hx s) hm.le (g.boxes_wide hw), hv.plays s w]
    rw [sample, run, sample, add_assoc]
    exact congrArg (_ + ·) (correct s hs w hw)

private theorem reset_slot {x} (hx : (B.M i).Valid x)
    {j m} (hc : B.cut i j = (none, m)) (hm : m < B.len i none) :
    B.localAt i x j ∅ := by
  obtain ⟨v, hv⟩ := g.drive x
  have hraw (a) : B.raw i none a = (B.reset i).trail := rfl
  refine g.interpolate hx hv hc hm (fun _ => 0) (ABound.zero.mono ?_)
    (fun _ _ => ?_) (fun _ _ _ _ => ?_)
  · unfold limit; split <;> positivity
  · rw [rawTag, rawTag, hraw, hraw]
  · dsimp only
    rw [rawRead, rawRead, hraw, hraw, add_zero]

end Here

/-! ### Correction in a packet block -/

private abbrev Patch :=
  B.Dials × Pairs D.d ℝ → Pairs D.d ℝ × ℝ

open Bridge

private def normalized (p : Loc D.d) : Pairs D.d ℝ :=
  (B.reach i)⁻¹ • ((pairsPC D.d).symm p.2)

private def rawData (post m x) (z) :=
  let a := ((B.path i post x).loc m).realPart
  (a.f (B.reach i • z), a.cot (B.reach i • z))

private def changeBy (p : Param) (d : Pairs D.d ℝ × ℝ) : Reading D.d :=
  (pairsPC D.d d.1, -(B.l.s i.1 p * d.2), sj B.l i.1 p * d.2)

private def correction (post v) (q : B.Patch) (y) :=
  let p := B.via i (some post) v y
  let z := B.normalized i p
  B.changeBy i p.1 (q (B.dial i y, z) - q (0, z))

private theorem render_change (m p) (d b : Pairs D.d ℝ × ℝ) :
    render B.l true i.1 m p d.1 d.2 =
      render B.l true i.1 m p b.1 b.2 + B.changeBy i p (d - b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [render, changeBy, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  · rw [map_sub, add_sub_cancel]
  · est
  · est

namespace Here

variable {B i} (g : B.Here i)
include g

private theorem via_bound {x v} (hv : B.Drive i x v) (post) :
    ABound 1 (fun y => B.normalized i (B.via i (some post) v y)) 0 (B.r i 39000) := by
  have h : ABound 1 (fun y => (B.via i (some post) v y).2) 0 (B.X i (-0.9555)) :=
    ab_offset ((g.stage_trial hv).port_pad g (some post))
  have hz : ABound 1 (fun y => (pairsPC D.d).symm (B.via i (some post) v y).2)
      0 (B.X i (-0.9555)) := by
    refine ABound.pi (by positivity) ?_
    rintro (j | j)
    · exact h.fst.apply j
    · exact h.snd.apply j
  refine ((ABound.const (B.reach i)⁻¹).smul hz).mono ?_
  unfold reach Packet.reach
  spend g

private theorem patch_bound {q : B.Patch} (hq : ABound 1 (fun y => q y - q 0) 0 (B.b i 45000))
    {w : B.Stage → B.Dials × Pairs D.d ℝ} (hw : ABound 1 w 0 (B.r i 39000)) :
    ABound 1 (fun y => q (w y) - q 0) 0 (B.r i 39200) := by
  have h := hq.schwarz_bound (s := B.r i 39100) (sub_self _) (by spend g)
  exact (h.comp_zero hw (by spend g)).mono (by rw [div_one]; spend g)

private theorem correction_bound {x v} (hv : B.Drive i x v) {q : B.Patch}
    (hq : ABound 1 (fun y => q y - q 0) 0 (B.b i 45000)) (post) :
    ABound 1 (B.correction i post v q) 0 (B.r i 39400) := by
  let p := B.via i (some post) v
  let z y := B.normalized i (p y)
  have hz := g.via_bound hv post
  have hd : ABound 1 (fun y => q (B.dial i y, z y) - q (0, z y)) 0 (B.r i 39300) :=
    (((g.patch_bound hq (ab_pair g.dial_small hz)).sub
      (g.patch_bound hq (ab_pair (ABound.zero.mono (by positivity)) hz))).mono
        (by spend g)).congr fun y _ => (sub_sub_sub_cancel_right ..).symm
  have hp : ABound 1 (fun y => (p y).1 - B.l.ref) 0 (B.l.rad / 2) :=
    (g.stage_trial hv).param g
  have hs := g.calm.scale_comp hp
  have hj := g.calm.sj_comp hp
  exact ((ab_pairsPC hd.fst).prodMk (ab_pair (hs.mul hd.snd).neg (hj.mul hd.snd))).mono (by spend g)

private theorem render_read {x} (hx : (B.M i).Valid x) {post m}
    (hm : m < B.len i (some post)) {p : Loc D.d} (hp : dist p.1 B.l.ref ≤ B.l.rad / 2) :
    B.rawRead i (some post) m x p =
      let d := B.rawData i post m x (B.normalized i p)
      render B.l true i.1 m p.1 d.1 d.2 := by
  have hr : B.reach i ≠ 0 := by unfold reach Packet.reach; positivity
  have hm' : m ≤ (B.path i post x).len := by rw [g.path_len hx]; exact hm.le
  dsimp only [rawData]
  rw [normalized, smul_inv_smul₀ hr]
  exact (g.window hx post).convert_readout B.he g.calm hp true hm'

private theorem packet_correct {x} (hx : (B.M i).Valid x) (v) {post m}
    (hm : m < B.len i (some post)) {q : B.Patch} {u : B.Subsets}
    (hq : ∀ s, Disjoint u s → ∀ z,
      B.rawData i post m (B.erase i x s) z = q (Mask.mute (B.δ i ^ 2) s, z))
    (s) (hs : Disjoint u s) (w) (hw : ‖w‖ < 1) :
    let y := B.cue i s w
    let p := B.via i (some post) v y
    B.rawRead i (some post) m (B.erase i x s) p =
      B.rawRead i (some post) m (B.erase i x ∅) p + B.correction i post v q y := by
  have hp := g.via_inner (some post) v s hw
  dsimp only
  rw [g.render_read (erase_valid hx s) hm hp, g.render_read (erase_valid hx ∅) hm hp]
  dsimp only [correction]
  rw [hq s hs, hq ∅ (by simp), Mask.mute_empty, dial_cue]
  exact B.render_change ..

private theorem localizes (ptr j) (hj : j < (B.book i).len) :
    ∃ u : B.Subsets, u.card ≤ 6 * B.k.K ∧
      ∀ x, (B.M i).Valid x → x.1 = ptr → B.localAt i x j u := by
  obtain ⟨z, m, hc⟩ : ∃ z m, B.cut i j = (z, m) := ⟨_, _, rfl⟩
  have hm := cut_slot hc hj
  cases z with
  | none =>
    exact ⟨∅, by simp, fun _ hx _ => g.reset_slot hx hc hm⟩
  | some post =>
    have hne : j ≠ (B.book i).long := fun h => by cases ((g.long_iff hc).mp h).1
    obtain ⟨_, hC, u, hu, loc⟩ := g.locality post ptr m hm
    refine ⟨u, hu, fun x hx hptr => ?_⟩
    obtain ⟨v, hv⟩ := g.drive x
    obtain ⟨q, hq, he⟩ := loc x hptr hx
    refine g.interpolate hx hv hc hm (B.correction i post v q) ?_ (fun s hs => ?_)
      (g.packet_correct hx v hm fun s hs => (he s hs).2)
    · rw [limit, ite_eq_right hne]
      exact g.correction_bound hv (hq.mono hC) post
    · exact congrArg Sum.inl ((he s hs).1.trans (he ∅ (by simp)).1.symm)

/-- Soundness at all good rows. -/
theorem sound : Sound B.l B.k i.1 (B.a i) (B.M i) (B.tick i) where
  book := g.book_good
  tick _ := g.one
  start _ := g.start_frame
  arrival _ := g.arrival
  join x _ := B.join i x
  localizes := g.localizes
  value_le := g.value
  erasable := g.erasable

end Here
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Kit
