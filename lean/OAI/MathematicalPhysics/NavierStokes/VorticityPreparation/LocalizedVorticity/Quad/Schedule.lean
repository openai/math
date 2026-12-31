module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Phase
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Flight
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Sweep

/-! # Averaging the quadratic observables

## A quadratic batch

This bundles the excursion grid we will sweep, along with
some price constraints for the complete stroke.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.Quadrature
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Quad
open Set Metric Filter
open scoped ContDiff Topology
open Quadratic Lens Quads
open scoped FastVector StrokePay PocketPay

structure Batch (p : Cell) (r : Rig) (R : ℝ) where
  L : Loop
  S : ℝ
  ε : ℝ
  m : ℕ
  n : ℕ
  fair : Fair p r L S R ε m n
  range : R ∈ Icc 1 (cap p)
  cost : S ^ (10 ^ 16 : ℝ) ≤ cap p

namespace Batch
section
variable {p : Cell} {r : Rig} {R : ℝ} (b : Batch p r R)

def loop (s : ℝ) := b.L.run (yaw s)

/-- Observation averaged over phases, then angles. -/
def mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Motion → E) :=
  Trapezoidal.avg b.m (fun s => Trapezoidal.avg b.n (fun σ => f (b.loop s σ)))

lemma facts :
    100 ≤ b.S ∧ b.S ^ (10 ^ 16 : ℝ) ≤ cap p ∧ 0 < b.ε ∧ b.ε ≤ p.E ^ (-100 : ℝ) :=
  ⟨b.fair.large, b.cost, b.fair.tiny⟩

lemma proper_yaw (s) : Proper (yaw s) := det_yaw s

def lens (s : ℝ) := b.L.depth (yaw s)
def center (s σ : ℝ) := b.L.mark (yaw s) σ

/-- Coupling is insensitive to the yaw. Explicit lemma to avoid expensive
kernel comparison between terms at different yaw parameters. -/
private lemma coupling_lens (s a t) : κ p (b.lens s t) = κ p (b.lens a t) := by
  have e (O O') : κ p (b.L.depth O t) = κ p (b.L.depth O' t) := rfl
  exact e (yaw s) (yaw a)

lemma center_eq {t z} (ht : t ∈ Loop.middle) (hz : |z| ≤ R) (s σ) :
    b.center s σ t z = mark b.L σ t z :=
  b.fair.axes _ _ (proper_yaw _) proper_home _ t ht z hz

lemma level_center (t z s σ) (x) :
    level (b.lens s t) (b.loop s σ) t (axis z) x =
      yaw s ((b.center s σ t z).1 x) := by
  simp only [level, lens, center, Loop.mark, Depth.marker]
  rw [map_smul, show (b.L.depth (yaw s) t).axes (unitVec 2) = _ from yaw_vertical s]
  rfl

lemma seed_fit {z} (hz : |z| ≤ R) (σ t) :
    (rows (mark b.L σ t z).1).Fit b.S := by
  refine (marker_size (b.fair.basics _ proper_home σ t)
    (b.fair.view _ proper_home σ t).safe.toOrdered (by pay [b.facts]) ?_).2
  simpa [norm_smul]

variable [Cash p]

lemma photo (s σ t) : Photo p R (b.lens s t) (b.loop s σ) t :=
  Photo.of_basic (yaw_vertical _) b.range
    (by constructor <;> pay [b.facts]) (by pay [b.facts])
    (b.fair.basics _ (proper_yaw _) σ t)
    (b.fair.view _ (proper_yaw _) σ t).safe
    (b.fair.jet _ (proper_yaw _) σ t 6) (by pay [])

lemma strip_middle {t z} (ht : t ∈ Loop.middle) (hz : |z| ≤ R) (s σ) :
    (b.lens s t).d • strip (b.loop s σ) t z =
      (rows (mark b.L σ t z).1).turn s := by
  rw [(b.photo s σ t).strip_eq]
  refine rows_yaw fun x => ?_
  rw [b.level_center, b.center_eq ht hz]

lemma shallow {t} (ht : t ∉ Loop.middle) (s) : ¬ deep p (b.lens s t) := by
  rw [deep, show (b.lens s t).m = 1 from b.fair.shallow t ht]
  exact not_le.mpr (by pay)

end

/-! ## Beam calibration in a batch

At each time of the unit loops, average first in angle. On the
middle portion the marked geometry applies. So the angle
average gives the round planar kernel and the remaining
strength factor washes to a common value under phase averaging.
Outside the middle both quantities are negligible.
-/

section
open _root_.MeasureTheory

private lemma avg_integral (m : ℕ) {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → X → E}
    (h : ∀ s, Integrable (f s) μ) :
    Trapezoidal.avg m (fun s => ∫ y, f s y ∂μ) = ∫ y, Trapezoidal.avg m (fun s => f s y) ∂μ := by
  simp only [Trapezoidal.avg]
  rw [integral_smul, integral_finsetSum _ (fun _ _ => h _)]

private lemma avg_integrable (m : ℕ) {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → X → E}
    (h : ∀ s, Integrable (f s) μ) :
    Integrable (fun y => Trapezoidal.avg m (fun s => f s y)) μ :=
  (integrable_finsetSum _ fun _ _ => h _).smul _

variable {p : Cell} [Cash p] {r : Rig} {R : ℝ} (b : Batch p r R)
  {P : ℝ} {W : R3 → R3} {w : Register}
  (h : Chart p.N P W w) {c x : R3}
  (hc : Site R c) (hx : ‖x‖ ≤ 2 * spanN p.N)

include h hx

private lemma aim_mean {q : Pair} (hf : q.Fit b.S) :
    ‖Trapezoidal.avg b.m (fun s => aim p.N P W (q.turn s) x) - far p.N P W x‖ ≤
      p.E ^ (-90 : ℝ) := by
  have hi s := (continuous_aim_kernel P h.smooth
    (show 0 < (q.turn s).D by simpa [Pair.D_turn] using hf.D_pos)
    x).continuousOn.integrableOn_compact (μ := volume) (compact_disk p.N)
  unfold aim far
  rw [avg_integral b.m hi, ← integral_sub (avg_integrable b.m hi)]
  swap
  · exact integrable_disk p.N x (smooth_far_kernel h.smooth P P⁻¹)
  refine (norm_setIntegral_le_of_norm_le_const (C := b.ε * fee p.N)
    (compact_disk p.N).measure_lt_top ?_).trans ?_
  · intro y hy
    rw [avg_smul, avg_smul, ← smul_sub, ← smul_sub]
    have hk := b.fair.angles q hf _ (h.pitch.far_from_origin hy hx)
      (h.pitch.ray_jet (k := 0) (σ := 1) hy hx).norm_le
    have hv : ‖vorticity W y x‖ ≤ fee p.N :=
      (PiLp.norm_apply_le ..).trans (h.jet _ trivial).norm_le
    rw [norm_smul, norm_smul]
    pay [hk, hv, h.pitch.range]
  · rw [disk, area_eq (by pay)]
    pay [b.facts, h.pitch.vol, area_nonneg]

private def probe (u : Mark) := (rows u.1).strength

omit h hx [Cash p] in
private lemma probe_test : Test b.S probe := by
  intro m hm hf k
  let M := b.S ^ 3
  have hf' := hf.mono (M := M) (by dsimp [M]; pay [b.facts])
  have hj : JetBoundAt k 1 1 (fun m : Mark => rows m.1) m M :=
    ((JetBoundAt.id (x := m)).fst.map rows).weaken (by dsimp [M]; pay [b.facts, norm_rows, hm])
  have hp : Pair.paid M := by
    dsimp [M]
    exact ⟨by pay [b.fair.paid], by pay [b.fair.paid], by pay [b.fair.paid]⟩
  exact (Pair.jet_strength (P := fun m : Mark => rows m.1) hf' hj
    (by dsimp [M]; constructor <;> pay [b.facts]) hp).weaken
    (by dsimp [M]; pay [b.facts])

private def anomaly (p : Cell) (P : ℝ) (W : R3 → R3) (c x : R3) (F : Motion) (t : ℝ) :=
  beam p P W c F t x - intensity p F t • far p.N P W x

include hc

include b in
omit h in
private lemma height_lt : |cell p c x 2| < R :=
  (PiLp.norm_apply_le _ _).trans_lt
    ((hc.buffer b.range.1 (by pay)).trans_lt (by pay [b.range.1]))

/-- Contribution left over after angle averaging. -/
private def offset (t z σ : ℝ) :=
  probe (mark b.L σ t z) - probe (mark b.L σ t 0)

private lemma anomaly_angle {t} (ht : t ∈ Loop.middle) (σ) :
    ‖Trapezoidal.avg b.m (fun s => anomaly p P W c x (b.loop s σ) t)
      - κ p (b.lens 0 t) • b.offset t (cell p c x 2) σ • far p.N P W x‖ ≤
      p.E ^ (-80 : ℝ) := by
  let z := cell p c x 2
  have hz : |z| ≤ R := (b.height_lt hc hx).le
  have hz0 : |(0 : ℝ)| ≤ R := by pay [b.range.1]
  let q := rows (mark b.L σ t z).1
  let B := far p.N P W x
  let k := κ p (b.lens 0 t)
  let c₀ := probe (mark b.L σ t 0)
  have eq s : anomaly p P W c x (b.loop s σ) t =
      k • (q.strength • aim p.N P W (q.turn s) x - c₀ • B) := by
    rw [anomaly, (b.photo s σ t).beam_eq, (b.photo s σ t).intensity_eq,
      face_eq, b.strip_middle ht hz, b.strip_middle ht hz0, shot, Pair.strength_turn,
      Pair.strength_turn, mul_smul, ← smul_sub]
    exact congrArg (· • _) (b.coupling_lens s 0 t)
  rw [funext eq, avg_smul, avg_sub, avg_smul, avg_const b.fair.yaw_count.1]
  change ‖k • (q.strength • _ - c₀ • B) - k • (q.strength - c₀) • B‖ ≤ _
  rw [← smul_sub, sub_smul, sub_sub_sub_cancel_right, ← smul_sub,
    norm_smul, norm_smul]
  have hf : q.Fit b.S := b.seed_fit hz _ _
  dsimp only [k, B]
  pay [b.facts, (b.photo 0 σ t).coupling, hf.strength_bounds b.fair.paid, b.aim_mean h hx hf]

omit hc [Cash p] in
private lemma round_size :
    ‖far p.N P W x‖ ≤ p.N ^ 5 :=
  (h.velocity x (mem_closedBall_zero_iff.mpr hx)).norm_le

lemma beam_mean (t) :
    ‖b.mean (fun F => beam p P W c F t x - intensity p F t • far p.N P W x)‖ ≤
      p.E ^ (-40 : ℝ) := by
  by_cases ht : t ∈ Loop.middle
  · have e := norm_avg_le (n := b.n) (b.anomaly_angle h hc hx ht)
    rw [avg_sub, avg_comm, avg_smul, avg_smul_const] at e
    let z := cell p c x 2
    let d := Trapezoidal.avg b.n (b.offset t z)
    let k := κ p (b.lens 0 t)
    have hd : ‖d‖ ≤ b.ε := by
      unfold d offset
      rw [avg_sub]
      exact b.fair.scalar t ht z (b.height_lt hc hx).le probe b.probe_test
    refine (norm_le_norm_sub_add _ (k • d • far p.N P W x)).trans
      ((add_le_add_left e _).trans ?_)
    dsimp only [k]
    pay [hd, b.facts, round_size h hx, (b.photo 0 0 t).coupling]
  refine norm_avg_le (fun s => norm_avg_le (fun σ => ?_))
  have g := b.photo s σ t
  pay [g.shallow (b.shallow ht s), g.intensity_bounds, g.coupling,
    (g.beam_jet h.pitch h.toShape hc hx).norm_le, round_size h hx]

end

/-! ## Calibrating the diffusion model

Comparison between different sites for averaged smear.
In the double bracket with a horizontal column we need only
its value and vertical derivative: thus there is a quadratic
test directly on the marker.
-/

section

private def spread (W : R3 → R3) (x v : R3) (Z : Mat 3 3) :=
  fderiv ℝ (fderiv ℝ W) x v v - Z (fderiv ℝ W x v) -
    Z (fderiv ℝ W x v - Z (W x))

private lemma bracket_eq {Y W : R3 → R3} (hy : ContDiff ℝ ∞ Y) (hw : ContDiff ℝ ∞ W)
    {x v : R3} {Z : Mat 3 3} (hyx : ∀ r : ℝ,
      Y (x + r • v) = v ∧ fderiv ℝ Y (x + r • v) = Z) :
    lieBracket Y (lieBracket Y W) x = spread W x v Z := by
  let l (r : ℝ) := x + r • v
  have hl : HasDerivAt l v (0 : ℝ) := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have eq : lieBracket Y W ∘ l = fun r => fderiv ℝ W (l r) v - Z (W (l r)) := by
    funext r
    rw [Function.comp, lieBracket, advect_eq_fderiv, advect_eq_fderiv, (hyx r).1, (hyx r).2]
  have hb := contDiff_trAdv (hu := hy) lieBracket_op hw (k := ∞) (by simp)
  have hw' : ContDiff ℝ ∞ (fderiv ℝ W) := hw.fderiv_right (by simp)
  have hb' := (hb.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hl
  have h₁ := (hw'.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hl
  have h₂ := (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hl
  rw [eq] at hb'
  have he := hb'.unique ((h₁.clm_apply (hasDerivAt_const _ v)).sub
    (Z.hasFDerivAt.comp_hasDerivAt _ h₂))
  have hx := hyx 0
  simp only [l, zero_smul, add_zero, map_zero] at hx he
  rw [lieBracket, advect_eq_fderiv, advect_eq_fderiv, hx.1, hx.2, he, lieBracket,
    advect_eq_fderiv, advect_eq_fderiv, hx.1, hx.2]
  rfl

variable {p : Cell} {r : Rig} {R : ℝ} (b : Batch p r R)

private def channel (s t : ℝ) (j : Fin 3) : Mat 3 3 →L[ℝ] R3 :=
  θ p (b.lens s t) • plane.comp
    (((yaw s) : Mat 3 3).comp (ContinuousLinearMap.apply ℝ R3 (unitVec j)))

private lemma channel_apply (s t j) (M) :
    b.channel s t j M = θ p (b.lens s t) • plane (yaw s (M (unitVec j))) := rfl

private lemma channel_horizontal (s t j M) : b.channel s t j M 2 = 0 := by
  rw [b.channel_apply, plane_apply]
  simp

private def slope (s t : ℝ) (j : Fin 3) (M : Mat 3 3) : Mat 3 3 :=
  outer ((p.h * (b.lens s t).m) • b.channel s t j M) (unitVec 2)

private def hazeProbe (s t : ℝ) (W : R3 → R3) (x : R3) (m : Mark) :=
  ∑ j, spread W x (b.channel s t j m.1) (b.slope s t j m.2)

variable [Cash p]

private lemma channel_norm (s t j) : ‖b.channel s t j‖ ≤ θ p (b.lens s t) := by
  have hd := (b.photo s 0 t).diffusion
  refine (b.channel ..).opNorm_le_bound hd.1.le (fun M => ?_)
  rw [b.channel_apply, norm_smul]
  have hi := plane.le_opNorm (yaw s (M (unitVec j)))
  rw [LinearIsometryEquiv.norm_map] at hi
  pay [hd, plane_bound, hi, M.le_opNorm (unitVec j), norm_unitVec (𝕜 := ℝ) j]

variable {W : R3 → R3}

private lemma spread_jet {m : Mark} {ρ : ℝ} {k : ℕ} {v Z}
    (hw : Shape p.N W) (x : R3)
    (hv : JetBoundAt k 1 ρ v m (p.E⁻¹))
    (hz : JetBoundAt k 1 ρ Z m (p.E⁻¹)) :
    JetBoundAt k 1 ρ (fun u => spread W x (v u) (Z u)) m 1 := by
  have hj := hw.jet x trivial
  have hj' := hj.fderiv zero_lt_one
  have h0 := hj.norm_le
  have h1 := hj'.norm_le
  have h2 := (hj'.fderiv zero_lt_one).norm_le
  simp only [max_self, Real.rpow_one, div_one] at h1 h2
  have hd := hv.map (fderiv ℝ W x)
  exact ((((hv.map _).clm_apply hv).sub (hz.clm_apply hd)).sub
    (hz.clm_apply (hd.sub (hz.clm_apply (JetBoundAt.const _))))).weaken (by pay)

private lemma hazeProbe_test (hw : Shape p.N W) (s t x) :
    Test b.S (b.hazeProbe s t W x) := by
  intro m hm _ k
  have g := b.photo s 0 t
  unfold hazeProbe
  refine (JetBoundAt.sum_fin fun j => spread_jet hw x ?_ ?_).weaken
    (by pay [b.facts])
  · exact (JetBoundAt.id.fst.map _).weaken
      (by pay [b.channel_norm s t j, hm, b.facts, g.diffusion])
  · exact (((JetBoundAt.const _).smul (JetBoundAt.id.snd.map _)).outer (JetBoundAt.const _)).weaken
      (by rw [norm_unitVec]; pay [b.channel_norm s t j, hm, b.facts, g.diffusion, g.facts])

private lemma center_deriv (s σ t z) :
    HasDerivAt (fun u => (b.center s σ t u).1)
      ((b.lens s t).m • (b.center s σ t z).2) z := by
  let q := b.lens s t
  let F := b.loop s σ
  let M (u : ℝ) := q.ninv F t (q.axes (axis u))
  have hd : ContDiff ℝ ∞ M :=
    (q.smooth_ninv F t).comp (q.axes.contDiff.comp smooth_axis)
  change HasDerivAt M (q.m • q.m⁻¹ • deriv M z) z
  rw [smul_smul, mul_inv_cancel₀ (b.photo s σ t).pos_m.ne', one_smul]
  exact (hd.differentiable (by simp) z).hasDerivAt

private lemma mist_center (c s σ t j x) :
    let Y := mist p c (b.loop s σ) j t
    let m := b.center s σ t (cell p c x 2)
    Y x = b.channel s t j m.1 ∧ fderiv ℝ Y x = b.slope s t j m.2 := by
  have g := b.photo s σ t
  let wire z := b.channel s t j (b.center s σ t z).1
  have eq : mist p c (b.loop s σ) j t = wire ∘ (fun y => cell p c y 2) := by
    rw [g.mist_eq]
    funext y
    rw [modelFrame, screen, g.level_plane, mul_apply_eq_comp, b.level_center]
    rfl
  rw [eq]
  refine ⟨rfl, ?_⟩
  let z := cell p c x 2
  let u := b.channel s t j (b.center s σ t z).2
  have hd : HasDerivAt wire ((b.lens s t).m • u) z := by
    simpa only [map_smul] using!
      (b.channel s t j).hasFDerivAt.comp_hasDerivAt z (b.center_deriv s σ t z)
  let π : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hz : HasFDerivAt (fun y => cell p c y 2) (p.h • π) x :=
    (π.hasFDerivAt.const_smul p.h).const_add (c 2)
  rw [(hd.hasFDerivAt.comp x hz).fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [slope, outer_apply, dot_unitVec_left]
  change (p.h * v 2) • (b.lens s t).m • u = _
  rw [smul_smul, smul_smul, mul_comm p.h, mul_assoc]

private lemma smear_eq (hw : Shape p.N W) (c s σ t x) :
    smear p W c (b.loop s σ) t x =
      b.hazeProbe s t W x (b.center s σ t (cell p c x 2)) := by
  refine Finset.sum_congr rfl fun j _ => bracket_eq ?_ hw.smooth ?_
  · have h := (smooth_mist p c (b.loop s σ) j).comp ((contDiff_const (c := t)).prodMk contDiff_id)
    exact h
  · intro a
    let v := b.channel s t j (b.center s σ t (cell p c x 2)).1
    have hv : v 2 = 0 := b.channel_horizontal _ _ _ _
    have he : cell p c (x + a • v) 2 = cell p c x 2 := by simp [cell, hv]
    have hg := b.mist_center c s σ t j (x + a • v)
    rw [he] at hg
    exact hg

lemma smear_mean (hw : Shape p.N W) {c d} (hc : Site R c) (hd : Site R d)
    {x} (hx : ‖x‖ ≤ 2 * spanN p.N) (t) :
    ‖b.mean (fun F => smear p W c F t x - smear p W d F t x)‖ ≤
      p.E ^ (-40 : ℝ) := by
  refine norm_avg_le (fun s => ?_)
  by_cases ht : t ∈ Loop.middle
  · let H := b.hazeProbe s t W x
    let u := Trapezoidal.avg b.n (fun σ => H (mark b.L σ t 0))
    have close {c} (hc' : Site R c) :
        ‖Trapezoidal.avg b.n (fun σ => smear p W c (b.loop s σ) t x) - u‖ ≤ b.ε := by
      have hz := (b.height_lt hc' hx).le
      simp_rw [b.smear_eq hw, b.center_eq ht hz]
      exact b.fair.vector _ ht _ hz H (b.hazeProbe_test hw _ _ _)
    rw [avg_sub, ← sub_sub_sub_cancel_right _ _ u]
    pay [b.facts, close hc, close hd]
  · refine norm_avg_le fun σ => ?_
    have g := b.photo s σ t
    pay [g.diffusion, g.shallow (b.shallow ht s),
      (g.smear_estimate hw hc x trivial).norm_le,
      (g.smear_estimate hw hd x trivial).norm_le]

end

/-! ## Producing the flight certificate

Sweep the batch and deliver it to the slot, using lens APIs.
The sensor identity transfers the batch calibrations.
-/

variable {p : Cell} {r : Rig} (b : Batch p r r.aperture)

/-- Delivery price. -/
abbrev fare := b.S ^ (10 ^ 16 : ℝ)

private structure Delivered (S : Stroke) : Prop where
  flight : r.Play p .quad (fieldZone r) S.a S.b S.F
  arrive : S.F S.b = id
  dur : S.b - S.a ∈ Icc b.fare⁻¹ 1
  picture (t) : ∃ q, Photo p r.aperture q S.F t ∧
    q.View p .quad r.pay.P (fieldZone r) S.F t (sidePer p.L)
  measure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Motion → ℝ → E} :
    Sensor (fieldZone r) f →
    ∫ t in S.a..S.b, f S.F t =
      (S.b - S.a) • ∫ t in (0 : ℝ)..1, b.mean (fun F => f F t)

variable [Cash p]

private theorem delivered
    (hr : r.Good p) (hf : r.aperture ≤ r.seat) (hd : r.Delivery p b.fare)
    {a e} (hl : e - a ∈ Icc b.fare⁻¹ 1) :
    ∃ S, S.a = a ∧ S.b = e ∧ Delivered b S := by
  obtain ⟨F, hf', h⟩ := exists_sweep hr b.fair.toSound proper_yaw b.fair.yaw_count.1 b.fair.count.1
  have sealing := hf'.mono hr (Q := b.fare) (by pay [b.facts, b.fair.yaw_count, b.fair.count])
  have view (u : ℝ) : ∃ q, Photo p r.aperture q F u ∧
      q.View p .quad b.fare (fieldZone r) F u r.side := by
    obtain ⟨s, σ, v, hv⟩ := h.visit u
    refine ⟨_, (b.photo s σ v).germ ?_, Depth.View.view_mono StrokeCash.toStrokeSize
      (b.fair.view _ (proper_yaw s) σ v) (by pay [b.facts]) subset_rfl hv⟩
    intro x _
    rw [hv]
    exact EventuallyEq.refl _ _
  obtain ⟨G, hg, -, he, hstop, hv⟩ := hd sealing.sealed le_rfl (closedBall_subset_closedBall hf)
    (fun t => (view t).imp fun _ h' => h'.2) hl.1
  have hr' : r.aperture < p.L / 3 := by
    pay [hf, hr.room, hr.seat_min, hr.work_min, hr.support_min]
  refine ⟨⟨a, e, G⟩, rfl, rfl, hg, hstop hf'.endpoint, hl, ?_, ?_⟩
  · intro t
    obtain ⟨q, hp, hq⟩ := view ((t - a) / (e - a))
    refine ⟨q, hp.germ (fun x hx => ?_), hv _ q t hq⟩
    filter_upwards [continuous_norm.continuousAt.eventually
      (eventually_lt_nhds (hx.trans_lt hr'))] with y hy
    exact he t y hy.le
  · intro E _ _ f hf
    dsimp only
    have ha : a < e := sub_pos.mp ((by pay [b.facts] : 0 < b.fare⁻¹).trans_le hl.1)
    rw [hf.retime (G := F) ha, h.measure hf]
    · rfl
    · exact fun t _ x hx => he t _ ((mem_closedBall_zero_iff.mp hx).trans hr'.le)

private lemma germ_on {F G : Motion} {t u} (he : EqOn (F t) (G u) (fieldZone r))
    {y} (hy : ‖y‖ < r.aperture) : F t =ᶠ[𝓝 y] G u :=
  he.eventuallyEq_of_mem (closedBall_mem_nhds_of_mem
    (by simpa [mem_ball] using hy))

private lemma strip_germ {F G : Motion} {t u z}
    (h : F t =ᶠ[𝓝 (axis z)] G u) :
    strip F t z = strip G u z := by
  rw [strip, strip, Depth.B_eq_of_germ h]

private lemma sliceTime {f : ℝ → R3 → R3} (h : ContDiff ℝ ∞ (Function.uncurry f)) (x) :
    Continuous (fun t => f t x) :=
  h.continuous.comp (continuous_id.prodMk continuous_const)

include b

omit [Cash p] in
private lemma intensity_sensor : Sensor (fieldZone r) (intensity p) :=
  ⟨fun F => (smooth_intensity p F).continuous,
   fun he => by rw [intensity, intensity, strip_germ
     (germ_on he (by rw [norm_axis]; pay [b.range.1]))]⟩

variable {W : R3 → R3} {c x : R3}

private lemma inside (hc : Site r.aperture c) (hx : ‖x‖ ≤ 2 * spanN p.N) :
    ‖axis (cell p c x 2)‖ < r.aperture :=
  (norm_axis _).trans_lt (b.height_lt hc hx)

private lemma smear_sensor (h : ContDiff ℝ ∞ W)
    (hc : Site r.aperture c) (hx : ‖x‖ ≤ 2 * spanN p.N) :
    Sensor (fieldZone r) (fun F t => smear p W c F t x) :=
  ⟨fun F => sliceTime (smooth_smear p c F h) _,
    fun he => smear_germ (germ_on he (b.inside hc hx))⟩

private lemma beam_sensor (P) (h : ContDiff ℝ ∞ W)
    (hc : Site r.aperture c) (hx : ‖x‖ ≤ 2 * spanN p.N) :
    Sensor (fieldZone r) (fun F t => beam p P W c F t x) :=
  ⟨fun F => sliceTime (smooth_beam p P h c F) _,
    fun he => by rw [beam, beam, strip_germ (germ_on he (b.inside hc hx))]⟩

variable {b} {S : Stroke}
open intervalIntegral

private lemma gap (h : Delivered b S) {f g : Motion → ℝ → R3}
    (hf : Sensor (fieldZone r) f) (hg : Sensor (fieldZone r) g)
    (he : ∀ t, ‖b.mean (fun F => f F t - g F t)‖ ≤ p.E ^ (-40 : ℝ)) :
    ‖(∫ t in S.a..S.b, f S.F t) - ∫ t in S.a..S.b, g S.F t‖ ≤ p.E ^ (-40 : ℝ) := by
  have hs : Sensor (fieldZone r) (fun F t => f F t - g F t) :=
    ⟨fun F => (hf.continuous F).sub (hg.continuous F),
      fun e => by rw [hf.local_eq e, hg.local_eq e]⟩
  rw [← integral_sub ((hf.continuous _).intervalIntegrable ..)
    ((hg.continuous _).intervalIntegrable ..), h.measure hs, norm_smul]
  have hi := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (fun t _ => he t)
  simp only [sub_zero, abs_one, mul_one] at hi
  pay [hi, h.dur.1, h.dur.2, b.facts]

variable (b) in
omit [Cash p] in
private lemma mean_lower {c : ℝ} {f : Motion → ℝ} (h : ∀ s σ, c ≤ f (b.loop s σ)) :
    c ≤ b.mean f := by
  refine (avg_const b.fair.yaw_count.1 c).ge.trans (avg_mono (fun s => ?_))
  exact (avg_const b.fair.count.1 c).ge.trans (avg_mono (h s))

private lemma flux_min (h : Delivered b S) : p.E ^ (-2.852 : ℝ) ≤ light p S := by
  let f t := b.mean (fun F => intensity p F t)
  have hi : Continuous f :=
    continuous_avg (fun _ => continuous_avg (fun _ => b.intensity_sensor.continuous _))
  have hn (t) : 0 ≤ f t := b.mean_lower fun s σ => by
    have g := b.photo s σ t
    pay [g.coupling, g.intensity_bounds]
  have ht (t) (ht : t ∈ Loop.tip) : p.E ^ (-2.851 : ℝ) ≤ f t := b.mean_lower fun s σ => by
    have g := b.photo s σ t
    have hp : p.E ^ (0.2 : ℝ) ≤ p.h * (b.lens s t).m := b.fair.quad rfl t ht
    pay [hp, g.coupling, g.intensity_bounds, g.facts]
  have hh := Loop.integral_tip hi hn ht
  rw [light, h.measure b.intensity_sensor, smul_eq_mul]
  change _ ≤ _ * ∫ t in (0 : ℝ)..1, f t
  pay [hh, h.dur.1, b.facts]

private lemma flux_max (h : Delivered b S) : light p S ≤ p.E ^ (-2.848 : ℝ) := by
  refine (Real.le_norm_self _).trans
    ((norm_integral_le_of_norm_le_const (C := p.E ^ (-2.848 : ℝ)) ?_).trans ?_)
  · intro t _
    obtain ⟨_, g, _⟩ := h.picture t
    pay [g.intensity_bounds, g.coupling]
  · pay [b.facts, h.dur.1, h.dur.2]

variable (b)

theorem plan (hr : r.Good p) (hf : r.aperture ≤ r.seat)
    (hp : r.pay.P ∈ Icc 1 (p.E ^ strokeTiny)) (hd : r.Delivery p b.fare)
    {a e} (hl : e - a ∈ Icc b.fare⁻¹ 1) :
    ∃ S, S.a = a ∧ S.b = e ∧ Flight p r S := by
  obtain ⟨S, ha, he, h⟩ := b.delivered hr hf hd hl
  refine ⟨S, ha, he, hr, hp, ⟨?_, h.dur.2⟩, ⟨b.range.1, hf⟩, h.flight, h.arrive, h.picture,
    ⟨flux_min h, flux_max h⟩, ?_, ?_⟩
  · pay [h.dur.1, b.facts]
  · intro W c x hw hc hx
    have hd' : Site r.aperture 0 := by unfold Site; pay [b.range.1]
    have hi := gap h (b.smear_sensor hw.smooth hc hx) (b.smear_sensor hw.smooth hd' hx)
      (b.smear_mean hw hc hd' hx)
    exact hi
  · intro P W w c x hw hc hx
    rw [light, ← intervalIntegral.integral_smul_const]
    refine gap h (f := fun F t => beam p P W c F t x)
      (g := fun F t => intensity p F t • far p.N P W x)
      (b.beam_sensor P hw.smooth hc hx) ?_ (b.beam_mean hw hc hx)
    exact ⟨fun F => (b.intensity_sensor.continuous F).smul continuous_const,
      fun he => by rw [b.intensity_sensor.local_eq he]⟩

end Batch
end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
