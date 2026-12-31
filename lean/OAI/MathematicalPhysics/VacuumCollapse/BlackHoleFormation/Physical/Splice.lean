module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Splice.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.StampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Window
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SpeedJet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SkyBasics
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Reflection
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Regular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# The far-end splice

Proof of `Splice.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
section
namespace Physical.Splice
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology Kerr Pulse.Handoff
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-!
## Wing clock algebra

Take the covectors `T = dt/c,` `X = ± c dx` in a far chart
with zoom factor `c`. Because the cometric after zooming is near
the sky model, they satisfy one-sided bounds: small TT, large
positive TX and `XX ≤ 1.2 θ` with `θ = c*x`. The latter, which costs
a speed estimate *relative* to the distance from null infinity,
gives strict temporality of the degenerate clocks up to arbitrarily
small θ (positive). The relevant family `W a = a T - X` is negative
for `0.75 θ ≤ a ≤ 4`.
-/

section

def dt : V 4 := Pi.single 0 1
def T (c : ℝ) := c⁻¹ • dt
def X (z : V 4) (s c : ℝ) := c • s • covX z
def W (z : V 4) (s c a : ℝ) := a • T c - X z s c
def topW (z : V 4) (c : ℝ) := W z 1 c (1 + 2 * (c * x z))

structure Margin (m : Mat 4 4) (t x : V 4) (θ : ℝ) : Prop where
  tt : bil m⁻¹ t t ≤ 0.01
  tx : 0.99 ≤ bil m⁻¹ t x
  xx : bil m⁻¹ x x ≤ 1.2 * θ

structure Wing (m : Mat 4 4) (z : V 4) (s c : ℝ) : Prop
    extends Margin m (T c) (X z s c) (c * x z) where
  sig : Lorentz m
  large : 1 ≤ c
  range : c * x z ∈ Icc 0 1.1

variable {z : V 4} {s c A a b : ℝ} {m : Mat 4 4}

lemma dt_dot (v : V 4) : dt ⬝ᵥ v = v 0 := by simp [dt]

lemma W_dot (v : V 4) :
    W z s c a ⬝ᵥ v = a * (c⁻¹ * v 0) - c * (s * fderiv ℝ x z v) := by
  simp only [W, X, T, sub_dotProduct, smul_dotProduct, smul_eq_mul, dt_dot, covX_dot]

lemma temporal_bil {d : Cone 4} (hd : d.Good) {p q}
    (hq : d.temporal q) (hp : bil d.g⁻¹ p p < 0) (hpq : bil d.g⁻¹ p q < 0) : d.temporal p := by
  refine (hd.temporal_or_neg hp).resolve_right fun h => ?_
  have hn := hd.temporal_bil h hq
  rw [bil_neg_left] at hn
  exact not_lt_of_ge (neg_nonneg.mpr hpq.le) hn

lemma temporal_dot {d : Cone 4} (hd : d.Good) {p v}
    (hv : d.causal v) (hp : bil d.g⁻¹ p p < 0) (hpv : 0 < p ⬝ᵥ v) : d.temporal p := by
  refine (hd.temporal_or_neg hp).resolve_right fun h => ?_
  have hn := h.mono _ hv
  rw [neg_dotProduct] at hn
  exact hpv.not_ge (neg_nonneg.mp hn)

namespace Wing

section
variable (w : Wing m z s c)
include w

lemma pos : 0 < c := one_pos.trans_le w.large

lemma tube : x z < 2 := by
  by_contra! hn
  have := mul_le_mul w.large hn (by norm_num) w.pos.le
  linarith only [this, w.range.2]

private lemma small (ha : a ∈ Ioc 0 4) :
    bil m⁻¹ (T c) (W z s c a) ≤ -0.95 := by
  rw [W, bil_sub_right, bil_smul_right]
  have := mul_le_mul_of_nonneg_left w.tt ha.1.le
  linarith only [this, ha.2, w.tx]

def coeff (z : V 4) (c : ℝ) : Set ℝ := Ioc 0 4 ∩ Ici (0.75 * (c * x z))

lemma pair (ha : a ∈ coeff z c) (hb : b ∈ coeff z c) :
    bil m⁻¹ (W z s c a) (W z s c b) < 0 := by
  rw [W, bil_sub_left, bil_smul_left]
  have h : bil m⁻¹ (X z s c) (W z s c b) ≥ 0.99 * b - 1.2 * (c * x z) := by
    rw [W, bil_sub_right, bil_smul_right, bil_comm w.sig.inv.isSymm _ (T c), mul_comm 0.99]
    exact sub_le_sub (mul_le_mul_of_nonneg_left w.tx hb.1.1.le) w.xx
  linarith only [mul_le_mul_of_nonneg_left (w.small hb.1) ha.1.1.le, h, ha.1.1, hb.1.1,
    mem_Ici.mp ha.2, mem_Ici.mp hb.2]

private lemma top_mem : (1 + 2 * (c * x z)) ∈ coeff z c := by
  constructor
  · constructor <;> linarith only [w.range.1, w.range.2]
  · exact mem_Ici.mpr (by linarith only [w.range.1])

private lemma split_mem (hz : 0 < x z) : c * x z ∈ coeff z c :=
  ⟨⟨mul_pos w.pos hz, w.range.2.trans (by norm_num)⟩,
    mem_Ici.mpr (by linarith only [w.range.1])⟩

private lemma phi_mem (hz : 0 < x z) : 0.75 * (c * x z) ∈ coeff z c :=
  ⟨⟨mul_pos (by norm_num) (mul_pos w.pos hz), by linarith only [w.range.2]⟩, mem_Ici.mpr le_rfl⟩

end

lemma top_neg (w : Wing m z 1 c) : bil m⁻¹ (topW z c) (topW z c) < 0 :=
  w.pair w.top_mem w.top_mem

lemma dt_neg (w : Wing m z 1 c) : bil m⁻¹ dt (topW z c) < 0 := by
  have h := w.small w.top_mem.1
  rw [T, bil_smul_left] at h
  exact lt_of_not_ge fun hn => (h.trans_lt (show _ < 0 by norm_num)).not_ge
    (mul_nonneg (inv_nonneg.mpr w.pos.le) hn)

end Wing

variable {g : Lor (flat 4)}

def F (A : ℝ) (z : V 4) := 4*A - z 0
def P (A : ℝ) (z : V 4) := z 0 - 4*A

private lemma temporalAt {f : V 4 → ℝ} (hc : ContDiffAt ℝ 1 f z)
    {p} (hp : (g.cone z).temporal p)
    (hd : ∀ v, fderiv ℝ f z v = p ⬝ᵥ v) :
    g.TemporalAt f z := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hc, fun v hv hn => ?_⟩
  rw [jac_mulVec_line, mderiv_flat, hd]
  exact hp _ hv hn

private def tL : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private lemma t_cd : ContDiffAt ℝ 1 (fun z : V 4 => z 0) z :=
  tL.contDiff.contDiffAt

lemma F_cd : ContDiffAt ℝ 1 (F A) z := contDiffAt_const.sub t_cd
lemma P_cd : ContDiffAt ℝ 1 (P A) z := t_cd.sub contDiffAt_const

private lemma F_hd : HasFDerivAt (F A) (-tL) z := tL.hasFDerivAt.const_sub _
private lemma P_hd : HasFDerivAt (P A) tL z := tL.hasFDerivAt.sub_const _

lemma topW_dot (hc : c ≠ 0) (v : V 4) :
    c * (topW z c ⬝ᵥ v) =
      (1 + 2 * (c * x z)) * v 0 - c ^ 2 * fderiv ℝ x z v := by
  rw [topW, W_dot]
  field_simp

lemma Wing.tau (w : Wing (g.mat z) z 1 (F A z))
    (ht : (g.cone z).temporal (topW z (F A z))) :
    g.TemporalAt (tauF A) z := by
  change g.TemporalAt ((⇑tL) - (fun y => F A y ^ 2) * x) z
  exact temporalAt (t_cd.sub ((F_cd.pow 2).mul (contDiffAt_x w.tube))) (ht.smul w.pos)
    fun v => by
      rw [smul_dotProduct, smul_eq_mul, topW_dot w.pos.ne',
        (tL.hasFDerivAt.sub ((F_hd.pow 2).mul (differentiableAt_x w.tube).hasFDerivAt)).fderiv]
      simp [tL]
      ring

lemma Wing.reverseClock (w : Wing (g.mat z) z 1 (F A z)) (hz : 0 < x z)
    (hg : (g.cone z).Good) (ht : (g.cone z).temporal (topW z (F A z))) :
    g.reverse.TemporalAt (phiF A) z := by
  have h := w.phi_mem hz
  have hp := temporal_bil hg ht (w.pair h h) (w.pair h w.top_mem)
  have hv : (g.reverse.cone z).temporal (-(W z 1 (F A z) (0.75 * (F A z * x z)))) :=
    (Cone.reverse_temporal ..).mpr (by rw [neg_neg]; exact hp)
  have hw := w.pos
  change g.reverse.TemporalAt ((fun y => x y ^ 4) * (fun y => F A y ^ 3)) z
  refine temporalAt (((contDiffAt_x w.tube).pow 4).mul (F_cd.pow 3))
    (hv.smul (show 0 < 4 * x z ^ 3 * F A z ^ 2 by positivity)) (fun v => ?_)
  rw [smul_dotProduct, smul_eq_mul, neg_dotProduct, W_dot,
    (((differentiableAt_x w.tube).hasFDerivAt.pow 4).mul (F_hd.pow 3)).fderiv]
  simp [tL]
  field_simp
  ring

lemma Wing.pastClocks (w : Wing (g.mat z) z (-1) (P A z)) (hz : 0 < x z)
    (hg : (g.cone z).Good) {u} (hu : g.causal z u)
    (h0 : u 0 = 0) (hd : fderiv ℝ x z u = 1) :
    g.TemporalAt (split A) z ∧ g.TemporalAt (phiP A) z := by
  have hw := w.pos
  have h {a} (ha : a ∈ coeff z (P A z)) :
      (g.cone z).temporal (W z (-1) (P A z) a) :=
    temporal_dot hg hu (w.pair ha ha) (by rw [W_dot, h0, hd]; simpa using hw)
  constructor
  · change g.TemporalAt (P A * x) z
    refine temporalAt (P_cd.mul (contDiffAt_x w.tube)) (h (w.split_mem hz)) (fun v => ?_)
    rw [W_dot, (P_hd.mul (differentiableAt_x w.tube).hasFDerivAt).fderiv]
    simp [tL]
    field_simp
    exact add_comm ..
  · change g.TemporalAt ((fun y => x y ^ 4) * (fun y => P A y ^ 3)) z
    refine temporalAt (((contDiffAt_x w.tube).pow 4).mul (P_cd.pow 3))
      ((h (w.phi_mem hz)).smul (show 0 < 4 * x z ^ 3 * P A z ^ 2 by positivity)) (fun v => ?_)
    rw [smul_dotProduct, smul_eq_mul, W_dot,
      (((differentiableAt_x w.tube).hasFDerivAt.pow 4).mul (P_hd.pow 3)).fderiv]
    simp [tL]
    field_simp
    ring

lemma topW_cont (hz : x z < 2) (hc : F A z ≠ 0) :
    ContinuousAt (fun y => topW y (F A y)) z := by
  have h := (F_cd (z := z) (A := A)).continuousAt
  exact ((continuousAt_const.add
    (continuousAt_const.mul (h.mul continuous_x.continuousAt))).smul
      ((h.inv₀ hc).smul continuousAt_const)).sub
      (h.smul ((continuousAt_const (y := (1:ℝ))).smul (contDiffAt_covX (k := 1) hz).continuousAt))

lemma wing_limit {M : V 4 → Mat 4 4} {l : Filter (V 4)} [l.NeBot] (hl : l ≤ 𝓝 z)
    (hz : x z < 2) (hm : ContinuousAt M z) (hs : Lorentz (M z))
    (hw : ∀ᶠ y in l, Wing (M y) y 1 (F A y)) :
    Wing (M z) z 1 (F A z) := by
  have hf := (F_cd (z := z) (A := A)).continuousAt.tendsto.mono_left hl
  have hp := le_of_tendsto_of_tendsto tendsto_const_nhds hf (hw.mono fun _ h => h.large)
  have hx : Tendsto (fun y => X y 1 (F A y)) l (𝓝 (X z 1 (F A z))) := hf.smul
    (tendsto_const_nhds.smul ((contDiffAt_covX (k := 1) hz).continuousAt.tendsto.mono_left hl))
  have ht : Tendsto (fun y => T (F A y)) l (𝓝 (T (F A z))) :=
    (hf.inv₀ (one_pos.trans_le hp).ne').smul tendsto_const_nhds
  have hn := hf.mul ((continuous_x.tendsto z).mono_left hl)
  have hi := (hm.tendsto.mono_left hl).matrix_inv hs.det_ne
  exact {
    large := hp
    sig := hs
    range := isClosed_Icc.mem_of_tendsto hn (hw.mono fun _ h => h.range)
    tt := le_of_tendsto_of_tendsto (hi.bil ht ht) tendsto_const_nhds (hw.mono fun _ h => h.tt)
    tx := le_of_tendsto_of_tendsto tendsto_const_nhds (hi.bil ht hx) (hw.mono fun _ h => h.tx)
    xx := le_of_tendsto_of_tendsto (hi.bil hx hx) (tendsto_const_nhds.mul hn)
      (hw.mono fun _ h => h.xx) }

/-! We will orient by timelike covectors on the F wing, and by
a null vector (incoming depth) on the P wing. -/

lemma eq_ofTime {d : Cone 4} (hd : d.Good) {v} (hv : d.causal v) (hn : v ≠ 0) :
    d = Cone.ofTime d.g v :=
  Cone.eq rfl fun _ => hd.time_iff_of_causal hv hn

lemma orient (hs : Lorentz m) {v} (hv : bil m v v ≤ 0) (hn : v ≠ 0) :
    (Cone.ofTime m v).Good ∧ (Cone.ofTime m v).causal v := by
  obtain ⟨u, hu⟩ := hs.exists_neg
  have hg := hs.good_ofTime hu
  have aux (d : Cone 4) (hm : d.g = m) (hd : d.Good) (h : d.causal v) :
      (Cone.ofTime m v).Good ∧ (Cone.ofTime m v).causal v := by
    rw [← hm, ← eq_ofTime hd h hn]
    exact ⟨hd, h⟩
  rcases hg.causal_or_neg hv with h|h
  · exact aux _ rfl hg h
  · exact aux _ rfl hg.reverse ((Cone.reverse_causal ..).mpr h)

lemma continuousAt_ofTime {M : V 4 → Mat 4 4} {v : V 4 → V 4} (hm : ContinuousAt M z)
    (hv : ContinuousAt v z) (hg : ∀ᶠ y in 𝓝 z, (Cone.ofTime (M y) (v y)).Good) :
    ContinuousAt (fun y => Cone.ofTime (M y) (v y)) z := by
  have hz := hg.self_of_nhds
  obtain ⟨u, hu⟩ := hz.exists_time
  exact (hz.tendsto_iff hu).mpr ⟨hm, hg,
    ((hm.bil continuousAt_const continuousAt_const).eventually_lt continuousAt_const hu.1).and
    ((hm.bil hv continuousAt_const).eventually_lt continuousAt_const hu.2)⟩

end

/-!
## Zooming a far point

This reduces the wing estimates to one fixed window, via vacuum and
curvature covariance. In either F or P chart we need to push along
vacuum information *before* we have confirmed the signature; use a
conditional package, also recording a lower bound on |K| (the zoom
normalization increases curvature magnitudes).
-/

section

open SmoothBranching.Coord

abbrev MetricField := V 4 → Mat 4 4

structure WeakPoint (b : ℝ) (g : MetricField) (z : V 4) : Prop where
  tube : x z ∈ Ioo 0 2
  cd : ContDiffAt ℝ 2 g z
  symm : ∀ᶠ y in 𝓝 z, (g y).IsSymm
  vacuum : Lorentz (g z) → ricci (Kerr.physical g) z = 0 ∧ b ≤ |K (Kerr.physical g) z|

variable {b s A c : ℝ} {g h : MetricField} {z : V 4}

lemma WeakPoint.metric (p : WeakPoint b g z) (hl : Lorentz (g z)) :
    IsMetricAt 2 g z :=
  ⟨p.cd, p.symm, hl.det_ne⟩

lemma WeakPoint.phys (p : WeakPoint b g z) (hl : Lorentz (g z)) :
    IsMetricAt 2 (Kerr.physical g) z := by
  have hn := pow_ne_zero 2 p.tube.1.ne'
  refine ⟨(((contDiffAt_x p.tube.2).pow 2).inv hn).smul p.cd,
    p.symm.mono (fun _ h => h.smul _), ?_⟩
  rw [Kerr.physical, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn)) hl.det_ne

lemma K_congr (he : g =ᶠ[𝓝 z] h) : K g z = K h z := by
  rw [K, K, riemann_congr he, he.eq_of_nhds]

lemma WeakPoint.change [CurvatureAPI] [KBoundAPI] {f : V 4 → V 4} (p : WeakPoint b g (f z))
    (hf : ContDiffAt ℝ 3 f z) (hc : 1 ≤ c)
    (hz : x z ∈ Ioo 0 2) (he : ∀ᶠ y in 𝓝 z, x (f y) = c⁻¹ * x y) :
    WeakPoint b (pullback f g) z where
  tube := hz
  cd := contDiffAt_pullback p.cd hf
  symm := (hf.continuousAt.eventually p.symm).mono fun _ h => h.pull _
  vacuum hl := by
    obtain ⟨hs, hd⟩ := lorentz_pull_iff.mp hl
    obtain ⟨hv, hk⟩ := p.vacuum hs
    have hm := p.phys hs
    have hn := pow_ne_zero 2 (one_pos.trans_le hc).ne'
    have heq : Kerr.physical (pullback f g) =ᶠ[𝓝 z]
        (c^2)⁻¹ • pullback f (Kerr.physical g) := by
      filter_upwards [he] with y hy
      rw [Kerr.physical, pullback, Pi.smul_apply, pullback, Kerr.physical, smul_pull, hy,
        smul_smul, mul_pow, mul_inv, inv_pow, inv_inv, inv_mul_cancel_left₀ hn]
    rw [ricci_congr heq, ricci_smul (inv_ne_zero hn), hm.ricci_pullback hf hd, pullback, hv,
      K_congr heq, K_smul _ _ (inv_ne_zero hn), K_pullback hm hf hd, inv_inv, abs_mul]
    exact ⟨by simp [pull],
      hk.trans (le_mul_of_one_le_left (abs_nonneg _)
        ((one_le_pow₀ (one_le_pow₀ hc)).trans (le_abs_self _)))⟩

/-- Fixed-window criterion, no coordinates here being changed.
Use separately for each sign. -/
def UnitWing (s δ K : ℝ) : Prop :=
  ∀ ⦃g : MetricField⦄ ⦃z b k⦄, WeakPoint b g z →
    x z ≤ 1.1 → ‖z‖ ≤ 10 →
    bnorm2 k 0.5 (g - sky s) z ≤ δ →
    Lorentz (g z) ∧ Margin (g z) dt (s • covX z) (x z) ∧ b ≤ K

private lemma transpose_eq {A : Mat 4 4} {p q : V 4}
    (h : ∀ v, p ⬝ᵥ A *ᵥ v = q ⬝ᵥ v) : Aᵀ *ᵥ p = q := by
  have h' (v : V 4) : v ⬝ᵥ Aᵀ *ᵥ p = v ⬝ᵥ q := by
    rw [dot_transpose_mulVec, dotProduct_comm, h, dotProduct_comm]
  funext i
  simpa using h' (Pi.single i 1)

lemma UnitWing.zoomPoint [CurvatureAPI] [KBoundAPI] {δ B} {k : ℕ}
    (u : UnitWing s δ B)
    (p : WeakPoint b g z) (hc : 1 ≤ c) (w : Window A c z) (hx : c * x z ≤ 1.1)
    (he : skyErr k s c g z ≤ δ) :
    Wing (g z) z s c ∧ b ≤ B := by
  let y := zoom c⁻¹ z
  have hy : x y ≤ 1.1 := w.scale.trans_le hx
  have hy' : x y < 2 := hy.trans_lt (by norm_num)
  have hn := one_pos.trans_le hc
  have hsmall : c⁻¹ * x y < 2 := by rw [w.scale, inv_mul_cancel_left₀ hn.ne']; exact p.tube.2
  have hz : WeakPoint b g (zoom c y) := by rwa [w.inv]
  have hscale : x ∘ zoom c =ᶠ[𝓝 y] fun v => c⁻¹ * x v := by
    have h := continuous_x.continuousAt (x := y)
    filter_upwards [h.eventually_lt continuousAt_const hy',
      (continuousAt_const.mul h).eventually_lt continuousAt_const hsmall] with v h₁ h₂
    exact x_zoom h₁ h₂
  obtain ⟨hl, hm, hb⟩ := u (hz.change (contDiffAt_zoom c hy') hc ⟨w.zoomed.1, hy'⟩ hscale)
    hy w.bound he
  rw [pullback, w.inv] at hl hm
  obtain ⟨hs, hd⟩ := lorentz_pull_iff.mp hl
  refine ⟨⟨?_, hs, hc, (w.scale ▸ show x y ∈ Icc 0 1.1 from ⟨w.zoomed.1.le, hy⟩)⟩, hb⟩
  have ht : (jacmat (zoom c) y)ᵀ *ᵥ T c = dt := by
    refine transpose_eq (fun v => ?_)
    rw [T, smul_dotProduct, smul_eq_mul, dt_dot, dt_dot, jacmat_mulVec,
      fderiv_zoom hy' hsmall]
    exact inv_mul_cancel_left₀ hn.ne' _
  have hx' : (jacmat (zoom c) y)ᵀ *ᵥ X z s c = s • covX y := by
    refine transpose_eq (fun v => ?_)
    have da := (differentiableAt_x hz.tube.2).hasFDerivAt.comp y
      ((contDiffAt_zoom c hy').differentiableAt one_ne_zero).hasFDerivAt
    have db := (differentiableAt_x hy').hasFDerivAt.const_mul c⁻¹
    have d := da.unique (db.congr_of_eventuallyEq hscale)
    rw [w.inv] at d
    simp only [X, jacmat_mulVec, smul_dotProduct, smul_eq_mul, covX_dot]
    rw [← ContinuousLinearMap.comp_apply, d]
    change c * (s * (c⁻¹ * fderiv ℝ x y v)) = _
    rw [mul_left_comm, mul_inv_cancel_left₀ hn.ne']
  obtain ⟨htt, htx, hxx⟩ := hm
  rw [← ht, bil_inv_pull _ hd] at htt
  rw [← ht, ← hx', bil_inv_pull _ hd] at htx
  rw [← hx', bil_inv_pull _ hd, w.scale] at hxx
  exact ⟨htt, htx, hxx⟩

end

/-!
## Estimates in the fixed dilation window

From a weighted norm estimate on the perturbation, recover
signature, the relative speed estimate and an absolute physical
curvature bound. This step needs only *pointwise* bounds (but also
uses physical vacuum to close the estimate at null infinity).
-/

section

open SmoothBranching.Coord

variable {s b : ℝ} {z : V 4}

private lemma continuousAt_dd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (h : ContDiffAt ℝ 2 f z) :
    ContinuousAt (fderiv ℝ (fderiv ℝ f)) z :=
  (h.fderiv_right (m := 1) (by decide)).continuousAt_fderiv (by decide)

private lemma continuousAt_jet {g : MetricField} (hg : ContDiffAt ℝ 2 g z)
    (hz : x z < 2) : ContinuousAt (SpeedJet.jet g x) z := by
  have hx := contDiffAt_x (k := 2) hz
  exact ((hg.continuousAt.prodMk (hg.continuousAt_fderiv (by decide))).prodMk
    (hx.continuousAt.smul (continuousAt_dd hg))).prodMk
    ((hx.continuousAt.prodMk (hx.continuousAt_fderiv (by decide))).prodMk (continuousAt_dd hx))

private lemma jet_dist {k : ℕ} {δ : ℝ} {g h : MetricField}
    (hg : ContDiffAt ℝ 2 g z) (hh : ContDiffAt ℝ 2 h z)
    (hz : x z ∈ Ioo 0 2) (he : bnorm2 k 0.5 (g - h) z ≤ δ) :
    dist (SpeedJet.jet g x z) (SpeedJet.jet h x z) ≤ 2*δ := by
  have d : fderiv ℝ (g - h) =ᶠ[𝓝 z] fderiv ℝ g - fderiv ℝ h := by
    filter_upwards [hg.eventually (by decide), hh.eventually (by decide)] with _ a b
    exact fderiv_sub (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
  have hn := (bnorm2_nonneg ..).trans he
  have he' := he.trans (show δ ≤ 2*δ by linarith only [hn])
  simp only [SpeedJet.jet, Prod.dist_eq, dist_self, max_le_iff]
  simp only [dist_eq_norm_sub]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by positivity⟩
  · exact (norm_le_bnorm ..).trans (bnorm_le_bnorm2.trans he')
  · rw [← Pi.sub_apply, ← d.eq_of_nhds]
    exact (norm_le_bnorm ..).trans (bnorm_fderiv_le_bnorm2.trans he')
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hz.1.le,
    ← fderiv_sub ((hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
      ((hh.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)), ← d.fderiv_eq]
  have hs : x z ≤ 2 * x z ^ (0.5 : ℝ) := by
    rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hz.1.le, Real.sqrt_nonneg (x z), hz.2]
  refine (mul_le_mul hs (norm_le_bnorm k _ _) (norm_nonneg _) (hz.1.le.trans hs)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (last_le_bnorm2.trans he) (by norm_num)

private lemma speed_eq [ConformalAPI] {g : MetricField} (p : WeakPoint b g z)
    (hl : Lorentz (g z)) :
    SpeedJet.speed (SpeedJet.jet g x z) = bil (g z)⁻¹ (covX z) (covX z) / x z := by
  have he : ∀ᶠ y in 𝓝 z, g y = x y ^ 2 • Kerr.physical g y := by
    filter_upwards [continuous_x.continuousAt.eventually_ne p.tube.1.ne'] with y hy
    rw [Kerr.physical, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hy), one_smul]
  rw [SpeedJet.speed_jet (p.metric hl) (p.phys hl) (contDiffAt_x p.tube.2)
    p.tube.1.ne' he (p.vacuum hl).1, bil, covX_dot]
  rfl

private def cost (p : SpeedJet.Data) : ℝ :=
  let m := p.1.1.1
  let r := p.2.1.1
  max (max ‖m‖ ‖m⁻¹‖) <| max (max (r * ‖p.1.1.2‖) (r * ‖p.1.2‖)) <|
    max ‖p.2.1.2‖ (r * ‖p.2.2‖)

private lemma cost_cont {p : SpeedJet.Data} (hd : p.1.1.1.det ≠ 0) :
    ContinuousAt cost p := by
  have h := continuousAt_id (x := p)
  have hr := h.snd.fst.fst
  exact (h.fst.fst.fst.norm.max (h.fst.fst.fst.matrix_inv hd).norm).max
    (((hr.mul h.fst.fst.snd.norm).max (hr.mul h.fst.snd.norm)).max
      (h.snd.fst.snd.norm.max (hr.mul h.snd.snd.norm)))

private lemma bound_of_cost [KBoundAPI] (M : ℝ) :
    ∃ C : ℝ, ∀ ⦃z b g⦄, WeakPoint b g z → Lorentz (g z) →
      cost (SpeedJet.jet g x z) ≤ M → b ≤ C := by
  obtain ⟨C, h⟩ := K_bound M
  refine ⟨C, fun z b g p l e => (p.vacuum l).2.trans ?_⟩
  simp only [cost, SpeedJet.jet, max_le_iff, norm_smul, Real.norm_of_nonneg p.tube.1.le,
    ← mul_assoc, ← sq] at e
  exact h (p.metric l) (contDiffAt_x p.tube.2) p.tube.1 e.1.1 e.1.2
    e.2.1.1 e.2.1.2 e.2.2.1 e.2.2.2

private lemma wing_seq [ConformalAPI] [KBoundAPI] (hs : s * s = 1)
    (hz : x z ∈ Icc 0 1.1)
    {g : ℕ → MetricField} {y : ℕ → V 4} {b δ : ℕ → ℝ} {k : ℕ → ℕ}
    (hy : Tendsto y atTop (𝓝 z)) (hd : Tendsto δ atTop (𝓝 0))
    (p : ∀ i, WeakPoint (b i) (g i) (y i))
    (e : ∀ i, bnorm2 (k i) 0.5 (g i - sky s) (y i) ≤ δ i) :
    ∃ K : ℝ, ∀ᶠ i in atTop, Lorentz (g i (y i)) ∧
      Margin (g i (y i)) dt (s • covX (y i)) (x (y i)) ∧ b i ≤ K := by
  have hn := hz.2.trans_lt (show (1.1:ℝ) < 2 by norm_num)
  have hs' : s^2 = 1 := by rwa [sq]
  have sk := (metric_sky hs' hn).of_le (show 2 ≤ ∞ by decide)
  have sk_tt : bil (sky s z)⁻¹ dt dt = 0 := by
    rw [bil, dt, sky_raise_dt hs' hn, single_one_dotProduct, dpolar_time]
  have sk_tx : bil (sky s z)⁻¹ dt (covX z) = s := by
    rw [bil, dt_dot, sky_raise_dx hs' hn, dpolar_time]
  have sk_xx : bil (sky s z)⁻¹ (covX z) (covX z) = (x z)^2 := by
    rw [bil, sky_raise_dx hs' hn, covX_dot, fderiv_x_dpolar hn (dotProduct_zero _)]
  have hj : Tendsto (fun i => SpeedJet.jet (g i) x (y i)) atTop
      (𝓝 (SpeedJet.jet (sky s) x z)) := by
    refine ((continuousAt_jet sk.contDiffAt hn).tendsto.comp hy).congr_dist ?_
    refine squeeze_zero (g := fun i => 2 * δ i) (fun _ => dist_nonneg) (fun i => ?_) ?_
    · rw [dist_comm]
      exact jet_dist (p i).cd ((contDiffAt_sky s (p i).tube.2).of_le (by decide)) (p i).tube (e i)
    · simpa only [mul_zero] using hd.const_mul 2
  have hm : Tendsto (fun i => g i (y i)) atTop (𝓝 (sky s z)) :=
    hj.fst_nhds.fst_nhds.fst_nhds
  have hi := hm.matrix_inv sk.det_ne
  have hl := hm.eventually_lorentz (lorentz_sky hs' hn)
    (Eventually.of_forall fun i => (p i).symm.self_of_nhds)
  have ht := tendsto_const_nhds (x := dt) (f := (atTop : Filter ℕ))
  have hx := (contDiffAt_covX (k := 1) hn).continuousAt.tendsto.comp hy
  have tt := hi.bil ht ht
  have tx := hi.bil ht (tendsto_const_nhds (x := s) |>.smul hx)
  rw [sk_tt] at tt
  rw [bil_smul_right, sk_tx, hs] at tx
  have xx : Tendsto (fun i => bil (g i (y i))⁻¹ (covX (y i)) (covX (y i)) / x (y i)) atTop
      (𝓝 (x z)) := by
    by_cases he : x z = 0
    · have h := (SpeedJet.cd_speed (p := SpeedJet.jet (sky s) x z) sk.det_ne).continuousAt
      have h' := h.tendsto.comp hj
      rw [SpeedJet.speed_jet_zero sk (contDiffAt_x hn) he (hessian_sky hs' he)] at h'
      rw [he]
      exact h'.congr' (hl.mono fun i l => speed_eq (p i) l)
    · have h := (hi.bil hx hx).div ((continuous_x.tendsto z).comp hy) he
      rw [sk_xx, sq, mul_div_cancel_right₀ _ he] at h
      exact h
  let M := cost (SpeedJet.jet (sky s) x z)
  have hc := (cost_cont (p := SpeedJet.jet (sky s) x z) sk.det_ne).tendsto.comp hj
  obtain ⟨K, hK⟩ := bound_of_cost (M + 1)
  use K
  filter_upwards [hl, hc.eventually (gt_mem_nhds (lt_add_one M)),
    tt.eventually (gt_mem_nhds (show (0:ℝ) < 0.01 by norm_num)),
    tx.eventually (lt_mem_nhds (show (0.99:ℝ) < 1 by norm_num)),
    xx.eventually (gt_mem_nhds (show x z < 1.2 from hz.2.trans_lt (by norm_num)))]
    with i l c h₁ h₂ h₃
  refine ⟨l, ⟨le_of_lt h₁, le_of_lt h₂, ?_⟩, hK (p i) l (le_of_lt c)⟩
  rw [bil_smul_left, bil_smul_right, ← mul_assoc, hs, one_mul]
  exact (div_le_iff₀ (p i).tube.1).mp (le_of_lt h₃)

lemma exists_unit [ConformalAPI] [KBoundAPI] (hs : s * s = 1) :
    ∃ δ > 0, ∃ K, UnitWing s δ K := by
  by_contra! h
  let δ (i : ℕ) := 1 / (i + 1 : ℝ)
  have bad (i : ℕ) := h (δ i) (by unfold δ; positivity) (i:ℝ)
  simp only [UnitWing, not_forall] at bad
  choose g y b k p hx hb he hno using bad
  have hc : IsCompact (Metric.closedBall (0 : V 4) 10 ∩ x ⁻¹' (Icc 0 1.1)) :=
    (isCompact_closedBall ..).inter_right (isClosed_Icc.preimage continuous_x)
  obtain ⟨z, hz, r, hr, hy⟩ := hc.tendsto_subseq (x := y) fun i =>
    ⟨mem_closedBall_zero_iff.mpr (hb i), ⟨(p i).tube.1.le, hx i⟩⟩
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K, hK⟩ := wing_seq hs hz.2 hy (hd.comp hr.tendsto_atTop)
    (fun i => p (r i)) (fun i => he (r i))
  obtain ⟨i, ⟨l,m,e⟩, hi⟩ := (hK.and ((tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop)
    (eventually_ge_atTop K))).exists
  exact hno (r i) ⟨l,m,e.trans hi⟩

end

/-!
## Unzoomed estimates and coverage

The `Window` hypotheses for dilation estimates hold in either wing:
the P tail on the lower side of the seam, and the F tail including
the seam and a margin below it. Use D=4A. The estimates give signature
and physical K bounds in both wings, and a cone margin for Wing clocks.

`Wings` will be applied to an extension of the metric and later used
for orientation.
-/

section

open Pulse

abbrev cut : ℝ := 0.0001

/-- Seam function, in F coordinates. -/
def seam (A : ℝ) (z : V 4) := p A z * x z

lemma seam_cont {A : ℝ} {z : V 4} (hz : 0 < x z) : ContinuousAt (seam A) z :=
  ((adv_cont hz).sub continuousAt_const).mul continuous_x.continuousAt

structure PastAt (A : ℝ) (m : Mat 4 4) (z : V 4) : Prop where
  affine (u) : bil m (AP.depthVec z) u = -u 0
  tail : 5.2*A < z 0 → Wing m z (-1) (P A z)

structure Wings (K A : ℝ) (a : V 3) (m : MetricField) : Prop where
  size : GoodSize A
  vacuum : VacuumOn 40 (zone cut) m
  signature (z) : z ∈ zone cut → Lorentz (m z)
  bound (z) : z ∈ zone cut → 5.2*A < advanced z → |Coord.K (Kerr.physical m) z| ≤ K
  future (z) : z ∈ zone cut → 0.99 ≤ seam A z → Wing (m z) z 1 (F A z)
  past (z) : z ∈ zone cut → seam A z ≤ 1 →
    PastAt A (back a m (radial a z)) (radial a z)

variable {K A : ℝ} {a : V 3} {m g : MetricField} {z : V 4}

lemma zone_tube (hz : z ∈ zone cut) : x z ∈ Ioo 0 2 :=
  ⟨hz.2.1.1, hz.2.1.2.trans (by norm_num)⟩

lemma physical_congr (h : m =ᶠ[𝓝 z] g) :
    Kerr.physical m =ᶠ[𝓝 z] Kerr.physical g :=
  h.mono fun _ e => by rw [Kerr.physical, Kerr.physical, e]

lemma Wings.congr (h : Wings K A a g) (he : EqOn m g (zone cut)) : Wings K A a m := by
  have hv {z} (hz : z ∈ zone cut) : m =ᶠ[𝓝 z] g :=
    mem_of_superset (zone_mem_nhds hz) he
  exact {
    size := h.size
    vacuum := {
      smooth := fun z hz => (h.vacuum.smooth z hz).congr_of_eventuallyEq (hv hz)
      symm := fun z hz => by rw [he hz]; exact h.vacuum.symm z hz
      ricci := fun z hz => by
        rw [Coord.ricci_congr (physical_congr (hv hz))]
        exact h.vacuum.ricci z hz
    }
    signature := fun z hz => by rw [he hz]; exact h.signature z hz
    bound := fun z hz ha => by
      rw [K_congr (physical_congr (hv hz))]
      exact h.bound z hz ha
    future := fun z hz hs => by rw [he hz]; exact h.future z hz hs
    past := fun z hz hs => by
      have e : back a m (radial a z) = back a g (radial a z) := by
        rw [back, back, Coord.pullback, Coord.pullback, radInv_radial a (zone_tube hz).2, he hz]
      rw [e]
      exact h.past z hz hs
  }

private def ZoomOK (s A K : ℝ) : Prop :=
  ∀ ⦃c k b z g⦄, WeakPoint b g z → Window A c z → c * x z ≤ 1.1 →
    skyErr k s c g z ≤ c ^ (-0.125 : ℝ) →
    Wing (g z) z s c ∧ b ≤ K

private lemma eventually_zoom [ConformalAPI] [CurvatureAPI] [KBoundAPI] {s : ℝ}
    (hs : s * s = 1) : ∃ K : ℝ, ∀ᶠ A in atTop, ZoomOK s A K := by
  obtain ⟨δ, hδ, K, u⟩ := exists_unit hs
  obtain ⟨C, hC⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.125)).eventually (gt_mem_nhds hδ))
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with A hA h1
  intro c k b z g p w hx he
  exact u.zoomPoint p (h1.trans w.large.le) w hx
    (he.trans (le_of_lt (hC c (hA.trans w.large.le))))

private lemma center {c : ℝ} (h : 0 < c) : c ∈ Ioo (0.99*c) (1.01*c) :=
  ⟨by linarith only [h], by linarith only [h]⟩

private lemma mk_wings [CurvatureAPI] [KBoundAPI] {K₁ K₂} {k : ℕ}
    (u : ZoomOK 1 A K₁) (v : ZoomOK (-1) A K₂) (hA : GoodSize A)
    (hk : 40 ≤ k) (far : Far k A 0.02 a g) (base : Anchor A a g) :
    Wings (max K₁ K₂) A a g := by
  let b z := |Coord.K (Kerr.physical g) z|
  have hsub : zone cut ⊆ zone 0.02 :=
    fun _ hz => ⟨hz.1.trans (by norm_num [cut]), hz.2⟩
  have h40 : (40 : ℕ∞ω) ≤ k + 2 := by exact_mod_cast (hk.trans (Nat.le_add_right k 2))
  have hv : VacuumOn 40 (zone cut) g :=
    ⟨fun z hz => (far.vacuum.smooth z (hsub hz)).of_le h40,
      fun z hz => far.vacuum.symm z (hsub hz), fun z hz => far.vacuum.ricci z (hsub hz)⟩
  have hw (z) (hz : z ∈ zone cut) : WeakPoint (b z) g z :=
    ⟨zone_tube hz, (hv.smooth z hz).of_le (by decide),
      mem_of_superset (zone_mem_nhds hz) (fun _ => hv.symm _), fun _ => ⟨hv.ricci _ hz, le_rfl⟩⟩
  have fut (z) (hz : z ∈ zone cut) (hs : 0.99 ≤ seam A z) :
      Wing (g z) z 1 (F A z) ∧ b z ≤ K₁ := by
    have ht := (hsub hz).1
    have hz' := hA.future_of_split le_rfl ht hz.2.1.1 hs
    have hc := center ((mul_pos (by norm_num) hA.pos).trans (hA.q_lb ht))
    exact u (hw z hz) (hA.futureWindow le_rfl hz' hc)
      ((hA.split ht hz.2.1.1 hs).2.2.1.le.trans (by norm_num))
      (far.future.estimate z hz' _ hc)
  have pst (z) (hz : z ∈ zone cut) (hs : seam A z ≤ 1) :
      PastAt A (back a g (radial a z)) (radial a z) ∧ Lorentz (g z) ∧
        (5.2*A < advanced z → b z ≤ K₂) := by
    let y := radial a z
    have hz' := zone_tube hz
    have hyx := x_radial a hz'.2
    have hy : x y ∈ Ioo 0 2 := by rwa [hyx]
    have hinv : radInv a y = z := radInv_radial a hz'.2
    have ht : cTime y < cut := by
      change radInv a y 0 < cut
      rw [hinv]
      exact hz.1
    have hl : Lorentz (back a g y) → Lorentz (g z) :=
      fun h => by simpa only [hinv] using (lorentz_pull_iff.mp h).1
    by_cases h : 5.2*A < y 0
    swap
    · have ha := base y ⟨hz.2.2, (not_lt.mp h).trans_lt
        (mul_lt_mul_of_pos_right (by norm_num) hA.pos)⟩ (by rw [hyx]; exact hz.2.1) ht
      exact ⟨⟨ha.2, fun hn => (h hn).elim⟩, hl ha.1, fun hn => (h hn).elim⟩
    have hy' : y ∈ pastZone A 0.02 :=
      ⟨h, hy.1, by rw [hyx]; exact hs.trans_lt (by norm_num), ht.trans (by norm_num [cut])⟩
    have hc := center (show 0 < y 0 - 4*A by linarith only [h, hA.pos])
    have hp : WeakPoint (b z) (back a g) y := by
      have hz0 : WeakPoint (b z) g (radInv a y) := by rw [hinv]; exact hw z hz
      refine hz0.change ((contDiffAt_radInv a hy).of_le (by decide)) le_rfl hy ?_
      filter_upwards [continuous_x.continuousAt.eventually_lt continuousAt_const hy.2] with _ h'
      rw [x_radInv a h', inv_one, one_mul]
    obtain ⟨wing, bound⟩ := v hp (hA.pastWindow hy' hc)
      (hy'.2.2.1.le.trans (by norm_num)) (far.past y hy' _ hc)
    exact ⟨⟨far.affine y hy', fun _ => wing⟩, hl wing.sig, fun _ => bound⟩
  exact {
    size := hA
    vacuum := hv
    future := fun z hz hs => (fut z hz hs).1
    past := fun z hz hs => (pst z hz hs).1
    signature := fun z hz => by
      rcases le_total (seam A z) 1 with hs | hs
      · exact (pst z hz hs).2.1
      exact (fut z hz (le_trans (by norm_num) hs)).1.sig
    bound := fun z hz h => by
      rcases le_total (seam A z) 1 with hs | hs
      · exact le_max_of_le_right ((pst z hz hs).2.2 h)
      exact le_max_of_le_left (fut z hz (le_trans (by norm_num) hs)).2
  }

lemma eventually_wings [ConformalAPI] [CurvatureAPI] [KBoundAPI] :
    ∃ K, ∀ᶠ A in atTop, ∀ k a g, 40 ≤ k → Far k A 0.02 a g → Anchor A a g → Wings K A a g := by
  obtain ⟨K₁, h₁⟩ := eventually_zoom (s := 1) (by norm_num)
  obtain ⟨K₂, h₂⟩ := eventually_zoom (s := -1) (by norm_num)
  use max K₁ K₂
  filter_upwards [h₁, h₂, eventually_goodSize] with A u v ha
  exact fun _ _ _ => mk_wings u v ha

lemma near_face (hA : GoodSize A) (hz : x z = 0) :
    ∀ᶠ y in 𝓝 z, 0 < x y → y 0 < cut → y ∈ zone cut ∧ 1 < seam A y := by
  apply (eventually_nhdsWithin_iff (s := {y | 0 < x y})).mp
  filter_upwards [self_mem_nhdsWithin,
    (seam_tendsto A hz).eventually (lt_mem_nhds (show (1:ℝ) < 2 by norm_num))]
    with y hx hs ht
  have hc : cut ≤ 0.02 := by norm_num [cut]
  exact ⟨hA.sky_subset_zone hc (hA.future_of_split hc ht hx
    ((show (0.99:ℝ) ≤ 1 by norm_num).trans (le_of_lt hs))), hs⟩

lemma Wings.face (h : Wings K A a m)
    (hz : x z = 0) (ht : z 0 ≤ cut) (hc : ContinuousAt m z) (hl : Lorentz (m z)) :
    Wing (m z) z 1 (F A z) := by
  let f r := polar (z 0 - r) r (ang z)
  have hy := hz.trans_lt (show (0:ℝ) < 2 by norm_num)
  have he : f 0 = z := by unfold f; rw [sub_zero]; exact hz ▸ polar_repr z
  have hf : ContDiffAt ℝ 1 f 0 :=
    contDiffAt_polar (contDiffAt_const.sub contDiffAt_id) contDiffAt_id contDiffAt_const
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    simpa only [he] using hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine wing_limit (l := (𝓝[>] 0).map f) hlim hy hc hl ?_
  rw [eventually_map]
  filter_upwards [hlim.eventually (near_face h.size hz), Ioo_mem_nhdsGT (show (0:ℝ) < 2 by norm_num)] with r e hr
  have hx : x (f r) = r := x_polar _ hr.2 (rad_ang hy)
  obtain ⟨hy', hs⟩ := e (hx.symm ▸ hr.1) ((sub_lt_self _ hr.1).trans_le ht)
  exact h.future _ hy' (le_trans (by norm_num) hs.le)

end

/-!
## Choosing and comparing the orientations

In the P wing use the null incoming depth vector (transformed to F
coordinates), in the F wing the covector proportional to dτF. They
agree on an overlap, and moreover in a slice region both tests agree
with the slice test.
-/

section

open Pulse

def incomingVec (a : V 3) (z : V 4) :=
  fderiv ℝ (radInv a) (radial a z) (AP.depthVec (radial a z))

def topForm (A : ℝ) (z : V 4) := topW z (F A z)

def crown (A : ℝ) (m : MetricField) (z : V 4) :=
  Cone.ofTemporal (m z) (topForm A z)

def lead (a : V 3) (m : MetricField) (z : V 4) :=
  Cone.ofTime (m z) (incomingVec a z)

def faceLor (A : ℝ) (a : V 3) (m : MetricField) : Lor (flat 4) :=
  ⟨fun z : V 4 => ⟨m z, if z 0 < cut then
      if 0 < x z ∧ seam A z ≤ 1 then (lead a m z).time
      else (crown A m z).time
    else (Cone.ofSlice (m z)).time⟩⟩

variable {K A : ℝ} {a : V 3} {m : MetricField} {z : V 4}

lemma cone_late (ht : cut ≤ z 0) :
    (faceLor A a m).cone z = Cone.ofSlice (m z) := by
  simp only [faceLor, ite_eq_right ht.not_gt]
  rfl

lemma cone_crown (ht : z 0 < cut) (he : ¬ (0 < x z ∧ seam A z ≤ 1)) :
    (faceLor A a m).cone z = crown A m z := by
  simp only [faceLor, ite_eq_left ht, ite_eq_right he]
  rfl

lemma cone_lead (hz : z ∈ zone cut) (he : seam A z ≤ 1) :
    (faceLor A a m).cone z = lead a m z := by
  simp only [faceLor, ite_eq_left hz.1, ite_eq_left (And.intro hz.2.1.1 he)]
  rfl

private lemma depth_dx (hz : x z < 2) : fderiv ℝ x z (AP.depthVec z) = 1 := by
  rw [AP.depthVec, fderiv_x hz, sp_tx, dotProduct_neg, neg_neg, ang_dot hz]

private lemma depth_cont (hz : x z < 2) : ContinuousAt AP.depthVec z :=
  ((contDiffAt_covX (k := 1) hz).continuousAt).congr
    (((continuous_x.continuousAt).eventually_lt continuousAt_const hz).mono
      fun _ h => covX_eq h)

private lemma incomingVec_cont (a : V 3) (hz : x z ∈ Ioo 0 2) :
    ContinuousAt (incomingVec a) z := by
  have hy : x (radial a z) ∈ Ioo 0 2 := by rwa [x_radial a hz.2]
  exact (((contDiffAt_radInv a hy).continuousAt_fderiv (by decide)).clm_apply
    (depth_cont hy.2)).comp (contDiffAt_radial a hz).continuousAt

private lemma incomingVec_time_dx (a : V 3) (hz : x z ∈ Ioo 0 2) :
    incomingVec a z 0 = slope (x z) ∧ fderiv ℝ x z (incomingVec a z) = 1 := by
  let y := radial a z
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hy : x y = x z := x_radial a hz.2
  have h : x y ∈ Ioo 0 2 := by rwa [hy]
  have e : radInv a y = z := radInv_radial a hz.2
  have d := ((contDiffAt_radInv a h).differentiableAt (by simp)).hasFDerivAt
  have dx := (differentiableAt_x h.2).hasFDerivAt
  constructor
  · have da := t.hasFDerivAt.comp y d
    have db := t.hasFDerivAt.sub ((hasDerivAt_vShift h.1).hasFDerivAt.comp y dx)
    have he := da.unique db
    change t (fderiv ℝ (radInv a) y (AP.depthVec y)) = _
    rw [← ContinuousLinearMap.comp_apply, he]
    change (0 : ℝ) - fderiv ℝ x y (AP.depthVec y) • -slope (x y) = _
    rw [depth_dx h.2, one_smul, zero_sub, neg_neg, hy]
  · have da := (differentiableAt_x (show x (radInv a y) < 2 by rw [e]; exact hz.2)).hasFDerivAt.comp y d
    have he := da.unique (dx.congr_of_eventuallyEq
      ((continuous_x.continuousAt.eventually_lt continuousAt_const h.2).mono
        (fun _ h' => x_radInv a h')))
    rw [e] at he
    change fderiv ℝ x z (fderiv ℝ (radInv a) y (AP.depthVec y)) = _
    rw [← ContinuousLinearMap.comp_apply, he, depth_dx h.2]

structure Crowned (A : ℝ) (m : MetricField) (z : V 4) : Prop where
  tube : x z < 2
  ne : F A z ≠ 0
  sig : Lorentz (m z)
  neg : bil (m z)⁻¹ (topForm A z) (topForm A z) < 0
  pair : bil (m z)⁻¹ dt (topForm A z) < 0

lemma Wing.crowned (w : Wing (m z) z 1 (F A z)) : Crowned A m z :=
  ⟨w.tube, w.pos.ne', w.sig, w.top_neg, w.dt_neg⟩

namespace Crowned
open SmoothBranching.Cone.Extensions

variable (h : Crowned A m z)
include h

lemma good : (crown A m z).Good := h.sig.good_ofTemporal h.neg

lemma temporal : (crown A m z).temporal (topForm A z) :=
  Cone.ofTemporal_self h.sig h.neg

lemma slice (hs : Sliced (m z)) : crown A m z = Cone.ofSlice (m z) :=
  (h.good.slice_eq
    (temporal_bil h.good h.temporal (hs.good.temporal_bil_neg hs.temporal) h.pair)).symm

lemma cont (hc : ContinuousAt m z) (hl : ∀ᶠ y in 𝓝 z, Lorentz (m y)) :
    ContinuousAt (crown A m) z :=
  hc.tendsto.cone_ofTemporal (topW_cont h.tube h.ne) h.sig h.neg
    (hl.mono fun _ l => l.isSymm)

lemma eventually (hc : ContinuousAt m z) (hl : ∀ᶠ y in 𝓝 z, Lorentz (m y)) :
    ∀ᶠ y in 𝓝 z, Crowned A m y := by
  have hi := hc.matrix_inv h.sig.det_ne
  have ht : ContinuousAt (topForm A) z := topW_cont h.tube h.ne
  filter_upwards [continuous_x.continuousAt.eventually_lt continuousAt_const h.tube,
    F_cd.continuousAt.eventually_ne h.ne, hl,
    (hi.bil ht ht).eventually_lt continuousAt_const h.neg,
    (hi.bil continuousAt_const ht).eventually_lt continuousAt_const h.pair]
    with y t n s g p
  exact ⟨t,n,s,g,p⟩

end Crowned

private lemma vec_pos (a : V 3) (hz : z ∈ zone cut) : 0 < incomingVec a z 0 :=
  (incomingVec_time_dx a (zone_tube hz)).1.trans_gt
    (one_pos.trans_le (one_le_slope hz.2.1.1))

private lemma vec_ne (a : V 3) (hz : z ∈ zone cut) : incomingVec a z ≠ 0 :=
  fun h => (vec_pos a hz).ne' (congrFun h 0)

namespace Wings

variable (w : Wings K A a m)
include w

private lemma null (hz : z ∈ zone cut) (hs : seam A z ≤ 1) :
    bil (m z) (incomingVec a z) (incomingVec a z) ≤ 0 := by
  have h := (w.past z hz hs).affine (AP.depthVec (radial a z))
  rw [back, Coord.pullback, radInv_radial a (zone_tube hz).2, bil_pull, jacmat_mulVec] at h
  exact h.trans_le (le_of_eq (neg_zero))

private lemma leading (hz : z ∈ zone cut) (hs : seam A z ≤ 1) :
    (lead a m z).Good ∧ (lead a m z).causal (incomingVec a z) :=
  orient (w.signature z hz) (w.null hz hs) (vec_ne a hz)

/-- Orientation overlap at and just below the seam. -/
lemma cone_future (hz : z ∈ zone cut) (hs : 0.99 ≤ seam A z) :
    (faceLor A a m).cone z = crown A m z := by
  by_cases he : seam A z ≤ 1
  swap
  · exact cone_crown hz.1 (fun h => he h.2)
  rw [cone_lead hz he]
  have ww := w.future z hz hs
  have cc := ww.crowned
  refine (eq_ofTime cc.good ?_ (vec_ne a hz)).symm
  refine (Cone.ofTemporal_causal cc.sig cc.neg).mpr ⟨w.null hz he, ?_⟩
  apply nonneg_of_mul_nonneg_right _ ww.pos
  obtain ⟨ht,hx⟩ := incomingVec_time_dx a (zone_tube hz)
  rw [topForm, topW_dot ww.pos.ne', ht, hx, mul_one, mul_comm _ (slope _)]
  exact sub_nonneg.mpr (w.size.split (hz.1.trans (by norm_num [cut])) hz.2.1.1 hs).2.2.2.le

lemma slice (hz : z ∈ zone cut) (hs : Sliced (m z)) :
    (faceLor A a m).cone z = Cone.ofSlice (m z) := by
  by_cases he : seam A z ≤ 1
  · rw [cone_lead hz he]
    exact (eq_ofTime hs.good (hs.causal_iff.mpr ⟨w.null hz he, (vec_pos a hz).le⟩)
      (vec_ne a hz)).symm
  · have h : 0.99 ≤ seam A z := le_trans (by norm_num) (not_le.mp he).le
    rw [w.cone_future hz h]
    exact (w.future z hz h).crowned.slice hs

lemma regular (hz : z ∈ zone cut) :
    ((faceLor A a m).cone z).Good ∧ ContinuousAt (faceLor A a m).cone z := by
  have hc := (w.vacuum.smooth z hz).continuousAt
  have hs := seam_cont (A := A) hz.2.1.1
  have e : ∀ᶠ y in 𝓝 z, y ∈ zone cut := zone_mem_nhds hz
  by_cases h : seam A z < 1
  · rw [cone_lead hz h.le]
    have e' := e.and (hs.eventually_lt continuousAt_const h)
    refine ⟨(w.leading hz h.le).1, ?_⟩
    have hl : ContinuousAt (lead a m) z :=
      continuousAt_ofTime hc (incomingVec_cont a (zone_tube hz))
        (e'.mono fun _ p => (w.leading p.1 p.2.le).1)
    exact hl.congr (e'.mono fun _ p => (cone_lead p.1 p.2.le).symm)
  · have he : 0.99 < seam A z := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
    rw [w.cone_future hz he.le]
    have hh := (w.future z hz he.le).crowned
    exact ⟨hh.good, (hh.cont hc (e.mono w.signature)).congr
      ((e.and (continuousAt_const.eventually_lt hs he)).mono
        fun _ p => (w.cone_future p.1 p.2.le).symm)⟩

omit w in
private lemma split_seam (a : V 3) (hz : z ∈ zone cut) :
    split A (radial a z) = seam A z := by
  rw [split, x_radial a (zone_tube hz).2]
  rfl

lemma future_clocks (hz : z ∈ zone cut) (hs : 1 ≤ split A (radial a z)) :
    (faceLor A a m).TemporalAt (tauF A) z ∧
      (faceLor A a m).reverse.TemporalAt (phiF A) z := by
  have h : 0.99 ≤ seam A z :=
    le_trans (by norm_num) (hs.trans (split_seam a hz).le)
  have ww : Wing ((faceLor A a m).mat z) z 1 (F A z) := w.future z hz h
  have ht : ((faceLor A a m).cone z).temporal (topForm A z) := by
    rw [w.cone_future hz h]
    exact (w.future z hz h).crowned.temporal
  exact ⟨ww.tau ht, ww.reverseClock hz.2.1.1 (w.regular hz).1 ht⟩

omit w in
private lemma incoming_mat (y : V 4) :
    (incoming a (faceLor A a m)).mat y = back a m y := by
  rw [back, Coord.pullback, jacmat_eq_jac]
  rfl

private lemma past_clocks_F (hz : z ∈ zone cut) (hs : seam A z ≤ 1) :
    Pclocks A (incoming a (faceLor A a m)) (radial a z) := by
  let y := radial a z
  have e : radInv a y = z := radInv_radial a (zone_tube hz).2
  have hy : x y ∈ Ioo 0 2 := by
    rw [x_radial a (zone_tube hz).2]
    exact zone_tube hz
  have lead : (faceLor A a m).causal z (incomingVec a z) := by
    unfold Lor.causal
    rw [cone_lead hz hs]
    exact (w.leading hz hs).2
  let g := incoming a (faceLor A a m)
  have inward : g.causal y (AP.depthVec y) := by
    apply Cone.causal_pull_of
    rw [e, ← jacmat_eq_jac, jacmat_mulVec]
    exact lead
  have hp : PastAt A (g.mat y) y := by
    unfold g
    rw [incoming_mat]
    exact w.past z hz hs
  have clocks (ht : 5.2*A < y 0) :
      g.TemporalAt (split A) y ∧ g.TemporalAt (phiP A) y := by
    have good : ((faceLor A a m).cone (radInv a y)).Good := e.symm ▸ (w.regular hz).1
    exact (hp.tail ht).pastClocks hy.1
      (good.pull_of_lorentz (hp.tail ht).sig) inward rfl (depth_dx hy.2)
  refine ⟨hp.affine, inward, fun ht => (clocks ht).2, fun he => (clocks ?_).1⟩
  rw [split_seam a hz] at he
  have h : 3 * A < y 0 - 4*A :=
    (w.size.split (hz.1.trans (by norm_num [cut])) hz.2.1.1
      (le_trans (by norm_num) he.symm.le)).2.1
  linarith only [h, w.size.pos]

lemma past_clocks (y : V 4) (hy : 0.02 < y 0) (hx : x y ∈ Ioo 0 0.62)
    (ht : cTime y < cut) (hs : split A y ≤ 1) :
    Pclocks A (incoming a (faceLor A a m)) y := by
  have hn := hx.2.trans (show (0.62:ℝ) < 2 by norm_num)
  have he := radial_radInv a hn
  have hz : radInv a y ∈ zone cut := by
    refine ⟨ht, by rwa [x_radInv a hn], ?_⟩
    change 0.02 < radial a (radInv a y) 0
    rwa [he]
  rw [← he]
  apply w.past_clocks_F hz
  rwa [← split_seam a hz, he]

end Wings

end

/-!
## Completing the splice

Combine metrics, extend across the face, then apply the orientation
construction. Check compatibility with slicing on the late cylinder.
-/

section

private structure Fit (K A : ℝ) (a : V 3) (m : MetricField) (d : Backdrop) : Prop where
  w : Wings K A a m
  deck : d.cyl.Good 6 100
  out : d.cyl.Outflow
  near (z) : z ∈ d.cyl.dom → m =ᶠ[𝓝 z] d.cyl.g
  vac : VacuumOn 40 Cylinder m
  mark (m' : MetricField) : (∀ z, x z = 0 → m' =ᶠ[𝓝 z] m) → Scri.Stampable m'

variable {K A : ℝ} {a : V 3} {m g : MetricField} {d : Backdrop} {z : V 4}

private lemma in_deck (ht : 0 ≤ z 0) (hz : x z = 0) : z ∈ d.cyl.dom :=
  ⟨ht, hz.symm.le, hz.le.trans wallX_pos.le⟩

private lemma near_cyl (hz : z ∈ d.cyl.dom) :
    ∀ᶠ y in 𝓝 z, 0 < x y → y ∈ Cylinder := by
  have h : -0.01 < z 0 := lt_of_lt_of_le (by norm_num) (show 0 ≤ z 0 from hz.1)
  have h' : x z < 0.500001 :=
    hz.2.2.trans_lt (show wallX < _ by norm_num [wallX])
  filter_upwards [continuousAt_const.eventually_lt (continuous_apply 0).continuousAt h,
    continuous_x.continuousAt.eventually_lt continuousAt_const h']
      with _ ht hx hp
  exact ⟨ht, hp, hx⟩

private lemma to_zone (hz : z ∈ Cylinder) (ht : z 0 < cut) : z ∈ zone cut := by
  refine ⟨ht, ⟨hz.2.1, hz.2.2.trans (by norm_num)⟩, ?_⟩
  unfold advanced
  linarith only [hz.1, hz.2.2, vShift_ge hz.2.1]

namespace Fit

variable (h : Fit K A a m d)
include h

private lemma stamp : Scri.Stampable m := h.mark _ fun _ _ => .refl ..

private lemma sliced (hz : z ∈ d.cyl.dom) :
    ∀ᶠ y in 𝓝 z, Sliced (m y) :=
  ((h.near z hz).and (h.deck.sliced_near z hz)).mono fun _ ⟨e,g⟩ => by rwa [e]

private lemma early_face (hz : x z = 0) (ht : z 0 ≤ cut) :
    Wing (m z) z 1 (F A z) ∧
    ∀ᶠ y in 𝓝 z, Crowned A m y ∧
      (y 0 < cut → (faceLor A a m).cone y = crown A m y) := by
  have hc := (h.stamp.air.smooth trivial hz).base.continuousAt
  have hl := h.stamp.signature z hz
  have ww := h.w.face hz ht hc hl.self_of_nhds
  refine ⟨ww, ?_⟩
  filter_upwards [ww.crowned.eventually hc hl, near_face h.w.size hz] with y c e
  exact ⟨c, fun ht => cone_crown ht (fun ⟨p,s⟩ => (e p ht).2.not_ge s)⟩

/-- At the deck and near it, the orientation coincides with slicing. -/
private lemma agree (hz : z ∈ d.cyl.dom) :
    (faceLor A a m).cone =ᶠ[𝓝 z] fun y => Cone.ofSlice (m y) := by
  by_cases hp : 0 < x z
  · filter_upwards [near_cyl hz, continuousAt_const.eventually_lt continuous_x.continuousAt hp,
      h.sliced hz] with y e p s
    rcases lt_or_ge (y 0) cut with ht|ht
    · exact h.w.slice (to_zone (e p) ht) s
    exact cone_late ht
  have he := le_antisymm (not_lt.mp hp) hz.2.1
  rcases le_or_gt (z 0) cut with ht|ht
  · filter_upwards [(h.early_face he ht).2, h.sliced hz] with y c s
    rcases lt_or_ge (y 0) cut with ht|ht
    · exact (c.2 ht).trans (c.1.slice s)
    exact cone_late ht
  · filter_upwards [continuousAt_const.eventually_lt (continuous_apply 0).continuousAt ht] with y t
    exact cone_late t.le

private lemma clock (hz : x z = 0) (ht : z 0 < cut) :
    (faceLor A a m).TemporalAt (tauF A) z := by
  have ⟨ww,e⟩ := h.early_face hz ht.le
  refine ww.tau ?_
  rw [e.self_of_nhds.2 ht]
  exact ww.crowned.temporal

private lemma normal_future (hz : x z = 0) :
    (faceLor A a m).causal z (Scri.normal m z) := by
  have hp := h.stamp.air.forward trivial hz
  have hn := h.stamp.air.null trivial hz
  have hb : bil (m z) (Scri.normal m z) (Scri.normal m z) ≤ 0 :=
    (((h.stamp.signature z hz).self_of_nhds.bil_raise_left (covX z) _).trans
      ((covX_dot ..).trans hn)).le
  unfold Lor.causal
  rcases lt_or_ge (z 0) cut with ht | ht
  · have ⟨ww,e⟩ := h.early_face hz ht.le
    rw [e.self_of_nhds.2 ht]
    refine (Cone.ofTemporal_causal ww.sig ww.top_neg).mpr ⟨hb, ?_⟩
    apply nonneg_of_mul_nonneg_right _ ww.pos
    rw [topW_dot ww.pos.ne', hn, hz]
    simpa only [mul_zero, add_zero, one_mul, sub_zero] using hp.le
  · have hz' := in_deck (d := d) (le_trans (by norm_num [cut]) ht) hz
    rw [cone_late ht]
    exact (h.sliced hz').self_of_nhds.causal_iff.mpr ⟨hb, hp.le⟩

private lemma finale {R : ℝ} (hR : 0 < R) {l : Lor (flat 4)}
    (he : ∀ z, x z = 0 ∨ z ∈ d.cyl.dom → l.cone =ᶠ[𝓝 z] (faceLor A a m).cone) :
    Finale R d.cyl.g l := by
  have eq (z) (hz : x z = 0) : l.mat =ᶠ[𝓝 z] m :=
    (he z (.inl hz)).mono fun _ e => congrArg Cone.g e
  have mark := h.mark l.mat eq
  exact {
    R_pos := hR
    agree := fun z hz => (he z (.inr hz)).trans ((h.agree hz).trans
      ((h.near z hz).mono fun _ e => congrArg Cone.ofSlice e))
    ambient := fun z hz => ⟨(h.deck.smooth z hz).base, h.deck.sliced_near z hz⟩
    out := h.out
    air := ⟨_, mark.air.mono (by decide) (by decide)⟩
    future := fun z hz => by
      unfold Lor.causal
      rw [(he z (.inl hz)).eq_of_nhds, Scri.normal, (eq z hz).eq_of_nhds]
      exact h.normal_future hz
    stamps := mark.stamps l hR rfl
  }

private structure ReadyAt (A : ℝ) (a : V 3) (m : MetricField) (z : V 4) : Prop where
  c1 : ContDiffAt ℝ 1 m z
  good : ((faceLor A a m).cone z).Good
  cont : ContinuousAt (faceLor A a m).cone z
  vac : 0 < x z → ContDiffAt ℝ 40 m z ∧ Coord.ricci (Kerr.physical m) z = 0

private lemma zone_ready (hz : z ∈ zone cut) : ReadyAt A a m z := by
  have v := h.w.vacuum
  exact ⟨(v.smooth z hz).of_le (by decide), (h.w.regular hz).1, (h.w.regular hz).2,
    fun _ => ⟨v.smooth z hz, v.ricci z hz⟩⟩

private lemma deck_ready (hz : z ∈ d.cyl.dom) : ∀ᶠ y in 𝓝 z, ReadyAt A a m y := by
  have hc := (h.deck.smooth z hz).base.congr_of_eventuallyEq (h.near z hz)
  filter_upwards [hc.eventually (by decide), (h.sliced hz).eventually_nhds,
    (h.agree hz).eventuallyEq_nhds, near_cyl hz] with y c s e v
  refine ⟨c, ?_, ?_, fun p => ⟨h.vac.smooth y (v p), h.vac.ricci y (v p)⟩⟩
  · rw [e.eq_of_nhds]
    exact s.self_of_nhds.good
  · have cg : ContinuousAt (fun y => Cone.ofSlice (m y)) y :=
      c.continuousAt.tendsto.cone_ofSlice s.self_of_nhds (s.mono fun _ s => s.isSymm)
    exact cg.congr e.symm

private lemma face_ready (hz : x z = 0) : ∀ᶠ y in 𝓝 z, ReadyAt A a m y := by
  rcases lt_or_ge (z 0) cut with ht | ht
  swap
  · exact h.deck_ready (in_deck (le_trans (by norm_num [cut]) ht) hz)
  have hc := (h.stamp.air.smooth trivial hz).base
  have t := (continuous_apply 0).continuousAt.eventually_lt continuousAt_const ht
  have e := (h.early_face hz ht.le).2
  have eq : (faceLor A a m).cone =ᶠ[𝓝 z] crown A m :=
    (e.and t).mono fun _ p => p.1.2 p.2
  filter_upwards [hc.eventually (by decide), (h.stamp.signature z hz).eventually_nhds,
    t, e, eq.eventuallyEq_nhds, near_face h.w.size hz] with y c s ty d ee f
  refine ⟨c, ?_, (d.1.cont c.continuousAt s).congr ee.symm,
    fun p => (h.zone_ready (f p ty).1).vac p⟩
  rw [ee.eq_of_nhds]
  exact d.1.good

private lemma output (he : EqOn m g (zone cut)) :
    Output K A a g d (faceLor A a m) where
  match_ := he
  regular := by
    let U := interior {z | ReadyAt A a m z}
    have r {z} (hz : z ∈ U) : ReadyAt A a m z := interior_subset hz
    have v : VacuumOn 40 {z ∈ U | 0 < x z} m :=
      ⟨fun _ hz => ((r hz.1).vac hz.2).1, fun _ hz => (r hz.1).good.isSymm,
        fun _ hz => ((r hz.1).vac hz.2).2⟩
    refine ⟨U, ?_, Lor.regular_flat.mpr
      ⟨Lor.goodOn_flat.mpr ⟨fun _ hz => (r hz).good,
        fun _ hz => (r hz).cont.continuousWithinAt⟩,
       isOpen_interior, fun _ hz => (r hz).c1.contDiffWithinAt⟩, v⟩
    intro z hz
    refine mem_interior_iff_mem_nhds.mpr ?_
    rcases hz with (f|p)|c
    · exact h.face_ready f
    · exact mem_of_superset (zone_mem_nhds p) (fun _ => h.zone_ready)
    · exact h.deck_ready c
  finale _ hR _ := h.finale hR
  bound := h.w.bound
  past := h.w.past_clocks
  future _ := h.w.future_clocks
  face _ ht hz := h.clock hz ht

end Fit

private lemma near_open (hz : z ∈ Cylinder) : Cylinder ∈ 𝓝 z :=
  inter_mem
    (continuousAt_const.eventually_lt (continuous_apply 0).continuousAt hz.1)
    (continuous_x.continuousAt (isOpen_Ioo.mem_nhds hz.2))

private lemma sky_ten {k : ℕ} (hk : 40 ≤ k) (far : Far k A 0.02 a g) :
    SkyClose 10 (4*A) 0.02 g := by
  have v := far.future.vacuum
  have h : 10 ≤ k := le_trans (by decide) hk
  exact {
    vacuum := ⟨fun z hz => (v.smooth z hz).of_le (add_le_add_left (by exact_mod_cast h) _),
      v.symm, v.ricci⟩
    estimate := fun z hz c hc => (bnorm2_mono h).trans (far.future.estimate z hz c hc)
  }

public theorem makeAPI [ConformalAPI] [CurvatureAPI] [KBoundAPI]
    [Backdrop.ScriAPI] [Scri.StampAPI] : API where
  splice := by
    obtain ⟨K, h⟩ := eventually_wings
    obtain ⟨C, hC⟩ := eventually_atTop.mp h
    obtain ⟨D, mark⟩ := Scri.StampAPI.mark
    refine ⟨K, max C (D/4), ?_⟩
    filter_upwards [Backdrop.ScriAPI.regular, mark, Backdrop.eventually_valid 40 one_pos]
      with d reg stamp valid
    intro A hA k a g hk far base agree
    have w := hC A ((le_max_left ..).trans hA) k a g hk far base
    have hd : D ≤ 4*A := by linarith only [(le_max_right ..).trans hA]
    let r (z : V 4) := if z 0 < cut then g z else d.g z
    let m := Scri.extend r
    have he : EqOn m g (zone cut) :=
      fun _ hz => (Scri.extend_pos r hz.2.1.1).trans (ite_eq_left hz.1)
    have rd {z} (hz : z ∈ Cylinder) : r z = d.g z := by
      by_cases t : z 0 < cut
      · exact (ite_eq_left t).trans (agree z hz (t.trans (by norm_num [cut]))).symm
      exact ite_eq_right t
    have md {z} (hz : z ∈ Cylinder) : m =ᶠ[𝓝 z] d.g :=
      mem_of_superset (near_open hz) fun _ hy => (Scri.extend_pos r hy.2.1).trans (rd hy)
    have near (z) (hz : z ∈ d.cyl.dom) : m =ᶠ[𝓝 z] d.cyl.g := by
      rcases eq_or_lt_of_le hz.2.1 with hx | hx
      · exact Scri.extend_congr hx.symm ((near_cyl hz).mono fun _ h p => rd (h p))
      · exact (md (Backdrop.mem_cylinder hz hx)).trans
          ((continuousAt_const.eventually_lt continuous_x.continuousAt hx).mono fun _ p =>
            (d.cyl_g_eq p).symm)
    have v := valid.settles.vacuum
    have h40 : (40 : ℕ∞ω) ≤ d.k + 2 := by
      exact_mod_cast valid.order.trans (Nat.le_add_right _ 2)
    have vac : VacuumOn 40 Cylinder m := {
      smooth := fun z hz => ((v.smooth z hz).of_le h40).congr_of_eventuallyEq (md hz)
      symm := fun z hz => by rw [(md hz).eq_of_nhds]; exact v.symm z hz
      ricci := fun z hz => (Coord.ricci_congr (physical_congr (md hz))).trans (v.ricci z hz)
    }
    have fit : Fit K A a m d := by
      refine ⟨w.congr he, reg.1, reg.2, near, vac, fun m' eq => ?_⟩
      refine stamp _ _ g m' hd (by norm_num) (sky_ten hk far) ?_ (fun z f t =>
        (eq z f).trans (near z (in_deck t f)))
      intro z f t
      apply (eq z f).trans
      apply Scri.extend_congr f
      have ht : z 0 < cut := t.trans_lt (by norm_num [cut])
      exact ((continuous_apply _).continuousAt.eventually_lt continuousAt_const ht).mono
        fun _ t _ => ite_eq_left t
    exact ⟨_, fit.output he⟩

end

end Physical.Splice
end

public section

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Splice.makeAPI
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
