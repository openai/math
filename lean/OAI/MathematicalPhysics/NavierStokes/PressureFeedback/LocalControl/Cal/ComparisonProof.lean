module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Cal.Reflection
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Transmission
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Gust
import OAI.Analysis.NormEstimates.Triangle
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.Calculus.RightDerivative.Calculus


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalControl.Cal

open Analysis.AsymptoticField ChamberPackets PressureFeedback Set
open scoped FastCol FastVector ContDiff

/-!
## Secants for a moment comparison

All real time intervals; derivatives can be merely right derivatives.
-/

section Secant

/-- Affine accuracy on the r-scale. Slopes can depend on the center. -/
def LocalLine (I : Set ℝ) (r d : ℝ) (q : ℝ → ℝ) :=
  ∀ t ∈ I, ∃ v : ℝ, ∀ u ∈ I, |u - t| ≤ r →
    |q u - q t - (u - t) * v| ≤ d * |u - t|

namespace LocalLine

variable {I : Set ℝ} {a b d e r : ℝ} {q p : ℝ → ℝ}

lemma sub (hq : LocalLine I r d q) (hp : LocalLine I r e p) :
    LocalLine I r (d + e) (q - p) := by
  intro t ht
  obtain ⟨v, hv⟩ := hq _ ht
  obtain ⟨w, hw⟩ := hp _ ht
  refine ⟨v - w, fun u hu h => ?_⟩
  simp only [Pi.sub_apply, mul_sub, add_mul]
  rw [sub_sub_sub_comm (q u), sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (hv u hu h) (hw u hu h))

lemma of_deriv
    (h : HasDerivR q p (Icc a b))
    (hp : ∀ u ∈ Icc a b, ∀ t ∈ Icc a b, |u - t| ≤ r → |p u - p t| ≤ d) :
    LocalLine (Icc a b) r d q := by
  intro t ht
  refine ⟨p t, fun u hu hr => ?_⟩
  have aff : HasDerivR (fun x => x * p t) (fun _ => p t) (Icc a b) :=
    ⟨continuousOn_id.mul continuousOn_const, fun s _ => by
      simpa using ((hasDerivAt_id' s).mul_const (p t)).hasDerivWithinAt⟩
  have sub : uIcc t u ⊆ Icc a b := uIcc_subset_Icc ht hu
  have hv : ∀ x ∈ uIcc t u, ‖p x - p t‖ ≤ d :=
    fun x hx => hp x (sub hx) t ht ((abs_sub_left_of_mem_uIcc hx).trans hr)
  rw [sub_mul, sub_sub_sub_comm]
  exact ((h.sub aff).mono sub).norm_sub (fun x hx => hv x (Ico_subset_Icc_self hx))
    right_mem_uIcc left_mem_uIcc

/-- Compare also a secant at distance r. -/
lemma lip (h : LocalLine (Icc a b) r d q) (hd : 0 ≤ d) (hr : 0 < r)
    (width : 2 * r ≤ b - a) (small : ∀ t ∈ Icc a b, |q t| ≤ d * r)
    {u t} (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    |q u - q t| ≤ (4 * d) * |u - t| := by
  have diff {x} (hx : x ∈ Icc a b) :=
    (abs_sub ..).trans (add_le_add (small _ hx) (small _ ht))
  rcases le_total r |u - t| with far | near
  · calc
      _ ≤ (2 * d) * r := by rw [two_mul, add_mul]; exact diff hu
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hd) far hr.le
        (by positivity)
  obtain ⟨v, hv⟩ := h t ht
  obtain ⟨x, hx, e⟩ : ∃ x ∈ Icc a b, |x - t| = r := by
    rcases le_total (t + r) b with y | n
    · exact ⟨_, ⟨ht.1.trans (le_add_of_nonneg_right hr.le), y⟩, by
        rw [add_sub_cancel_left, abs_of_pos hr]⟩
    exact ⟨t - r, ⟨by linarith only [n, width], (sub_le_self _ hr.le).trans ht.2⟩, by
      rw [abs_sub_comm, sub_sub_cancel, abs_of_pos hr]⟩
  have s : |v| ≤ 3 * d := by
    have z := (abs_sub ..).trans (add_le_add (diff hx) (hv x hx e.le))
    rw [sub_sub_cancel, abs_mul, e] at z
    exact le_of_mul_le_mul_left (z.trans_eq (by ring)) hr
  calc
    _ ≤ |q u - q t - (u - t) * v| + |(u - t) * v| := by
        simpa using abs_sub_le (q u - q t) ((u - t) * v) 0
    _ ≤ d * |u - t| + |u - t| * (3 * d) := by
        rw [abs_mul]
        exact add_le_add (hv u hu near) (mul_le_mul_of_nonneg_left s (abs_nonneg _))
    _ = _ := by ring

end LocalLine

end Secant

/-!
## The rapid window

To upgrade pointwise agreement to moments, we only need a very
short window, through which the flux stays nearly constant.
Its width can depend on the version. We take it rapidly short
but still much longer than the size of the vorticity discrepancy.

To freeze the flux on such windows, rather than appeal for time
regularity bounds, we have pointwise representation including endpoints.
-/

section Rapid

open VX (Field)

section
variable [Params] {u : Index} (R : Rig u)

def flux (h m : Field) :=
  RN.wedge (ChamberPersistence.transport R.f) (ChamberPersistence.wave R.s R.f m) +
  RN.wedge (ChamberPersistence.incoming R.s R.f h m) R.s.w

/-- All the data from pointwise representation that goes into
the moment comparison. -/
structure Window (h m w : Field) (r M : ℝ) : Prop where
  pos : 0 < r
  fits : 2 * r ≤ R.s.b - R.s.a
  small : r ≤ (u.bank.big 990)⁻¹
  cost : r * M ≤ (u.bank.big 990)⁻¹
  smooth : ContDiff ℝ 2 (Function.uncurry w)
  jet : JetBoundOn 2 1 1 (Function.uncurry w) (R.s.I ×ˢ perBox R.s.L) M
  velocity : ∀ t ∈ R.s.I, ∀ x, ‖x‖ ≤ R.s.L / 100 →
    ‖ChamberPersistence.incoming R.s R.f h m t x -
      (h t x + ChamberPersistence.selfField R.s.L w t x)‖ ≤ (u.bank.big 970)⁻¹
  curl : ∀ t ∈ R.s.I, ∀ x ∈ perBox R.s.L,
    ‖ChamberPersistence.wave R.s R.f m t x - w t x‖ ≤ r ^ 2
  frozen : ∀ t ∈ R.s.I, ∀ s ∈ R.s.I, |t - s| ≤ r → ∀ x ∈ perBox R.s.L,
    ‖flux R h m t x - flux R h m s x‖ ≤ (u.bank.big 990)⁻¹

/-! ### Flux proxy on one rig -/

/-- In the box's active part we can work with this flux.
The discrepancy below is from transport discrepancy; there is
no truncation cost at the positions involved. -/
def proxy (h m : Field) (t) (x) :=
  cross (ChamberPersistence.nominal R.s t x) (ChamberPersistence.zeta R.f m t x) +
  cross (ChamberPersistence.inviscid R.f h m t x) (R.s.w t x)

variable [u.bank.Ready] {R} {h m : Field} {π : R3 → R3} {t s : ℝ} {x : R3}

lemma BaseRun.wave (a : BaseRun R π h m) (hx : x ∈ perBox R.s.L) :
    ChamberPersistence.wave R.s R.f m t x = ChamberPersistence.zeta R.f m t x :=
  a.played.strip.wave_box a.reference.toModel hx

lemma BaseRun.off (a : BaseRun R π h m) (hx : x ∈ perBox R.s.L)
    (ho : x ∉ ChamberPersistence.workspace R.c R.f t) :
    proxy R h m t x = 0 ∧ flux R h m t x = 0 := by
  have hz : ChamberPersistence.zeta R.f m t x = 0 := of_not_not fun ne =>
    ho (a.played.strip.zeta_support a.reference.toModel t ne)
  have hw : R.s.w t x = 0 := by
    rw [ChamberPersistence.omega_box a.reference.toModel hx]
    exact of_not_not fun ne => ho (ChamberPersistence.castle_support a.reference.toModel t ne)
  simp [flux, proxy, RN.wedge, a.wave hx, hz, hw]

lemma BaseRun.room (a : BaseRun R π h m) (ho : x ∈ ChamberPersistence.workspace R.c R.f t) :
    ‖x‖ ≤ R.s.L / 100 := by
  refine (mem_closedBall_zero_iff.mp (ChamberPersistence.work_room a.reference.toModel t ho)).trans ?_
  exact div_le_div_of_nonneg_left a.reference.toModel.pos.le (by norm_num) (by norm_num)

lemma BaseRun.proxy_gap (a : BaseRun R π h m) (ht : t ∈ R.s.I)
    (hx : x ∈ perBox R.s.L) :
    ‖proxy R h m t x - flux R h m t x‖ ≤ (u.bank.big 991)⁻¹ := by
  by_cases ho : x ∈ ChamberPersistence.workspace R.c R.f t
  · have small := a.room ho
    rw [proxy, flux, Pi.add_apply, Pi.add_apply, RN.wedge, RN.wedge, a.wave hx,
      a.models.whole a.played t x small, add_sub_add_right_eq_sub,
      ← cross_sub_left]
    refine (norm_cross_le ..).trans ((mul_le_mul
      (a.reference.approximate t ht x ho).norm_le ((a.bounds.zeta t).norm_le trivial)
      (norm_nonneg _) (by spend [])).trans (by spend []))
  · rw [(a.off hx ho).1, (a.off hx ho).2, sub_zero, norm_zero]
    spend []

lemma BaseRun.frozen (a : BaseRun R π h m) (ht : t ∈ R.s.I) (hs : s ∈ R.s.I)
    (hx : x ∈ perBox R.s.L)
    (hp : ‖proxy R h m t x - proxy R h m s x‖ ≤ (u.bank.big 991)⁻¹) :
    ‖flux R h m t x - flux R h m s x‖ ≤ (u.bank.big 990)⁻¹ := by
  have b := a.proxy_gap ht hx
  rw [norm_sub_rev] at b
  exact err_chain b (err_link hp (a.proxy_gap hs hx)) (by spend [])

end

open ReturnCalibration Coupon

variable [p : Params] [Scale]

lemma rapid_fee {E : Type} [SeminormedAddCommGroup E]
    {x : RepresentativeSequence E} (h : Rapid x) (k : ℚ) :
    Ev i, ‖x i‖ ≤ ((index i).bank.big k)⁻¹ := by
  have h' := rapid_iff_le_scalePower.mp h (-(p.B 1000 * p.B k))
  rw [scalePower_neg] at h'
  exact h'

wvariable Aligned

lemma Echoes.close {U V u} (h : Echoes U u) (k : Echoes V u)
    {T X} (ht : Times T) (hb : InBox X) :
    Rapid (fun i => U i (T i) (X i) - V i (T i) (X i)) := by
  obtain ⟨_, hT⟩ := Aligned.all_times ht
  obtain ⟨_, hX⟩ := Aligned.box hb
  exact (h ⟨ht, hT⟩ hX hb).rapid_sub (k ⟨ht, hT⟩ hX hb)

wvariable Awake PanelAir

namespace Mirror

variable {c : Code} {π : Launch} (m : Mirror c π)

def price (c : Code) (t) (x) :=
  crossProduct (Cage.Cloud.H t x + forecast t x) (vort (estimate c) t x) +
  crossProduct ((air c).wind t x + estimate c t x) (vort forecast t x)

include m

open scoped Classical in
/-- The flux proxy at any moderate point of a box depends (up to rapid)
only on its image. -/
lemma proxy_rep {T t X x} (ht : Samples T t) (hx : VRep X x) (hb : InBox X) :
    VRep (fun i => proxy (rig i) (wind c i) (model c π i) (T i) (X i))
      (if inside x then price c t x else 0) := by
  split
  · rename_i hi
    exact (((Aligned.base ht hx hi).add (Aligned.self ht hx hi)).cross
      (m.curl ht hx hb)).add
      (((Aligned.panel c ht hx hi).add (m.vel ht hx)).cross
        (Aligned.curl ht hx hb))
  · rename_i no
    -- Outside the Col inner region we must be off the workspace.
    have off : Ev i, X i ∉ ChamberPersistence.workspace (rig i).c (rig i).f (T i) := by
      refine holds_not.mpr fun yes => ?_
      obtain ⟨x', hx', hin, _⟩ := Aligned.work ht.1 yes
      exact no (hx'.eq hx ▸ hin)
    refine VRep.zero.congr ?_
    filter_upwards [off, hb, PanelTest.baseRun c m.impulse, Awake.rates] with i ho hbox a ready
    exact (a.off hbox ho).1.symm

lemma frozen {r : RepresentativeSequence ℝ} (hr : Rapid r) :
    Ev i, ∀ t ∈ (rig i).s.I, ∀ s ∈ (rig i).s.I, |t - s| ≤ r i →
      ∀ x ∈ perBox (rig i).s.L,
        ‖flux (rig i) (wind c i) (model c π i) t x -
          flux (rig i) (wind c i) (model c π i) s x‖ ≤
          ((index i).bank.big 990)⁻¹ := by
  nonstandard
  intro T ht S hs d X hb
  obtain ⟨t, hT⟩ := Aligned.all_times ht
  obtain ⟨x, hX⟩ := Aligned.box hb
  have hS : Represents S t := by
    apply hT.congr_rapid
    refine hr.mono (d.mono fun i h => ?_)
    rw [Pi.sub_apply, norm_sub_rev]
    exact h.trans (le_abs_self _)
  have prox := rapid_fee
    ((m.proxy_rep ⟨ht, hT⟩ hX hb).rapid_sub (m.proxy_rep ⟨hs, hS⟩ hX hb)) 991
  filter_upwards [prox, ht, hs, hb, Awake.rates, PanelTest.baseRun c m.impulse]
    with _ hp ht hs hb ready a
  exact a.frozen ht hs hb hp

variable {w : RepresentativeSequence VX.Field}

def SmallError (c π w) (i : ℕ) (r : ℝ) :=
  ∀ t ∈ (rig i).s.I, ∀ x ∈ perBox (rig i).s.L,
    ‖wave c π i t x - (w : RepresentativeSequence VX.Field) i t x‖ ≤ r ^ 2

lemma error (hw : Version c w) (b : ℝ) :
    Ev i, SmallError c π w i (scalePower b i) := by
  unfold SmallError
  nonstandard
  intro T ht X hb
  have close := rapid_iff_le_scalePower.mp (m.curl.close hw.curl ht hb) (b + b)
  filter_upwards [hb, PanelTest.baseRun c m.impulse, close, Awake.rates] with i hi a d ready
  rw [wave, a.wave hi, sq, ← scalePower_add_apply]
  exact d

lemma scale (hw : Version c w) :
    ∃ r, (∀ i, 0 < r i) ∧ Rapid r ∧ (Ev i, SmallError c π w i (r i)) :=
  NClosed.saturateRapid (NClosed.ev (SmallError c π w)) (fun _ => m.error hw _)

wvariable Geometry
variable [KernelTheory]

/-- Truncated BS uses only the box for these observations,
even for nonperiodic representative vorticities. -/
lemma gap (hw : Version c w) {T} {X : RepresentativeSequence R3} (ht : Times T)
    (hz : Ev i, ‖X i‖ ≤ (rig i).s.L / 100) :
    Rapid (fun i => biotSavart (rig i).s.L (w i (T i)) (X i) -
      biotSavart (rig i).s.L (wave c π i (T i)) (X i)) := by
  obtain ⟨r, -, rapid, hr⟩ := m.scale hw
  let C := shellC 3 * newtonC
  have price := ((PolyGrowth.const (C * (3 / 8))).mul (polyGrowth_scalePower (p.S 218))).mul_rapid
    (rapid.mul rapid.polyGrowth)
  refine price.mono ?_
  filter_upwards [ht, hz, length_pos, length, hw.regular, hr,
    PanelTest.baseRun c m.impulse, Awake.rates] with i ht hz hp hl reg hr a ready
  have cw : Continuous (w i (T i)) :=
    reg.continuous.comp (continuous_const.prodMk continuous_id)
  have cm := ((a.played.wave_cx a.reference.toModel).slice _ ht).continuous
  rw [norm_sub_rev, ← Pi.sub_apply, ← biotSavart_sub cm cw (Or.inl hp)]
  simp only [Pi.mul_apply, ← sq, ← hl]
  have : C * (3 / 8) * (rig i).s.L = C * (3 * (rig i).s.L / 8) := by ring
  rw [this]
  refine (norm_biotSavart_seen (by positivity) (.inl ⟨hp, le_rfl⟩) ?_).trans (le_abs_self _)
  intro y hy
  refine hr _ ht _ (ball_subset_perBox _ (mem_ball_zero_iff.mpr ?_))
  have d := Metric.mem_closedBall.mp hy
  rw [dist_eq_norm] at d
  exact (norm_le_norm_sub_add y (X i)).trans_lt (by linarith only [hz, hp, d])

lemma feeds (hw : Version c w) : Feeds c w := by
  intro T t X x ht hx hz
  have rep : VRep (fun i => biotSavart (rig i).s.L (wave c π i (T i)) (X i)) (estimate c t x) := by
    refine (m.vel ht hx).congr ?_
    filter_upwards [PanelTest.baseRun c m.impulse, hz] with i a hi
    exact (add_left_cancel (a.models.whole a.played (T i) _ hi)).symm
  exact rep.congr_rapid (m.gap hw ht.1 hz)

lemma velocity (hw : Version c w) :
    Ev i, ∀ t ∈ (rig i).s.I, ∀ x, ‖x‖ ≤ (rig i).s.L / 100 →
      ‖ChamberPersistence.incoming (rig i).s (rig i).f (wind c i) (model c π i) t x -
        (wind c i t x + ChamberPersistence.selfField (rig i).s.L (w i) t x)‖ ≤
          ((index i).bank.big 970)⁻¹ := by
  nonstandard
  intro T ht X hz
  filter_upwards [rapid_fee (m.gap hw ht hz) 970] with i d
  change ‖_ + _ - (_ + _)‖ ≤ _
  rw [add_sub_add_left_eq_sub, norm_sub_rev]
  exact d

wvariable Scenery.Timed ReelClock.OK

lemma window (hw : Version c w) :
    ∃ r, Rapid r ∧ Ev i,
      ∃ M, Window (rig i) (wind c i) (model c π i) (w i) (r i) M := by
  -- Rapid vorticity discrepancy. Choose a rapid secant length with room
  -- for that discrepancy even at the squared scale.
  obtain ⟨r, pos, rapid, hr⟩ := m.scale hw
  refine ⟨_, rapid, ?_⟩
  have twice : Represents (fun i => 2 * r i) (0 : 𝓡) := by
    simp only [represents_zero_iff, two_mul]
    exact rapid.add rapid
  obtain ⟨b, hjet⟩ := hw.smooth
  have cost := rapid_fee (rapid.mul (polyGrowth_scalePower b)) 990
  filter_upwards [hr, width twice, rapid_fee rapid 990, cost, hw.regular, hjet,
    m.velocity hw, m.frozen rapid] with i h fits small cost smooth j vel f
  exact ⟨_, pos i, fits, (le_abs_self _).trans small, (le_abs_self _).trans cost,
    smooth, j, vel, h, f⟩

end Mirror

end Rapid

/-!
## Lipschitz comparison of moments
-/

section Moment

open VX (Field)

namespace Window

variable [Params] {u : Index} {R : Rig u}
  {π : R3 → R3} {h m w : Field} {r M : ℝ}
  (win : Window R h m w r M) (a : BaseRun R π h m)

include win
lemma cont (t) : Continuous (w t) :=
  win.smooth.continuous.comp (continuous_const.prodMk continuous_id)

def slope (w : Field) (t : ℝ) (x : R3) :=
  fderiv ℝ (Function.uncurry w) (t, x) (1, 0)

lemma taylor {t s} (ht : t ∈ R.s.I) (hs : s ∈ R.s.I) (hr : |s - t| ≤ r)
    (x) (hx : x ∈ perBox R.s.L) :
    ‖w s x - w t x - (s - t) • slope w t x‖ ≤ (u.bank.big 990)⁻¹ * |s - t| := by
  have seg := ((convex_Icc (𝕜 := ℝ) ..).prod (convex_singleton x)).segment_subset
    (x := (t, x)) (y := (s, x)) ⟨ht, rfl⟩ ⟨hs, rfl⟩
  have seg' := seg.trans (prod_mono Subset.rfl (singleton_subset_iff.mpr hx))
  have e : (t, x) + (s - t) • (1, 0) = (s, x) := by simp
  rw [← e] at seg'
  have h := (win.jet.subset seg').taylor_le (k := 1) one_pos
  rw [e, taylorApprox_one, map_smul, div_one, norm_smul, Prod.norm_mk, norm_one,
    norm_zero, max_eq_left zero_le_one, mul_one, Real.norm_eq_abs] at h
  rw [sub_sub]
  apply h.trans
  rw [show 1 + 1 = 2 from rfl, sq, ← mul_assoc, mul_comm M]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ win.cost) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right hr (win.jet (t, x) ⟨ht, hx⟩).nonneg

variable [u.bank.Ready]
include a
omit win in
lemma volume : (u.bank.big 990)⁻¹ * R.s.L ^ 3 ≤ (u.bank.big 980)⁻¹ := by
  rw [a.reference.period]
  spend []

variable {φ : R3 → R3}

lemma version_line (hφ : SpatiallyPeriodic ∞ R.s.L φ) (b : bcNorm 2 φ ≤ 1) :
    LocalLine R.s.I r (u.bank.big 980)⁻¹ (fun t => samplePair R.s.L (w t) φ) := by
  intro t ht
  refine ⟨samplePair R.s.L (slope w t) φ, fun s hs hr => ?_⟩
  have c : Continuous (slope w t) :=
    ((win.smooth.continuous_fderiv (by decide)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  rw [← samplePair.smul, ← samplePair.sub _ (win.cont s) (win.cont t) hφ.continuous,
    ← samplePair.sub _ ((win.cont s).sub (win.cont t)) (c.const_smul _) hφ.continuous]
  apply le_trans (samplePair.bound a.reference.pos (win.taylor ht hs hr)
    (fun x _ => ((hφ.of_le (nat_le_infty 2)).norm_le a.reference.pos x).trans b))
  rw [mul_one, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (volume a) (abs_nonneg _)

omit win in
lemma wave_cx : CxPer ∞ R.s.L (ChamberPersistence.wave R.s R.f m) R.s.I :=
  a.played.wave_cx a.reference.toModel

lemma model_line [KernelTheory] (hφ : SpatiallyPeriodic ∞ R.s.L φ) (b : bcNorm 2 φ ≤ 1) :
    LocalLine R.s.I r (u.bank.big 980)⁻¹
      (fun t => samplePair R.s.L (ChamberPersistence.wave R.s R.f m t) φ) := by
  have hc : ChamberPersistence.Current R.s (ChamberPersistence.wave R.s R.f m) (flux R h m) :=
    a.played.current a.reference.toModel a.regular
  obtain ⟨J, c, d, e⟩ := hc
  -- Differentiate using J (the regular periodic wrapper coinciding
  -- with the desired flux throughout the box).
  have hc' : ChamberPersistence.Current R.s
    (ChamberPersistence.wave R.s R.f m) J := ⟨J, c, d, fun _ _ _ _ => rfl⟩
  refine .of_deriv (hc'.derivative a.reference.pos (wave_cx a) hφ) ?_
  intro s hs t ht hr
  rw [← samplePair.sub _ (c.slice s hs).continuous (c.slice t ht).continuous
    (contDiff_curl hφ.smooth (k := ∞) (by simp)).continuous]
  have f : ∀ x ∈ perBox R.s.L, ‖(J s - J t) x‖ ≤ (u.bank.big 990)⁻¹ := by
    intro x hx
    rw [Pi.sub_apply, e _ hs _ hx, e _ ht _ hx]
    exact win.frozen _ hs _ ht hr x hx
  have cost (x) : ‖Analysis.VectorCalculus.curl φ x‖ ≤ 3 :=
    (ChamberPersistence.curl_bound
      ((hφ.of_le (nat_le_infty 2)).bc a.reference.pos) (by decide) x).trans
      (mul_le_of_le_one_right (by norm_num) b)
  apply (samplePair.bound a.reference.pos f (fun x _ => cost x)).trans
  rw [a.reference.period]
  spend []

lemma small_moment (k) (hφ : SpatiallyPeriodic ∞ R.s.L φ) {t} (ht : t ∈ R.s.I) :
    |samplePair R.s.L ((ChamberPersistence.wave R.s R.f m - w) t) φ| ≤
      ((u.bank.big 980)⁻¹ + (u.bank.big 980)⁻¹) * r * bcNorm k φ := by
  refine ChamberPersistence.moment_size a.reference.pos (win.curl _ ht) hφ ?_
  rw [sq, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (((mul_le_mul_of_nonneg_right win.small (pow_nonneg a.reference.pos.le 3)).trans
      (volume a)).trans (le_add_of_nonneg_right (by spend []))) win.pos.le

lemma small_probe (hφ : SpatiallyPeriodic ∞ R.s.L φ) (b : bcNorm 2 φ ≤ 1)
    {t} (ht : t ∈ R.s.I) :
    |samplePair R.s.L ((ChamberPersistence.wave R.s R.f m - w) t) φ| ≤
      ((u.bank.big 980)⁻¹ + (u.bank.big 980)⁻¹) * r :=
  (win.small_moment a 2 hφ ht).trans
    (mul_le_of_le_one_right (mul_nonneg (by spend []) win.pos.le) b)

/-- This sup estimate, unlike the Lipschitz one, includes a factor r. -/
lemma measured {J} {E : Type} [NormedAddCommGroup E] {q : ℝ → E}
    (b : Rig.Measured R.s J (u.P 900) (ChamberPersistence.wave R.s R.f m - w) q)
    {t} (ht : t ∈ R.s.I) (hj : t ∈ J) : ‖q t‖ ≤ r := by
  obtain ⟨φ, hφ, e⟩ := b.size _ hj
  rw [e]
  refine (mul_le_mul_of_nonneg_left (le_of_abs_le (win.small_probe a (hφ.smooth _ ht)
    (hφ.bound _ ht) ht)) (u.P_pos _).le).trans ?_
  rw [← mul_assoc]
  change u.bank.a 900 * _ * r ≤ _
  exact mul_le_of_le_one_left win.pos.le (by spend [])

lemma readings (mme : R.Moments) {t} (ht : t ∈ R.s.I) :
    let v := ChamberPersistence.selfField R.s.L w
    let u := ChamberPersistence.selfField R.s.L (ChamberPersistence.wave R.s R.f m)
    ‖R.outward u t - R.outward v t‖ ≤ r ∧
      (t ∈ R.B.obs → ‖R.inward u false t - R.inward v false t‖ ≤ r) := by
  obtain ⟨i, o⟩ := mme (fun _ ht => ((wave_cx a).slice _ ht).continuous)
    (fun t _ => win.cont t)
  exact ⟨win.measured a o ht ht, win.measured a i ht⟩

variable [KernelTheory]

lemma tracks : ChamberPersistence.Tracks R.s
    (ChamberPersistence.wave R.s R.f m - w) (u.bank.big 970)⁻¹ := by
  -- The combined local-line tolerance d: the moment discrepancy
  -- already tests small even on the scale d*r.
  let d := (u.bank.big 980)⁻¹ + (u.bank.big 980)⁻¹
  have hd : 0 ≤ d := by spend []
  have bnd : 0 ≤ d * r := mul_nonneg hd win.pos.le
  refine ChamberPersistence.Tracks.of_fixed a.reference.pos
    (fun t ht => ((wave_cx a).slice t ht).continuous.sub (win.cont t))
    (fun _ ht _ hφ => win.small_moment a 1 hφ ht)
    (C := 4 * d) ?_ bnd (by positivity) ?_
  · intro φ hφ b s hs t ht
    have line := (win.model_line a hφ b).sub (win.version_line a hφ b)
    have e {t} (ht : t ∈ R.s.I) :=
      samplePair.sub R.s.L ((wave_cx a).slice t ht).continuous (win.cont t) hφ.continuous
    rw [Pi.sub_apply, Pi.sub_apply, e hs, e ht]
    refine line.lip hd win.pos win.fits ?_ hs ht
    intro t ht
    rw [Pi.sub_apply, ← e ht]
    exact win.small_probe a hφ b ht
  · apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left win.small hd) _)
    spend []

lemma matches_model (em : m = ChamberPersistence.model R.c R.f π h) : Match R π h w := by
  have model : Agree R h w (ChamberPersistence.wave R.s R.f m)
    (ChamberPersistence.incoming R.s R.f h m) (u.bank.big 970)⁻¹ :=
    ⟨fun _ ht _ ho => win.velocity _ ht _ (a.room ho), fun _ _ => win.cont _,
      fun t ht => ((wave_cx a).slice t ht).continuous, win.tracks a⟩
  refine ⟨by subst m; exact model, ?_⟩
  intro _ _ _ n s reel reads pairs target
  have ov := reads pairs target
  rw [← em] at ov
  have cost : (u.bank.small 980)⁻¹ + (u.bank.big 970)⁻¹ ≤ (u.bank.small 985)⁻¹ := by spend []
  have cont t ht := (reel.first.reg.slice t ht).continuous.const_smul s
  refine ⟨?_, model.regular, cont, ?_⟩
  · intro t ht x ho
    exact err_chain (ov.velocity _ ht x ho) (model.velocity _ ht x ho) cost
  · rw [← sub_add_sub_cancel (s • n.w₁) (ChamberPersistence.wave R.s R.f m) w]
    exact ov.moment.add model.moment (fun t ht => (cont t ht).sub (model.regular' t ht))
      (fun t ht => (model.regular' t ht).sub (model.regular t ht)) cost

end Window

end Moment

/-!
## Exact aperture representation

Obtain it at the model, via the aperture rescaling transfer.
Pass to versions using measurement: these smooth readings are
themselves vorticity moments. Here the rapid scale, not the D
fee, controls their difference.
-/

namespace Mirror

open ReturnCalibration Coupon

wvariable Geometry Awake PanelAir HarmonicTransfer.FarApart
variable [KernelTheory] [HarmFrame] [HarmColShift]
variable {c : Code} {π : Launch} (m : Mirror c π)
include m

lemma model_apertures : Apertures c (wave c π) := by
  have calls : Ev i, Read.Call (rig i) (π i) (wind c i) := by
    filter_upwards [Geometry.layout, Awake.persistent, m.impulse,
      PanelTest.tested (c := c), eventually_funded]
      with i g p a b funded
    exact ⟨Read.booth g p, a, b⟩
  unfold Apertures
  intro v T t ht
  let u i := Read.flash (rig i) (π i) (wind c i) (T i)
  have tune : Read.Tune u (estimate c t) 0 := {
    ni := ⟨fun i x => (u i (WithLp.toLp 2 x)).ofLp, fun X _ _ hx =>
      m.vel (X := fun i => WithLp.toLp 2 (X i)) ht hx⟩
    continuous := calls.mono fun _ a => (a.smooth _).continuous
    near hx := (m.vel ht hx).vNear le_rfl }
  obtain ⟨out, toward⟩ := Read.transfer calls ht.2 ht.1 tune
  exact ⟨out.zero, fun obs => (toward obs false).zero⟩

wvariable Aligned Scenery.Timed ReelClock.OK Auditory

lemma apertures {w} (hw : Version c w) : Apertures c w := by
  obtain ⟨r, rapid, window⟩ := m.window hw
  unfold Apertures
  intro v T t ht
  obtain ⟨o, j⟩ := m.model_apertures ht
  let u i := ChamberPersistence.selfField (rig i).s.L (wave c π i)
  have h : Ev i,
      ‖(rig i).outward (u i) (T i) - (rig i).outward (v i) (T i)‖ ≤ r i ∧
        (T i ∈ (rig i).B.obs →
          ‖(rig i).inward (u i) false (T i) - (rig i).inward (v i) false (T i)‖ ≤ r i) := by
    filter_upwards [window, ht.1, PanelTest.baseRun c m.impulse, Awake.rates, Auditory.moments]
      with i hw ht a ready moments
    obtain ⟨_, win⟩ := hw
    exact win.readings a moments ht
  constructor
  · apply o.congr_rapid
    refine rapid.mono (h.mono fun i e => ?_)
    rw [Pi.sub_apply, norm_sub_rev]
    exact e.1.trans (le_abs_self _)
  · intro obs
    apply (j obs).congr_rapid
    refine rapid.mono ((h.and obs).mono fun i e => ?_)
    rw [Pi.sub_apply, norm_sub_rev]
    exact (e.1.2 e.2).trans (le_abs_self _)

end Mirror

public theorem compared [KernelTheory] [NearlyInternal.ColKernelTheory]
    [HarmFrame] [HarmColShift] :
    WStep (HarmonicTransfer.FarApart Auditory Visits Geometry
      Awake ReelClock.OK Scenery.Timed Aligned PanelAir
      Minted Cargo.Afloat Cast.Schedule Setting ReturnCalibration.SmallCoins)
      (: Compared) := by
  filter_upwards
  intros
  refine ⟨fun c => (reflection c).1, ?_, ?_⟩
  · intro c w hw
    obtain ⟨Z, hz⟩ := exists_represents (ReturnCalibration.Coins.bid c)
    obtain ⟨sz, issue⟩ := (reflection c).2 hz
    have k : Ev i, ∃ k, (rig i).Visit (Z i) k 1 := by
      filter_upwards [Visits.slots, sz] with i seats ok
      obtain ⟨_, _, _, av⟩ := seats.available
      obtain ⟨k, v, _⟩ := av _ ok
      exact ⟨k, v⟩
    obtain ⟨_, hv⟩ := holds_exists.mp k
    obtain ⟨_, _, m⟩ := issue (r := fun _ => 1) hv
    exact ⟨m.feeds hw, m.apertures hw⟩
  intro c w Z hw hz
  obtain ⟨sz, issue⟩ := (reflection c).2 hz
  refine holds_and.mpr ⟨sz, ?_⟩
  refine holds_all.mpr fun k => holds_all.mpr fun r => holds_imp.mpr fun hr => ?_
  obtain ⟨π, q, m⟩ := issue hr
  obtain ⟨r, -, win⟩ := m.window hw
  filter_upwards [q, win, PanelTest.baseRun c m.impulse, Awake.rates] with i hq win a ready
  obtain ⟨_, win⟩ := win
  exact ⟨π i, hq, win.matches_model a rfl⟩

end PressureFeedback.LocalControl.Cal

end

end OAI.MathematicalPhysics.NavierStokes
