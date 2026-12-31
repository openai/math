module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.ChamberPersistenceFilm
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Ball
import OAI.Analysis.BoundedVariation.OperatorPairing

/-!
# Wind tests, physical current, wind proxies

Several complements to the feedback calculus in Film. Mostly still
at the level of a nominal geometry (`scene : RN.Model ...`).
Also set up the stronger assumptions (`Panel`) for the persistence
proof and the BRC (right continuous) variants of the tests.

* Null and standard tests.
* Curl-current equation in physical coordinates for regular winds;
  action on moments.
* Response to measurable gusts, including comparison via time primitives
  and proxy credentials.
-/

open OAI.Analysis.BoundedVariation OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPersistence

open ChamberPackets Set _root_.MeasureTheory Chamber
open ChamberPackets.VX (Schedule Movie Loadout)
open ChamberPackets.RN (Wind)
open scoped ContDiff FastVector

section

/-! ## The internal setting -/

variable {p : CostBounds} (s : Schedule) (c : Camera p) (f : Staff)

/-- Conditions on the chamber assumed for proving persistence.
Includes in particular the coercion test used for packet return. -/
structure Panel : Prop extends RN.Stage s c f, Reference s c f where
  coerces : Cargo.Coerces c f

/-! ## BRC version of incoming prices -/

/-- BRC version of `TestWind` (right continuous in time). -/
structure TestWindR (p : CostBounds) (s : Schedule) (h : Wind) : Prop where
  regular : CxRPer ∞ s.L h s.I
  gevrey : GevreyBound p.S s h (p.a 859)

/-- BRC version of `Target`, also reducing the buffer (for sampling). -/
structure TargetR (b : Load) (h : Wind) : Prop where
  model : TestWindR p s h
  visc : ∀ t ∈ s.I, |b.ν t * p.V ^ 2| ≤ p.a 859
  speed : ∀ t ∈ s.I, |b.σ t| ≤ VX.small (W p)
  ambient : VX.SpaceCost s c f 0 (b.H - h) (VX.small (W p))

def ReadsR (l : Loadout) (R : Entry.Register) (n : Movie) : Prop :=
  ∀ ⦃r π h⦄, Pairs c R r π → TargetR s c f (r • l.A₁) h →
    Overlay s c f (r • n.w₁) (r • first s l n) h (model c f π h)

end

/-!
## Elementary facts on moments and tests

`Tracks.of_fixed`: for the Lipschitz estimate one can use fixed tests,
provided one has sizes in terms of $C^1$ test norms.
-/

section

lemma curl_bound {f : R3 → R3} {k : ℕ} (hf : BoundedContDiff k f) (hk : 1 ≤ k) (x) :
    ‖curl f x‖ ≤ 3 * bcNorm k f := by
  have hd := (hf.everywhere x).fderiv_le one_pos hk
  rw [div_one] at hd
  refine (curl_op.norm_le f x).trans ((Finset.sum_le_sum (g := fun _ => bcNorm k f)
    (fun i _ => ?_)).trans (by simp))
  rw [one_mul]
  exact (norm_partialDeriv_le i).trans hd

variable {L : ℝ} {f φ : R3 → R3}

lemma moment_switch (hL : 0 < L) (hf : SpatiallyPeriodic ∞ L f) (hφ : SpatiallyPeriodic ∞ L φ) :
    samplePair L (curl f) φ = samplePair L f (curl φ) :=
  samplePair.curl_adj hL (hf.smooth.of_le (by decide))
    (hφ.smooth.of_le (by decide)) hf.per hφ.per

lemma moment_size (hL : 0 < L) {A B : ℝ} {k : ℕ}
    (hf : ∀ x ∈ perBox L, ‖f x‖ ≤ A) (hφ : SpatiallyPeriodic ∞ L φ) (cost : A * L ^ 3 ≤ B) :
    |samplePair L f φ| ≤ B * bcNorm k φ := by
  have bound := (hφ.of_le (nat_le_infty k)).norm_le hL
  apply (samplePair.bound hL hf (fun x _ => bound x)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right cost ((norm_nonneg _).trans (bound 0))

variable {s : Schedule} {w z : Wind} {B C D : ℝ}

lemma Tracks.add (hw : Tracks s w B) (hz : Tracks s z C)
    (cw : ∀ t ∈ s.I, Continuous (w t)) (cz : ∀ t ∈ s.I, Continuous (z t))
    (cost : B + C ≤ D) :
    Tracks s (w + z) D where
  size φ h t ht := by
    rw [Pi.add_apply, samplePair.add _ (cw _ ht) (cz _ ht) (h.smooth _ ht).continuous]
    exact (abs_add_le ..).trans ((add_le_add (hw.size _ h _ ht) (hz.size _ h _ ht)).trans cost)
  lip φ h t ht u hu := by
    rw [Pi.add_apply, Pi.add_apply, samplePair.add _ (cw _ ht) (cz _ ht) (h.smooth _ ht).continuous,
      samplePair.add _ (cw _ hu) (cz _ hu) (h.smooth _ hu).continuous, add_sub_add_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right cost (abs_nonneg _))
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add (hw.lip _ h _ ht _ hu) (hz.lip _ h _ ht _ hu))

lemma Tracks.of_fixed (hL : 0 < s.L) (cw : ∀ t ∈ s.I, Continuous (w t))
    (size : ∀ t ∈ s.I, ∀ φ, SpatiallyPeriodic ∞ s.L φ → |samplePair s.L (w t) φ| ≤ B * bcNorm 1 φ)
    (lip : ∀ φ, SpatiallyPeriodic ∞ s.L φ → bcNorm 2 φ ≤ 1 → ∀ t ∈ s.I, ∀ u ∈ s.I,
      |samplePair s.L (w t) φ - samplePair s.L (w u) φ| ≤ C * |t - u|)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (cost : B + C ≤ D) :
    Tracks s w D where
  size φ h t ht := calc
    _ ≤ B * bcNorm 1 (φ t) := size _ ht _ (h.smooth _ ht)
    _ ≤ B := mul_le_of_le_one_right hB
      ((((h.smooth _ ht).of_le (nat_le_infty 2)).bcNorm_mono hL (by decide)).trans (h.bound _ ht))
    _ ≤ D := (le_add_of_nonneg_right hC).trans cost
  lip φ h t ht u hu := by
    apply le_trans _ (mul_le_mul_of_nonneg_right cost (abs_nonneg _))
    rw [add_mul]
    have ht' := h.smooth _ ht
    have hu' := h.smooth _ hu
    apply (abs_sub_le _ (samplePair s.L (w t) (φ u)) _).trans
    refine add_le_add ?_ (lip _ hu' (h.bound _ hu) _ ht _ hu)
    rw [← samplePair.sub_right _ (cw _ ht) ht'.continuous hu'.continuous]
    exact (size _ ht _ (ht'.sub hu')).trans
      (mul_le_mul_of_nonneg_left (h.varies _ ht _ hu) hB)

end

open Function Metric
open scoped FastPacket

/-! ## Null tests; standard load and pure wind variations

This section includes user-facing examples to demonstrate the
admissibility hypotheses of persistence: one may use zero impulse;
standard weather; and pure wind variation for a test wind with zero
divergence. The latter qualifies for the model comparison too
(at first order with scale one, with e.g. straight launch).
-/

section

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} (scene : RN.Model s c f)

variable {h : Wind} {D : ℝ}

lemma Climate.zero : Climate s 0 := fun _ => .zero

lemma Aboard.zero : Aboard c 0 := by simp [Aboard]

section
variable [p.Ready]

lemma Impulse.zero : Impulse c 0 where
  price := .zero' (by spend [])
  wall := fun _ _ _ => rfl
  curl := by rw [curl_op.zero]; exact .zero' (by spend [])

lemma TestWind.zero : TestWind p s 0 :=
  ⟨.zero, .zero (by spend [])⟩

lemma TestWind.proxy (hh : TestWind p s h) (hr : CxRPer ∞ s.L h s.I)
    {u} (hu : u ∈ Icc (p.a 998) (p.x 1)) : Proxy p s h u h where
  regular := hr
  size t ht x := ((hh.gevrey t ht 0 x trivial).norm_le).trans (by spend [])
  voucher := hu
  close _ _ := by
    simp only [sub_self, intervalIntegral.integral_zero]
    exact JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero.weaken (by positivity)) univ_nonempty

lemma Proxy.zero {u} (hu : u ∈ Icc (p.a 998) (p.x 1)) : Proxy p s 0 u 0 :=
  TestWind.zero.proxy .zero hu

variable {k : ℕ}

/-- Use the Gevrey field itself in the cost decomposition, with zero remainder. -/
lemma Cost.of_gevreyBound
    (hh : GevreyBound p.S s h D) (hc : Climate s h) (hd : 0 ≤ D) : Cost s c f k h D :=
  ⟨_, hc, hh,
    fun _ _ => by rw [sub_self]; exact fun _ _ => JetBoundAt.zero.weaken hd,
    fun _ _ => by
      rw [sub_self]; exact fun _ _ => JetBoundAt.zero.weaken (add_nonneg hd (by spend [])),
    fun _ _ _ _ => by rw [sub_self, norm_zero]; spend []⟩

lemma Cost.zero (hd : 0 ≤ D) : Cost s c f k 0 D :=
  Cost.of_gevreyBound (VX.GevreyBound.zero hd) .zero hd
end

lemma climate (hL : 0 < s.L) (hh : CxRPer ∞ s.L h s.I) : Climate s h :=
  fun _ => (hh.of_le (nat_le_infty _)).measPer hL measurableSet_Icc

lemma TestWindR.test (hh : TestWindR p s h) (hL : 0 < s.L) : TestWind p s h :=
  ⟨climate hL hh.regular, hh.gevrey⟩

/-- Default load: reference ambient, full speed. -/
def standard (p : CostBounds) (s : Schedule) : Load :=
  ⟨fun _ => (p.V ^ 2)⁻¹, fun _ => 1, s.H⟩

/-- Pure wind variation. -/
def pureWind (h : Wind) : Load := ⟨0, 0, h⟩

section
variable [p.Ready]

lemma small_nonneg : 0 ≤ VX.small (W p) := by unfold VX.small W; spend []

lemma Reference.standard (hr : Reference s c f) :
    Weather s c f (standard p s) where
  toProper := ⟨.const _, .const _, climate hr.pos hr.ambient, hr.div⟩
  visc _ _ := by
    change |(p.V ^ 2)⁻¹ * _ - 1| ≤ _
    rw [inv_mul_cancel₀ (by spend []), sub_self, abs_zero]
    exact small_nonneg
  speed _ _ := by change |(1 : ℝ) - 1| ≤ _; rw [sub_self, abs_zero]; exact small_nonneg
  ambient := by change Cost _ _ _ _ (s.H - s.H) _; rw [sub_self]; exact .zero small_nonneg

lemma TestWind.variation (hh : TestWind p s h) (hd : ∀ t ∈ s.I, coordDivergence (h t) = 0) :
    Variation s c f (pureWind h) where
  toProper := ⟨.const _, .const _, hh.climate, hd⟩
  visc _ _ := by change |(0 : ℝ)| ≤ _; rw [abs_zero]; spend []
  speed _ _ := by change |(0 : ℝ)| ≤ _; rw [abs_zero]; spend []
  ambient := Cost.of_gevreyBound (hh.gevrey.weaken (by spend [])) hh.climate (by spend [])

lemma TestWind.target (hh : TestWind p s h) : Target s c f (pureWind h) h where
  model := hh
  visc _ _ := by change |0 * _| ≤ _; rw [zero_mul, abs_zero]; spend []
  speed _ _ := by change |(0 : ℝ)| ≤ _; rw [abs_zero]; exact small_nonneg
  ambient := by change Cost _ _ _ _ (h - h) _; rw [sub_self]; exact .zero small_nonneg

lemma Variation.zero : Variation s c f 0 :=
  TestWind.zero.variation (fun _ _ => coordDivergence_op.zero)
end

/-! ## Current equation in physical space -/

/-- Periodic current, with specified value on the period box. -/
def Current (s : Schedule) (w g : Wind) :=
  ∃ J, CxRPer ∞ s.L J s.I ∧ HasDtR w (RN.rot J) s.I ∧
    ∀ t ∈ s.I, ∀ x ∈ perBox s.L, J t x = g t x

include scene
variable [p.Ready]

private lemma carried_current {b j w g : Wind}
    (hb : Strip c b) (hj : Strip c j) (hv : ∀ t, coordDivergence (b t) = 0)
    (hd : HasDtR b (RN.rot j) s.I)
    (hw : ∀ t, w t = periodize s.L (carry (f.Y₀ t) (b t)))
    (he : ∀ t ∈ s.I, ∀ x ∈ perBox s.L,
      cross (transport f t x) (carry (f.Y₀ t) (b t) x) + Cargo.place f j t x = g t x) :
    Current s w g := by
  rw [funext hw]
  let i := RN.drive f.Y₀ f.Yt₀ b
  have hi : Strip c i := ⟨scene.moves.good_drive scene.good_t hb.good, hb.compact.drive _ _⟩
  let J := Cargo.place f (i + j)
  have room := (hi.add hj).place_room scene
  have hg := Good.periodize ((hi.add hj).place_good scene) scene.pos (tiny_room scene) room
  refine ⟨fun t => periodize s.L (J t),
    (CxROn.cxRPer (hg.cxROn.mono (subset_univ _) subset_rfl)
      scene.pos fun _ _ => isPer_periodize _ _),
    HasDtR.periodize_current (scene.moves.dt_carry_current scene.good_t scene.motion ordConnected_Icc
      hb.good hv hj.good hd) scene.pos (tiny_room scene)
        (fun t _ => (hb.carry_support scene t).trans (work_room scene t))
        (fun t _ => room t), ?_⟩
  intro t ht x hx
  change periodize s.L (Cargo.place f (i + j) t) x = _
  rw [(periodize_eventuallyEq scene.pos (tiny_room scene) (room t) hx).eq_of_nhds,
    place_add, Pi.add_apply, Pi.add_apply]
  unfold i
  rw [Cargo.place, scene.moves.drive_eq, scene.moves.placed_pullOne]
  exact he t ht x hx

lemma base_current : Current s s.w (RN.wedge (transport f) s.w) := by
  apply carried_current scene (launch_strip scene) Strip.zero (fun _ => scene.woven.closed)
    _ scene.w
  · intro t _ x hx
    rw [place_zero, RN.wedge, omega_box scene hx]
    exact add_zero _
  · rw [RN.rot_zero]; exact fun _ => HasDerivR.const _ _

lemma Played.current [KernelTheory] {π m}
    (hm : Played c f π h m) (hh : CxRPer ∞ s.L h s.I) :
    Current s (wave s f m) (RN.wedge (transport f) (wave s f m) +
      RN.wedge (incoming s f h m) s.w) := by
  have hd := hm.strip.drive scene (RN.good_run scene.ab (hh.cxROn scene.pos))
  apply carried_current scene hm.strip.rot hd _
    (HasDtR.rot (hm.hasDtR_run scene hh) hm.good hd.good ordConnected_Icc)
  · intro t; rw [wave, hm.strip.zeta_eq scene]
  · intro t ht x hx
    rw [← hm.strip.zeta_eq scene, place_drive scene]
    simp only [Pi.add_apply, RN.wedge, hm.strip.wave_box scene hx, omega_box scene hx]
    by_cases hw : castle f t x = 0
    · simp [hw]
    have hsmall := mem_closedBall_zero_iff.mp (castle_room scene t hw)
    rw [hm.strip.whole scene (hsmall.trans (by linarith [scene.pos]))]
    simp [inviscid, induced, RN.run, clip_eq ht]
  · intro t; exact funext fun x => coordDivergence_curl
      ((hm.good.smooth t).contDiffAt.of_le (by decide))

omit scene [p.Ready]
open scoped FastVorticity
variable {w g : Wind} {φ : R3 → R3}

lemma derivative_moment (hL : 0 < s.L) (hw : CxPer ∞ s.L w s.I)
    (hg : CxRPer ∞ s.L g s.I) (hd : HasDtR w g s.I) (hφ : SpatiallyPeriodic ∞ s.L φ) :
    HasDerivR (fun t => samplePair s.L (w t) φ) (fun t => samplePair s.L (g t) φ) s.I :=
  samplePair.time_left hL (hw.of_le (by simp)) (hg.of_le (by simp)) hd (hφ.of_le (by simp))

lemma Current.derivative (h : Current s w g)
    (hL : 0 < s.L) (hw : CxPer ∞ s.L w s.I) (hφ : SpatiallyPeriodic ∞ s.L φ) :
    HasDerivR (fun t => samplePair s.L (w t) φ) (fun t => samplePair s.L (g t) (curl φ)) s.I := by
  obtain ⟨J, hJ, hd, he⟩ := h
  refine (derivative_moment hL hw (hJ.lin hL .curl (by decide)) hd hφ).congr
    (eqOn_refl ..) fun t ht => ?_
  have h1 := hJ.slice t ht
  exact (setIntegral_congr_fun (measurableSet_perBox _) (fun x hx => by rw [he t ht x hx])).trans
    (moment_switch hL h1 hφ).symm

end

/-!
## Measurable gust and wind proxies

One part of the impulse current is a gust, linear in the input
wind (rather than the response). We must allow replacing the input
by an auxiliary wind; only a **primitive** in time needs to agree
accurately (through first derivatives). Use a simple integration by
parts estimate along the moving chart. Works for measurable histories.
-/

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} (scene : RN.Model s c f)

variable {x : R3} {t u : ℝ} {h : Wind}
open scoped FastVorticity

private def sweep (f : Staff) (x : R3) (t : ℝ) : BUC 1 R3 R3 →L[ℝ] R3 :=
  ((crossCLM ℝ).flip (f.launch x)).comp <|
    (f.F₀ t x).inverse.comp (BUC.evalCLM ℝ (f.Y₀ t x))

private lemma sweep_eq (f : Staff) (x t w) :
    sweep f x t w = cross ((f.F₀ t x).inverse (w (f.Y₀ t x))) (f.launch x) := rfl

include scene

lemma Y_lip (hx : x ∈ c.work) (ht : t ∈ s.I) (hu : u ∈ s.I) :
    ‖f.Y₀ t x - f.Y₀ u x‖ ≤ p.a 879 * |t - u| :=
  HasDerivR.norm_sub (scene.motion x) (fun _ _ => (Yt_jet scene _ _ hx).norm_le) ht hu

lemma F_lip (hx : x ∈ c.work) (ht : t ∈ s.I) (hu : u ∈ s.I) :
    ‖f.F₀ t x - f.F₀ u x‖ ≤ p.a 879 * |t - u| := by
  refine HasDerivR.norm_sub
    (HasDtR.dx scene.motion scene.moves.good scene.good_t ordConnected_Icc x) (fun r _ => ?_) ht hu
  simpa [RN.dx] using (((Yt_jet scene r _ hx).order
    (show 0 + 1 ≤ _ by decide)).fderiv one_pos).norm_le

variable [p.Ready]

lemma F_inv_lip (hx : x ∈ c.work) (ht : t ∈ s.I) (hu : u ∈ s.I) :
    ‖(f.F₀ t x).inverse - (f.F₀ u x).inverse‖ ≤ p.a 880 * |t - u| := by
  have e : (f.F₀ t x).inverse - (f.F₀ u x).inverse =
      (f.F₀ t x).inverse * (f.F₀ u x - f.F₀ t x) * (f.F₀ u x).inverse := by
    rw [mul_sub, mat_inverse_mul (F_det_ne scene _ _), sub_mul, mul_assoc,
      mat_mul_inverse (F_det_ne scene _ _), mul_one, one_mul]
  rw [e]
  have h := F_lip scene hx hu ht
  rw [abs_sub_comm] at h
  exact (norm_mul_le_of_le (norm_mul_le_of_le (F_inv_bound scene t hx) h)
    (F_inv_bound scene u hx)).trans (by spend [])

private lemma sweep_bound (x t) : ‖sweep f x t‖ ≤ p.a 881 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by spend [])
  intro w
  rw [sweep_eq]
  by_cases hz : f.launch x = 0
  · rw [hz, cross_zero_right, norm_zero]; spend []
  have hx := (launch_strip scene).work scene t hz
  apply (norm_cross_le ..).trans
  refine (mul_le_mul ((ContinuousLinearMap.le_opNorm_of_le _ (w.norm_apply_le _)))
    (scene.woven.jet _ trivial).norm_le (norm_nonneg _) (by positivity)).trans ?_
  spend [F_inv_bound scene t hx]

private lemma sweep_lip (x) (ht : t ∈ s.I) (hu : u ∈ s.I) :
    ‖sweep f x t - sweep f x u‖ ≤ p.a 881 * |t - u| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by spend [])
  intro w
  rw [sub_apply, sweep_eq, sweep_eq, ← cross_sub_left]
  by_cases hz : f.launch x = 0
  · rw [hz, cross_zero_right, norm_zero]; spend []
  have hx := (launch_strip scene).work scene t hz
  have hw : ‖w (f.Y₀ t x) - w (f.Y₀ u x)‖ ≤ ‖w‖ * ‖f.Y₀ t x - f.Y₀ u x‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => w.contDiff.differentiable (by decide) _) (fun y _ => ?_) trivial trivial
    simpa using (w.jetOn.fderiv (k := 0) one_pos y trivial).norm_le
  apply (norm_cross_le ..).trans
  refine (mul_le_mul (norm_sub_le_norm_sub_add_norm_sub _ ((f.F₀ t x).inverse
    (w (f.Y₀ u x))) _) (scene.woven.jet _ trivial).norm_le (norm_nonneg _) (by positivity)).trans ?_
  rw [← map_sub, ← sub_apply]
  refine (mul_le_mul_of_nonneg_right (add_le_add (ContinuousLinearMap.le_opNorm_of_le _ hw)
    (ContinuousLinearMap.le_opNorm_of_le _ (w.norm_apply_le _))) (by spend [])).trans ?_
  spend [Y_lip scene hx ht hu, F_inv_bound scene t hx, F_inv_lip scene hx ht hu]

private lemma swept_hist {w : ℝ → BUC 1 R3 R3} (hw : HistOn w s.I) (x) :
    HistOn (fun t => sweep f x t (w t)) s.I := by
  refine HistOn.bilin (f := sweep f x) ?_ hw (ContinuousLinearMap.id ℝ _)
  apply HistOn.of_continuousOn _ isCompact_Icc
  apply LipschitzOnWith.continuousOn (K := ⟨p.a 881, by spend []⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  rw [dist_eq_norm, Real.dist_eq]
  exact sweep_lip scene x ht hu

lemma Climate.gust_hist (hh : Climate s h) (x) : HistOn (gust f h · x) s.I := by
  obtain ⟨w, hw, he⟩ := (hh 1).exists_buc scene.pos measurableSet_Icc
  refine (swept_hist scene hw x).congr measurableSet_Icc fun t ht => ?_
  beta_reduce
  rw [gust_eq, sweep_eq, he _ ht]

lemma Climate.gust_reelable (hh : Climate s h) : Reelable f.a f.b (gust f h) := by
  rw [scene.a, scene.b]
  exact fun x => (hh.gust_hist scene x).intervalIntegrable scene.ab

omit scene [p.Ready] in
lemma Climate.sub {g} (hh : Climate s h) (hg : Climate s g) (hL : 0 < s.L) :
    Climate s (h - g) :=
  fun k => (hh k).sub (hg k) hL

lemma Climate.gust_small (hh : Climate s h) {D : ℝ}
    (hp : ∀ t ∈ s.I, bcNorm 1 (fun x => ∫ u in s.a..t, h u x) ≤ D)
    (t x) :
    ‖prim f.a f.b (gust f h) t x‖ ≤ p.a 882 * D := by
  obtain ⟨w, hw, he⟩ := (hh 1).exists_buc scene.pos measurableSet_Icc
  rw [scene.a, scene.b, prim]
  suffices ∀ b ∈ s.I, ‖∫ u in s.a..b, gust f h u x‖ ≤ p.a 882 * D from
    this _ (clip_mem scene.ab _)
  have bound (u) (hu : u ∈ s.I) : ‖∫ v in s.a..u, w v‖ ≤ D := by
    change bcNorm _ _ ≤ _
    convert hp _ hu using 2
    funext x
    have hi := (hw.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable hu.1
    exact ((BUC.evalCLM ℝ x).intervalIntegral_comp_comm hi).symm.trans
      (intervalIntegral.integral_congr fun v hv =>
        congrFun (he _ (uIcc_subset_Icc (left_mem_Icc.mpr scene.ab) hu hv)) _)
  intro b hb
  have hsub : Icc s.a b ⊆ s.I := Icc_subset_Icc_right hb.2
  rw [intervalIntegral.integral_congr (g := fun u => sweep f x u (w u)) (fun u hu => by
    beta_reduce
    rw [sweep_eq, he _ (uIcc_subset_Icc (left_mem_Icc.mpr scene.ab) hb hu), gust_eq])]
  have sweepBV := VarTest.of_lip (a := s.a) (b := b)
    (fun _ hr _ hv => sweep_lip scene x (hsub hr) (hsub hv))
  refine (sweepBV.bound hb.1 ((hw.mono hsub).intervalIntegrable hb.1)
    (fun _ hu => bound _ (hsub hu))).trans ?_
  rw [← mul_sub]
  have len : b - s.a ≤ 2 := sub_le_self _ (scene.a ▸ scene.woven.start) |>.trans
    (hb.2.trans (scene.b ▸ scene.woven.stop))
  spend [len, sweep_bound scene x b, bound _ hb]

lemma source_sub {g} (hh : Climate s h) (hg : Climate s g) (π) :
    source f π h - source f π g = prim f.a f.b (gust f (h - g)) := by
  rw [source, source, add_sub_add_left_eq_sub, gust_sub,
    (hh.gust_reelable scene).prim_sub (hg.gust_reelable scene) scene.woven.duration.le]

lemma source_error {g} (hh : Climate s h) (hg : Climate s g) {D : ℝ}
    (hp : ∀ t ∈ s.I, bcNorm 1 (fun x => ∫ u in s.a..t, h u x - g u x) ≤ D)
    (π t x) :
    ‖source f π h t x - source f π g t x‖ ≤ p.a 882 * D := by
  change ‖(source f π h - source f π g) t x‖ ≤ _
  rw [source_sub scene hh hg]
  exact (hh.sub hg scene.pos).gust_small scene hp t x

/-- Read a pilot test for `g` from the price and support checks,
an approximate equation driven by `h`, and agreement of the right
hand sides after time integration of the gusts. -/
lemma loaded [KernelTheory] {m π w} (hw : p.a 997 ≤ w)
    (hm : Strip c m)
    (res : ∀ t x, ‖(residual f m - source f π h) t x‖ ≤ (w ^ 20)⁻¹)
    (price : ∃ σ : Slot, σ.Ok ∧ Ball c 2 σ m (p.a 918))
    (support : ∀ t, support (m t) ⊆ c.e '' Cargo.cabins c 10)
    {g : Wind} (hg : Climate s g)
    (size : ∀ t ∈ s.I, ∀ x, ‖g t x‖ ≤ p.a 955)
    (close : ∀ t x, ‖source f π h t x - source f π g t x‖ ≤ p.a 882 * (w ^ 20)⁻¹) :
    Cargo.Loaded c f w π g m := by
  refine ⟨hw, fun t ht => size t (scene.span ▸ ht), price, support, ?_⟩
  intro t ht x _
  have hgr := hg.gust_reelable scene
  refine ⟨_, (hm.drive_reelable scene hgr).thru ht x, fun _ _ => ?_, ?_⟩
  · rw [sub_self, norm_zero]
    positivity
  suffices ‖(residual f m - source f π g) t x‖ ≤ (w ^ 10)⁻¹ from by
    rw [← hm.deviation scene hgr, Pi.sub_apply, Pi.sub_apply, prim, clip_eq ht] at this
    exact this
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add (res t x) (close t x)).trans (by spend [hw]))

end PressureFeedback.ChamberPersistence

end

end OAI.MathematicalPhysics.NavierStokes
