module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Return
public import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Wave
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.LiftOfSolution
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Transfers of the clock estimates

For φ, warp, and reading via warp after ψ (the `child` operator).

* `Dial.OK.smooth_pathExtensionBound`: criterion via smooth bounds on slightly
  larger widths. This also converts baseline data from Paper II.
* `Dial.OK.warp_pathExtensionBound_calm`: reading after warp, given the input
  history only through the shorter (`calm`) clock.
* `Dial.OK.of_band`, `.child_band`: to and from the full-line
  beacon-width sheet. To stretch a command supported in the regular
  window to its place at the beacon (and set it to zero off that
  image), just use `child`. See `child_{support,phi_of_support}`
  in `Return`.

Then the inward and outward port transfers (`Transfers`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace PressureFeedback.Ports

open Analysis.AsymptoticField MovingDomain HarmonicTransfer Slot Set
open scoped FastNormed FastCol

namespace Dial.OK

open Filter Topology

variable [Scale] [Params] [FarApart] {d : Dial} (hd : d.OK)
include hd

omit [FarApart] in
theorem eventually_same (t) : ∀ᶠ s in 𝓝 t, d.clock.same t s :=
  mem_of_superset (Metric.closedBall_mem_nhds t (hd.span_pos t))
    (fun _ hs => by rw [Metric.mem_closedBall, dist_eq_norm] at hs; exact hs)

theorem deriv_support {V : Type} [NormedAddCommGroup V] [NormedSpace 𝓡 V]
    {f : 𝓡 → V} (hf : EqOn f 0 (hours \ d.window)) :
    EqOn (deriv f) 0 (hours \ d.window) := by
  intro t ht
  have h : f =ᶠ[𝓝 t] 0 :=
    (hd.eventually_same t).mono fun _ hs =>
      hf ⟨hd.same_hours ht.1 hs, (hd.same_window hs).not.mpr ht.2⟩
  rw [h.deriv_eq, deriv_zero]

end Dial.OK

variable [Scale]
variable {V : Type} {V₀ : ℕ → Type}
  [Model V V₀] [NormedAddCommGroup V] [NormedSpace 𝓡 V]
  {f g : 𝓡 → V} {A B : ℝ} {t : 𝓡}

/-- Reading via day-dependent affine charts. -/
private structure Read (c' c : Clock) (f g : 𝓡 → V) (B : ℝ) : Prop where
  ni : NearlyInternalOn g c.dom
  bound : 1 ≤ B
  chart : ∀ t ∈ c.dom, ∃ s ∈ c'.dom, ∃ m : 𝓡, ‖m‖ ≤ B ∧
    (∀ w ∈ c.width t, w * m ∈ c'.width s) ∧
    ∀ x, c.same t x → g x = f (s + (x - t) * m)

private theorem affine (s t w m a : 𝓡) :
    s + (t + a * w - t) * m = s + a * (w * m) := by rw [add_sub_cancel_left, mul_assoc]

private theorem Read.loan {c' c} (h : Read c' c f g B) (hc' : c'.OK) (hc : c.OK)
    (hf : LineExtensionBound c' f A) :
    LineExtensionBound c g A := by
  refine .of_clock hc hf.nonneg h.ni fun t ht w hw => ?_
  obtain ⟨s, hs, m, -, hm, he⟩ := h.chart t ht
  refine (hf.clock_fare hc' hs (hm w hw)).congr fun a ha => ?_
  rw [he _ (hc.same_slit ht hw ha), affine]

open Filter Topology

private theorem Read.hist [ModelVectorSpace V V₀] [FiniteDimensional 𝓡 V]
    {c' c} (h : Read c' c f g B) (hc' : c'.OK) (hc : c.OK)
    (hf : PathExtensionBound c' f A) :
    PathExtensionBound c g (B * A) := by
  have hv := (h.loan hc' hc hf.val).mono (le_mul_of_one_le_left hf.nonneg h.bound)
  refine ⟨hv, .of_clock hc hv.nonneg (hv.filed.deriv_clock hc).ni fun t ht w hw => ?_⟩
  obtain ⟨s, hs, m, hb, hm, he⟩ := h.chart t ht
  refine (((LineExtensionBound.const _ m).mono hb).smul
    (hf.dot.clock_fare hc' hs (hm w hw))).congr fun a ha => ?_
  let r (x : 𝓡) := s + (x - t) * m
  have hr : HasDerivAt r m (t + a * w) := by
    simpa only [one_mul] using! (((hasDerivAt_id' (t + a * w)).sub_const t).mul_const m).const_add s
  have hu : r (t + a * w) ∈ c'.dom := by
    unfold r; rw [affine]
    exact hc'.mem hs (hc'.same_slit hs (hm w hw) ha)
  have he' : g =ᶠ[𝓝 (t + a * w)] f ∘ r :=
    let hz := hc.same_slit ht hw ha
    (hc.same_nhds (hc.mem ht hz)).mono fun _ hx => he _ (hc.trans ht hz hx)
  simpa only [r, affine] using
    ((((hf.diff hc' hu).hasDerivAt.scomp _ hr).congr_of_eventuallyEq he').deriv)

namespace Dial.OK

variable [Params] [FarApart] {d : Dial} (hd : d.OK)
include hd

/-! ## φ -/

private theorem phi_read {D} (m : MapsTo phi hours D)
    (hf : LineExtensionBound (d.clock.restrict D) f A) :
    Read (d.clock.restrict D) d.clock f (fun t => f (phi t)) 1 := by
  refine ⟨hf.ni.comp (regular_phi.ni.mono (subset_univ _)) m, le_rfl,
    fun t ht => ⟨_, m ht, (Nscl ^ 2)⁻¹, by trop [], fun w hw => ?_, fun x _ => ?_⟩⟩
  · rw [← div_eq_mul_inv]
    exact hd.phi_width hw
  · rw [← div_eq_mul_inv, ← phi_sub_phi, add_sub_cancel]

theorem phi_lineExtensionBound (hf : LineExtensionBound d.clock f A) :
    LineExtensionBound d.clock (fun t => f (phi t)) A :=
  (hd.phi_read phi_hours hf).loan hd.clock hd.clock hf

variable [ModelVectorSpace V V₀] [FiniteDimensional 𝓡 V]

theorem phi_pathExtensionBound_of {D} (k : (d.clock.restrict D).OK) (maps : MapsTo phi hours D)
    (hf : PathExtensionBound (d.clock.restrict D) f A) :
    PathExtensionBound d.clock (fun t => f (phi t)) A := by
  simpa only [one_mul] using (hd.phi_read maps hf.val).hist k hd.clock hf

theorem phi_pathExtensionBound (hf : PathExtensionBound d.clock f A) :
    PathExtensionBound d.clock (fun t => f (phi t)) A :=
  hd.phi_pathExtensionBound_of (D := hours) hd.clock phi_hours hf

/-! ## Smooth bounds imply history bounds -/

/-- On default widths we can always use jets on the full day span;
on sharp widths we need jets a bit larger. -/
private theorem ray_jet {w} (hf : RegularOn f hours) (ht : t ∈ hours)
    (hw : w ∈ d.width t) (hB : ‖w‖ < B)
    (hj : ∀ s, d.clock.same t s → JetBound {v | ‖v‖ ≤ B} f s A) :
    Fare (fun a => f (t + a * w)) A := by
  obtain ⟨c, hc, h⟩ := exists_dilator hB
  have hm {a} (ha : a ∈ slit) := hd.clock.same_slit ht hw ha
  exact fare_of_cjet hf hours_open (fun _ ha => hd.same_hours ht (hm ha))
    (fun _ ha => hj _ (hm ha)) hc ((norm_smul ..).trans_le h.le)

theorem smooth_lineExtensionBound (hf : RegularOn f hours)
    (hj : ∀ t ∈ hours, JetBound {v | ‖v‖ ≤ reach t * sharpMargin} f t A) :
    LineExtensionBound d.clock f A := by
  refine .of_clock hd.clock (hj 0 zero_mem_hours).nonneg hf.ni fun t ht w hw =>
    hd.ray_jet hf ht hw ((hd.norm_le hw).trans_lt (hd.span_sharp t)) fun s hs => ?_
  rw [← hd.same_reach hs]
  exact hj _ (hd.same_hours ht hs)

theorem reprice_lineExtensionBound (hf : ∀ d' : Dial, d'.OK → HasLineExtensionBound d'.clock f)
    (hv : ∀ t ∈ hours, ‖f t‖ ≤ A) : LineExtensionBound d.clock f A := by
  obtain ⟨d', hd', -, -, hw⟩ := hd.wider
  have ha := (norm_nonneg _).trans (hv 0 zero_mem_hours)
  exact .of_clock hd.clock ha (hf d hd).ni fun t ht v h =>
    ((hf d' hd').page t).fare_narrow hd'.clock ht (fun _ hs => hv _ hs.1)
      ((hd.norm_le h).trans_lt (hw t))

theorem reprice_pathExtensionBound (hf : ∀ d' : Dial, d'.OK → HasLineExtensionBound d'.clock f)
    (hv : ∀ t ∈ hours, ‖f t‖ ≤ A) (hdot : ∀ t ∈ hours, ‖deriv f t‖ ≤ A) :
    PathExtensionBound d.clock f A :=
  ⟨hd.reprice_lineExtensionBound hf hv,
   hd.reprice_lineExtensionBound (fun _ h => (hf _ h).deriv_clock h.clock) hdot⟩

theorem smooth_pathExtensionBound (hf : RegularOn f hours)
    (hj : ∀ t ∈ hours, JetBound {v | ‖v‖ ≤ reach t * sharpMargin} f t B)
    (hv : ∀ t ∈ hours, ‖f t‖ ≤ A) (hdot : ∀ t ∈ hours, ‖deriv f t‖ ≤ A) :
    PathExtensionBound d.clock f A :=
  hd.reprice_pathExtensionBound (fun _ h => (h.smooth_lineExtensionBound hf hj).filed) hv hdot

/-- Uniform criterion using jets at width D⁻¹; derivative costs a factor D. -/
theorem smooth_pair {D} (hD : 1 ≤ D) (h : sharpMargin ≤ D⁻¹)
    (hf : Regular f) (hj : ∀ t, JetBound {v | ‖v‖ ≤ D⁻¹} f t B) :
    LineExtensionBound d.clock f B ∧ PathExtensionBound d.clock f (D * B) := by
  have hs {t} (ht : t ∈ hours) : {v | ‖v‖ ≤ reach t * sharpMargin} ⊆ Match.steps D :=
    fun _ hv => le_trans hv ((mul_le_of_le_one_left sharpMargin_pos.le (reach_le_one ht)).trans h)
  have g := hd.smooth_lineExtensionBound (hf.mono (subset_univ _))
    (fun _ ht => (hj _).mono_set (hs ht))
  refine ⟨g, g.mono (le_mul_of_one_le_left g.nonneg hD), ?_⟩
  rw [← dirDerivWithin_deriv]
  refine hd.smooth_lineExtensionBound ((hf.cd uniqueDiffOn_univ 1).mono (subset_univ _))
    (fun t ht => JetBound.mono_set ?_ (hs ht))
  simpa only [norm_one, one_mul, div_inv_eq_mul, mul_comm B] using
    (hj t).dirDerivWithin_of_ball_subset (sharpMargin_pos.trans_le h)
      (fun _ hw => mem_closedBall_zero_iff.mp hw) 1

/-! ## Warp

Warp carries sharp days identically or constantly, and on the remaining
days we have room to apply jets.
-/

theorem warp_lineExtensionBound_calm (hf : LineExtensionBound (d.clock.restrict calm) f A) :
    LineExtensionBound d.clock (fun t => f (warp t)) A := by
  have hr := (hf.reg hd.calm_clock.sheet).comp (regular_warp.mono (subset_univ _)) warp_calm
  refine .of_clock hd.clock hf.nonneg hr.ni fun t ht w hw => ?_
  by_cases hn : ∃ k, d.Level k t
  · obtain ⟨k, hk⟩ := hn
    have hl {a} (ha : a ∈ slit) : d.Level k (t + a * w) :=
      (hd.same_level (hd.clock.same_slit ht hw ha)).mpr hk
    rcases lt_or_ge k Ex.depth with he | he
    · have hc : t ∈ calm := hd.warp_level_id hk he ▸ warp_calm ht
      exact (hf.clock_fare hd.calm_clock hc hw).congr fun _ ha =>
        congrArg f (hd.warp_level_id (hl ha) he)
    · exact ((LineExtensionBound.const _ _).mono (hf.bound (warp_calm ht))).congr fun _ ha =>
        congrArg f ((warp_level_const (hl ha) he).trans (warp_level_const hk he).symm)
  refine hd.ray_jet hr ht hw ((mem_width_default hn).mp hw) fun s hs => ?_
  have hs' := hd.same_hours ht hs
  have hn' : ¬ ∃ k, d.Level k s := by simpa only [hd.same_level hs] using hn
  rw [← span_default hn, ← hd.same_span hs]
  exact (hf.cjet_clock hd.calm_clock (warp_calm hs')).comp
    ((hd.span_warp_jet hs').mono fun _ h => le_trans h (hd.default_span_warp hs' hn'))

theorem warp_lineExtensionBound (hf : LineExtensionBound d.clock f A) :
    LineExtensionBound d.clock (fun t => f (warp t)) A :=
  hd.warp_lineExtensionBound_calm (hf.clock_sub (Clock.restrict_sub fun _ ht => ht.1))

theorem pathExtensionBound_warp : PathExtensionBound d.clock warp 1 :=
  hd.reprice_pathExtensionBound
    (fun _ h => (h.warp_lineExtensionBound (hasLineExtensionBound_id_clock h.clock).loan).filed)
    (fun _ ht => norm_hours (warp_hours ht)) (fun _ _ => deriv_warp_le _)

theorem warp_pathExtensionBound_calm (hf : PathExtensionBound (d.clock.restrict calm) f A) :
    PathExtensionBound d.clock (fun t => f (warp t)) A := by
  have hw := hd.pathExtensionBound_warp
  refine ⟨hd.warp_lineExtensionBound_calm hf.val,
    ((hw.dot.smul (hd.warp_lineExtensionBound_calm hf.dot)).mono
    (one_mul A).le).congr fun t ht => ?_⟩
  exact ((hf.diff hd.calm_clock (warp_calm ht)).hasDerivAt.scomp t
    (hw.diff hd.clock ht).hasDerivAt).deriv

theorem warp_pathExtensionBound (hf : PathExtensionBound d.clock f A) :
    PathExtensionBound d.clock (fun t => f (warp t)) A :=
  hd.warp_pathExtensionBound_calm (hf.restrict (Clock.restrict_sub fun _ ht => ht.1))

theorem warp_error (hf : PathExtensionBound d.clock f A) (ht : t ∈ hours) :
    ‖f (warp t) - f t‖ ≤ ‖beat Ex.depth‖ * A := by
  have i := hours_ord.uIcc_subset ht (warp_hours ht)
  have h := (hf.val.ni.mono i).norm_sub_le'
    (fun _ hs => (hf.diff hd.clock (i hs)).hasDerivAt.hasDerivWithinAt)
    (fun _ hs => hf.dot.bound (i hs))
  exact h.trans (mul_le_mul_of_nonneg_right (warp_near_hours ht) hf.nonneg)

end Dial.OK

/-! ## Child -/

variable [Params]

omit [NormedSpace 𝓡 V] in
theorem ni_child (hf : NearlyInternalOn f hours) (h : f 0 = 0) : NearlyInternal (child f) := by
  have m : NearlyInternal (fun t : 𝓡 => max t 0) :=
    ⟨fun _ x => max x 0, fun _ _ _ hz => hz.max .zero⟩
  refine (hf.comp (regular_warp.ni.after (m.after regular_psi.ni))
    (fun _ _ => warp_head (.inl (le_max_right ..)))).congr fun t _ => ?_
  change child f t = f (warp (max (psi t) 0))
  rcases lt_or_ge t 1 with ht | ht
  · rw [child_before ht, max_eq_right (psi_le.mpr (ht.le.trans_eq phi_zero.symm)),
      warp_before zero_le_one, h]
  · rw [child_after ht, max_eq_left (phi_le.mp (phi_zero.trans_le ht))]

namespace Dial.OK

variable [FarApart] {d : Dial} (hd : d.OK)
include hd

private theorem child_read (hf : LineExtensionBound d.clock f A) (hs : Mute f startup) :
    Read d.clock d.clock (fun t => f (warp t)) (child f) (‖Nscl‖ ^ 2) := by
  have h₀ := hs 0 zero_mem_hours startup_pos.le
  have hb : ‖(0 : 𝓡)‖ ≤ ‖Nscl‖ ^ 2 := by rw [norm_zero]; positivity
  refine ⟨(ni_child hf.ni h₀).mono (subset_univ _), by trop [], fun t ht => ?_⟩
  rcases hd.start_cases ht with h | h
  -- Early: child vanishes. Use a constant chart to zero.
  · exact ⟨_, zero_mem_hours, 0, hb,
      fun _ _ => by rw [mul_zero]; exact hd.clock.zero zero_mem_hours, fun x hx => by
        rw [mul_zero, add_zero, warp_before zero_le_one, h₀]
        exact hs.child_eq_zero (h x hx).le⟩
  have ht' := (h t (hd.clock.refl ht)).le
  rcases le_total (psi^[suffixLevel] t) 0.0019 with he | hl
  · exact ⟨_, psi_hours ht' (he.trans (by norm_num)), _, (norm_pow ..).le,
      fun _ => hd.psi_width ht' he, fun x hx => by
        rw [child_after (h x hx).le, ← psi_sub_psi, add_sub_cancel]⟩
  -- Late: warp after ψ is already constant. Use a constant chart to last.
  refine ⟨_, last_mem_hours, 0, hb, fun _ _ => ?_, fun x hx => ?_⟩
  · rw [mul_zero]
    exact hd.clock.zero last_mem_hours
  rw [mul_zero, add_zero, child_after (h x hx).le, hd.warp_psi_const ht hl hx,
    warp_const (hl.trans' (by norm_num)), warp_const (t := last)]
  rw [psi_iter_last]
  exact (le_trans (by norm_num) one_lt_last.le)

variable [ModelVectorSpace V V₀] [FiniteDimensional 𝓡 V]

theorem child_lineExtensionBound (hf : LineExtensionBound d.clock f A) (hs : Mute f startup) :
    LineExtensionBound d.clock (child f) A :=
  (hd.child_read hf hs).loan hd.clock hd.clock (hd.warp_lineExtensionBound hf)

theorem child_pathExtensionBound (hf : PathExtensionBound d.clock f A) (hs : Mute f startup) :
    PathExtensionBound d.clock (child f) (‖Nscl‖ ^ 2 * A) :=
  (hd.child_read hf.val hs).hist hd.clock hd.clock (hd.warp_pathExtensionBound hf)

end Dial.OK

/-! ## To and from the beacon estimates -/

open Orr (band)

namespace Dial

omit [Scale] in
private theorem level_one_lt : 1 < suffixLevel := Nat.succ_lt_succ (Params.K_pos _ _)

omit [Params] in
private theorem radius_one (d : Dial) : d.radius 1 = d.beacon⁻¹ := by
  rw [radius, beat_succ, beat_zero, div_mul_cancel₀ _ (pow_pos Nscl_pos _).ne', one_div]

variable {d : Dial}

private theorem to_level (ht : t ∈ phi '' d.window) : d.Level 1 t := by
  obtain ⟨s, hs, rfl⟩ := ht
  rw [← windowAt_of_ne level_one_lt.ne] at hs
  exact (level_phi_iter level_one_lt.le).mpr hs

namespace OK

variable [FarApart] (hd : d.OK)
include hd

theorem of_band (hf : LineExtensionBound (band d.beacon⁻¹) f A)
    (hs : Function.support f ⊆ phi '' d.window) :
    LineExtensionBound d.clock f A := by
  refine .of_clock hd.clock hf.nonneg (hf.ni.mono (subset_univ _)) fun t ht w hw => ?_
  by_cases h : d.Level 1 t
  · have hw' : |w| ≤ d.beacon⁻¹ := radius_one d ▸ (hd.level_width h).mp hw
    exact hf.fare ⟨.inl hw', fun _ _ => trivial⟩
  refine ((LineExtensionBound.zero _).mono hf.nonneg).congr fun a ha => by_contradiction fun hne =>
    h ((hd.same_level (hd.clock.same_slit ht hw ha)).mp (to_level (hs hne)))

omit [Model V V₀] [NormedSpace 𝓡 V] in
private theorem at_level (hs : EqOn f 0 (hours \ d.window)) (ht : d.Level 1 t) :
    child f t = f (psi t) := by
  simpa only [Function.iterate_one, phi_psi] using hd.child_phi_of_support Subset.rfl hs
    (hd.window_hours (ht.normal level_one_lt))

omit [Model V V₀] [NormedSpace 𝓡 V] in
private theorem off_level (hs : EqOn f 0 (hours \ d.window)) (ht : ¬ d.Level 1 t) :
    child f t = 0 :=
  by_contradiction fun h => ht (to_level (hd.child_support Subset.rfl hs h))

theorem child_band (hf : LineExtensionBound d.clock f A) (hs : EqOn f 0 (hours \ d.window)) :
    LineExtensionBound (band d.beacon⁻¹) (child f) A := by
  have hz : f 0 = 0 :=
    hs ⟨zero_mem_hours, fun h => (window_lower h).not_ge (by norm_num)⟩
  refine LineExtensionBound.mk' hf.nonneg (ni_child hf.ni hz) fun t w h => ?_
  have hw : |w| ≤ d.radius 1 := by
    rcases h.dir with hw | rfl
    · rw [radius_one]; exact hw
    · simpa using (hd.radius_pos 1).le
  by_cases ht : d.Level 1 t
  · have hw' : w * Nscl ^ 2 ∈ d.width (psi t) := by
      rw [hd.level_width (t := psi t) (level_zero.mpr (ht.normal level_one_lt)), abs_mul,
        abs_of_pos (pow_pos Nscl_pos _), ← le_div_iff₀ (pow_pos Nscl_pos _), ← radius_succ]
      exact hw
    have hψ : psi t ∈ hours := hd.window_hours (ht.normal level_one_lt)
    refine (hf.clock_fare hd.clock hψ hw').congr fun a ha => ?_
    have he := hd.clock.same_slit (hd.level_hours ht) ((hd.level_width ht).mpr hw) ha
    have hψ' := psi_sub_psi (t + a * w) t
    rw [add_sub_cancel_left, mul_assoc, sub_eq_iff_eq_add'] at hψ'
    exact (hd.at_level hs ((hd.same_level he).mpr ht)).trans (congrArg f hψ')
  refine ((LineExtensionBound.zero _).mono hf.nonneg).congr fun a ha => hd.off_level hs fun h' => ?_
  have hm : d.clock.same (t + a * w) t := by
    rw [Clock.same, norm_sub_rev, add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_of_slit ha)).trans
      (hd.norm_le ((hd.level_width h').mpr hw))
  exact ht ((hd.same_level hm).mpr h')

variable [ModelVectorSpace V V₀] [FiniteDimensional 𝓡 V]

theorem child_deriv (hf : LineExtensionBound d.clock f A) (hs : EqOn f 0 (hours \ d.window)) :
    deriv (child f) = fun t => Nscl ^ 2 • child (deriv f) t := by
  funext t
  have hs' := hd.deriv_support hs
  by_cases h : d.Level 1 t
  · have he : child f =ᶠ[𝓝 t] f ∘ psi :=
      (hd.eventually_same t).mono fun _ hx => hd.at_level hs ((hd.same_level hx).mpr h)
    rw [he.deriv_eq, hd.at_level hs' h]
    have hψ : psi t ∈ hours := hd.window_hours (h.normal level_one_lt)
    exact ((hf.diff hd.clock.sheet hψ).hasDerivAt.scomp t (hasDerivAt_psi t)).deriv
  · have he : child f =ᶠ[𝓝 t] 0 :=
      (hd.eventually_same t).mono fun _ hx => hd.off_level hs ((hd.same_level hx).not.mpr h)
    rw [he.deriv_eq, hd.off_level hs' h, deriv_zero, smul_zero]
    rfl

end OK
end Dial
end PressureFeedback.Ports

/-!
# History bound for lifted baseline data
-/

namespace PressureFeedback.Transfer

open Analysis.AsymptoticField Ports Slot MovingDomain
open scoped FastNormed FastCol

variable [Scale] [Params] [FarApart]

theorem hours_subset_band : hours ⊆ Transfer.band :=
  fun _ ht => ⟨hours_subset_collar ht, ht.1⟩

theorem hours_widths {t} (ht : t ∈ hours) :
    {v | ‖v‖ ≤ reach t * sharpMargin} ⊆ Transfer.widths t := by
  intro v hv
  change ‖v‖ ≤ (Transfer.price * max 1 (rapid t))⁻¹
  apply le_trans hv
  trop [reach_pos t, reach_le_one ht, reach_mul_rapid ht, rapid_pos t]

theorem High.hist {d : Dial} {w} (h : Transfer.High w) (hd : d.OK) :
    PathExtensionBound d.clock w Transfer.price :=
  hd.smooth_pathExtensionBound (h.reg.mono hours_subset_band)
    (fun _ ht => (h.jet _ (hours_subset_band ht)).mono_set (hours_widths ht))
    (fun _ ht => (h.jet _ (hours_subset_band ht)).norm)
    (fun _ ht => h.der _ (hours_subset_band ht))

end PressureFeedback.Transfer

/-!
# Inward and outward transfer

The matrices along the read are smooth histories with uniform bounds.
For outward this uses the startup support: the normalized center is
small for t ≥ 1; we clip it before 1 to still get good bounds throughout.
In differentiating the output, we weigh the derivative terms individually
so that for outward (weak cost N⁻²) **each** costs only 1.
-/

namespace PressureFeedback.Ports

open Analysis.AsymptoticField MovingDomain PressureFeedback Slot Set
open scoped FastNormed FastCol

variable [Scale] [Params]

variable (d : Dial) in
/-- Transfer estimates for the two ports. -/
structure Transfers : Prop where
  inward_lineExtensionBound {h : Line} {A} (hh : LineExtensionBound d.clock h A) :
    LineExtensionBound d.clock (inward h) (‖Nscl‖⁻¹ * A)
  inward_pathExtensionBound {h : Line} {A} (hh : PathExtensionBound d.clock h A) :
    PathExtensionBound d.clock (inward h) (‖Nscl‖⁻¹ * A)
  outward_lineExtensionBound {j : Line} {A}
    (hj : LineExtensionBound d.clock j A) (hs : Mute j startup) :
    LineExtensionBound d.clock (outward j) ((‖Nscl‖ ^ 2)⁻¹ * A)
  outward_pathExtensionBound {j : Line} {A}
    (hj : PathExtensionBound d.clock j A) (hs : Mute j startup) :
    PathExtensionBound d.clock (outward j) A

section

omit [Params]

variable {V : Type} {V₀ : ℕ → Type}
  [Model V V₀] [NormedAddCommGroup V] [NormedSpace 𝓡 V]

/-- History transfer operator: entries priced B, or D×B for derivative. -/
private def MatPay (c : Clock) (L : 𝓡 → V →L[𝓡] V) (B D : ℝ) : Prop :=
  ∀ v, ‖v‖ ≤ 1 → LineExtensionBound c (fun t => L t v) B ∧
    PathExtensionBound c (fun t => L t v) (D * B)

variable [ModelVectorSpace V V₀] [FiniteDimensional 𝓡 V]
  {c : Clock} {L : 𝓡 → V →L[𝓡] V} {A B D : ℝ} {f : 𝓡 → V}

private theorem MatPay.hist (h : MatPay c L B D) (hc : c.OK)
    (hf : LineExtensionBound c f A) (hd : LineExtensionBound c (deriv f) (D * A)) :
    PathExtensionBound c (fun t => L t (f t)) (D * (B * A)) := by
  refine resolve_moving (f := f) (PathExtensionBound c · (D * (B * A))) (fun t => (L t).isLinear)
    (fun _ _ x y => x.add_same y hc) fun v hv r hr => ?_
  have g := (hf.clm r).mono (mul_le_of_le_one_left hf.nonneg hr)
  have gd := (hd.clm r).mono (mul_le_of_le_one_left hd.nonneg hr)
  obtain ⟨k, k'⟩ := h _ hv
  rw [← mul_assoc, mul_comm _ A]
  refine ⟨g.smul k'.val, ?_⟩
  have h₂ := gd.smul k
  rw [mul_comm D, mul_assoc] at h₂
  exact ((g.smul k'.dot).add_same h₂).congr fun t ht =>
    ((r.hasFDerivAt.comp_hasDerivAt t (hf.diff hc.sheet ht).hasDerivAt).smul
      (k.diff hc.sheet ht).hasDerivAt).deriv

end

private theorem marker_exists :
    ∃ u : 𝓡 → AsymptoticVector3, Regular u ∧ (∀ t, JetBound (Match.steps 1) u t 1) ∧
      ∀ t, ‖t‖ ≤ 1 → u t = Rc⁻¹ • center (phi t) := by
  let v := (-(Nscl ^ 2)⁻¹ * Rc⁻¹) • boost
  let L := ContinuousLinearMap.toSpanSingleton 𝓡 v
  have hv : ‖v‖ < 1 := by
    unfold v
    rw [norm_smul, norm_boost]
    trop []
  have hl t (ht : ‖t‖ ≤ 1) : ‖L t‖ < 1 :=
    (norm_smul ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hv)
  obtain ⟨g, hg, hj, he⟩ := exists_ballClip_zero (d := 3) one_pos
  refine ⟨fun t => g (L t), hg.after (RegularOn.id.clm L), fun t => ?_, fun t ht => ?_⟩
  · rw [Match.steps, inv_one]
    exact (hj _).comp_linear L (fun t ht => (hl t ht).le)
  · change g (L t) = _
    rw [he _ (hl t ht)]
    change t • (_ • boost) = _
    rw [Slot.center, ← mul_smul, ← mul_smul, phi]
    congr 1
    ring

variable [FarApart] {d : Dial}

/-- Inward and outward transfer estimates. -/
theorem Dial.OK.transfers [HarmColShift] (hd : d.OK) : Transfers d := by
  obtain ⟨u, hur, huj, hue⟩ := marker_exists
  let I (t) := VJet.cdown (d := highPort) Nscl (u t)
  let O (t) := VJet.cup (d := highPort) Nscl (u (psi t))
  have hn : 1 ≤ ‖Nscl‖ := by trop []
  have hi : MatPay d.clock I ‖Nscl‖⁻¹ 1 := by
    intro v hv
    have hr := (VJet.regular_cdown highPort Nscl).after (hur.prod (.const v))
    refine hd.smooth_pair le_rfl (by trop []) hr fun t => ?_
    have h := (VJet.cjet_cdown hn (max_le le_rfl (huj t).norm) hv).comp
      (f := fun x => (u x, v)) ((huj t).map.prod ((JetBound.const v).mono hv).map)
    simpa only [one_pow, mul_one] using h
  have ho : MatPay d.clock O ((‖Nscl‖ ^ 2)⁻¹) (‖Nscl‖ ^ 2) := by
    intro v hv
    have hr := (VJet.regular_cup highPort Nscl).after ((hur.after regular_psi).prod (.const v))
    refine hd.smooth_pair (by trop []) (by trop []) hr fun t => ?_
    have h := (VJet.cjet_cup hn (max_le le_rfl (huj (psi t)).norm) hv).comp
      (f := fun x => (u x, v)) ((huj _).map.prod ((JetBound.const v).mono hv).map)
    rw [one_pow, mul_one, mul_one, inv_pow] at h
    exact h.comp (jet_psi (by trop []) one_pos (mul_one _).le)
  -- These matrices give the correct transfers on hours, including outward on t ≥ 1
  -- thanks to the collar ψ-bound (before 1, child = 0 anyway).
  have ei (f) : EqOn (inward f) (fun t => I t (f (phi t))) hours := by
    intro t ht
    simp only [I, inward, down, hue _ (norm_hours ht)]
  have eo (f) : EqOn (outward f) (fun t => O t (child f t)) hours := by
    intro t ht
    rcases lt_or_ge t 1 with ht' | ht'
    · simp only [outward, child_before ht', map_zero]
    · have h := norm_psi_le_one (hours_subset_collar ht) ht'
      simp only [O, outward, upR, hue _ h, phi_psi]
  exact {
    inward_lineExtensionBound := fun hf =>
      ((hd.phi_lineExtensionBound hf).moving I fun _ hv => (hi _ hv).1).congr (ei _)
    inward_pathExtensionBound := fun hf =>
      let h := hd.phi_pathExtensionBound hf
      ((hi.hist hd.clock h.val (h.dot.mono (one_mul _).symm.le)).congr hd.clock (ei _)).mono
        (one_mul _).le
    outward_lineExtensionBound := fun hf hs =>
      ((hd.child_lineExtensionBound hf hs).moving O fun _ hv => (ho _ hv).1).congr (eo _)
    outward_pathExtensionBound := fun hf hs =>
      ((ho.hist hd.clock (hd.child_lineExtensionBound hf.val hs)
        (hd.child_pathExtensionBound hf hs).dot).congr hd.clock
        (eo _)).mono <|
        (mul_inv_cancel_left₀ (by trop []) _).le
  }

end PressureFeedback.Ports

end

end OAI.MathematicalPhysics.NavierStokes
