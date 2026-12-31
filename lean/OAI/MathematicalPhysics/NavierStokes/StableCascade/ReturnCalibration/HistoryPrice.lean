module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Projection
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Glass
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Taylor

/-!
# Through a lens

Here is what will be certified for a discrepancy of emitted
winds: sufficiently smooth at the probes, small everywhere the
clipped ledger will look, and late slit price.

In this form the credential needs neither NI on the whole wind
nor control through every representative on early chamber tangents.
In particular it can be delivered cleanly *after* chord integration.

We use `Through`, which captures all observations of *in-slot*
emissions. With calm times, even a slightly negative aperture test
is possible outside of slot life. For the static out sample on
negative times, `mute` suffices. For the inside probe, even at
negative sample age the emission test is in the slot.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol

variable [Scale]

section

/-! ## Closure of histories under parameter CI

Value price through CI is already in the Motion library; here is
the derivative price as well. This uses the **nonsharp** jet price
to run familiar differentiation under CI. Once we have commuted
derivative with CI, we can return to integration in the sharp
class and incur no loss.

We'll use this to integrate prices along an
address chord when accounting for the late slit errors.
-/

variable
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
  {c : Clock} {A : ℝ}

open Metric

/-- Through definite CI. -/
theorem pathExtensionBound_intervalIntegral (hc : c.OK) {f : 𝓡 → 𝓡 → Y} {a b : 𝓡}
    (hn : NearlyInternalOn (fun p => f p.1 p.2) (c.dom ×ˢ uIcc a b))
    (hf : ∀ s ∈ uIcc a b, PathExtensionBound c (fun t => f t s) A) :
    PathExtensionBound c (fun t => intervalIntegral a b (f t)) (‖b - a‖ * A) := by
  obtain ⟨r, hr, hl⟩ := hc.lower
  have hp := closedBall_mem_nhds (0 : 𝓡) hr
  have thick : JetThick c.dom (closedBall 0 r) := by
    intro t ht v hv s hs
    refine hc.mem ht ?_
    rw [Clock.same, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.le).trans
      ((mem_closedBall_zero_iff.mp hv).trans (hl _ ht))
  have hj := fun s hs t ht =>
    ((hf s hs).val.cjet_clock hc ht).mono_set (P' := closedBall 0 r)
      (fun _ hv => (mem_closedBall_zero_iff.mp hv).trans (hl t ht))
  have rg := fun s hs => (hf s hs).val.reg hc.sheet
  have hd := hn.cds_cjet rg hc.sheet.open_dom hp thick hj [1]
  obtain ⟨-, -, he⟩ := regularOn_intervalIntegral_cjet hn rg hp thick hj
  simp only [cds_singleton, dirDerivWithin_deriv] at hd

  refine ⟨LineExtensionBound.ci hn (fun s hs => (hf s hs).val), ?_⟩
  refine (LineExtensionBound.ci hd (fun s hs => (hf s hs).dot)).congr ?_
  intro t ht
  simpa only [cds_singleton, dirDerivWithin_deriv] using he t ht [1]

end

open StableCascade Ports TwoRegionControl Repinning

variable [p : Params]

/-! ## History criterion -/

section
variable [Return.Baseline]

def Through (e : Wind) (A : ℝ) : Prop :=
  ∀ t ∈ spent, ∀ x ∈ watch t, ‖e t x‖ ≤ A

variable [Coupon]

structure Lens (m : 𝓡) (e : Wind) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  clear : Clear m e
  through : Through e A
  slits : Sharp Coupon.dial m e A

end

/-! ## Clock tests through sightline

At every width through the clock, price the value and derivative.
The criterion here additionally needs ordinary near-internality of
the tests themselves on the wanted times (not of the derivative).
-/

section
variable {d : Dial} {S : Set 𝓡} {f g : 𝓡 → AsymptoticVector3} {t : 𝓡} {A B : ℝ}

theorem Focus.congr (hc : (d.clock.restrict S).OK) (ht : t ∈ S)
    (h : Focus d t f A) (he : EqOn g f S) : Focus d t g A := by
  intro w hw
  have qm := he.deriv hc.sheet.open_dom
  have hl := hc.sheet.ray ht hw
  exact ⟨(h w hw).1.congr fun _ hz => he (hl.stays _ hz),
    (h w hw).2.congr fun _ hz => qm (hl.stays _ hz)⟩

theorem Focus.mono (h : Focus d t f A) (hab : A ≤ B) : Focus d t f B :=
  fun w hw => ⟨(h w hw).1.mono hab, (h w hw).2.mono hab⟩

theorem of_history (hc : (d.clock.restrict S).OK)
    (h : PathExtensionBound (d.clock.restrict S) f A) (ht : t ∈ S) :
    Focus d t f A :=
  fun _ hw => ⟨h.val.clock_fare hc ht hw, h.dot.clock_fare hc ht hw⟩

theorem sightline (hc : (d.clock.restrict S).OK) (ha : 0 ≤ A) (hn : NearlyInternalOn f S)
    (h : ∀ t ∈ S, Focus d t f A) : PathExtensionBound (d.clock.restrict S) f A := by
  have hv := LineExtensionBound.of_clock hc ha hn fun t ht w hw => (h t ht w hw).1
  exact ⟨hv, LineExtensionBound.of_clock hc ha
    (hv.filed.deriv_clock hc).ni (fun t ht w hw => (h t ht w hw).2)⟩

/-- Integrating sightline tests with a multiplier. -/
theorem focus_intervalIntegral (hc : (d.clock.restrict S).OK)
    (ha : 0 ≤ A) {g : 𝓡 → 𝓡 → AsymptoticVector3}
    (hn : NearlyInternalOn (fun p => g p.1 p.2) (S ×ˢ Icc 0 1))
    (h : ∀ s ∈ Icc 0 1, ∀ t ∈ S, Focus d t (fun u => g u s) A)
    (b : 𝓡) (ht : t ∈ S) :
    Focus d t (fun u => b • intervalIntegral 0 1 (g u)) (‖b‖ * A) := by
  have hj : PathExtensionBound (d.clock.restrict S) (fun u => intervalIntegral 0 1 (g u)) A := by
    rw [← uIcc_of_le zero_le_one] at hn h
    simpa only [sub_zero, norm_one,
      one_mul] using pathExtensionBound_intervalIntegral hc hn fun s hs =>
      sightline hc ha (hn.comp (.prod NearlyInternalOn.id (.const s)) (fun _ hu => ⟨hu, hs⟩)) (h s hs)
  exact of_history hc (hj.const_smul _) ht

end

/-! ## Slit price through the testing window

Reprice the wide early histories at the edge scale. It's enough
that the edge spokes fit one-sidedly, since the wide estimates
apply uniformly. After interpolating in valuation, use that the
wanted dial slit is narrower even in valuation. This gives estimates
at the sharp widths, exactly as available on the late part.
-/

variable {d : Dial} {t m : 𝓡} {A : ℝ}

private lemma spoke (hm : 0.181 ≤ m) : JetStep (early m) {v | ‖v‖ ≤ edge} := by
  have h : OrdConnected (early m) :=
    ⟨fun _ ha _ hb _ hs =>
      ⟨⟨hours_ord.out ha.1.1 hb.1.1 hs,
        (Fringe.le (Slot.psi_mono.iterate _ hs.2)).trans hb.1.2⟩,
        (Fringe.le hs.2).trans hb.2⟩⟩
  apply JetStep.of_ordConnected h
  have hp : (0 : 𝓡) ≤ 0.181 := by norm_num
  have left : (0 : 𝓡) ∈ early m := ⟨first_calm ⟨le_rfl, zero_le_one⟩, .le (hp.trans hm)⟩
  have right : (0.181 : 𝓡) ∈ early m := ⟨first_calm ⟨hp, by norm_num⟩, .le hm⟩
  exact fun _ hv => ⟨_, left, _, right, (le_trans hv edge_le).trans (by rw [sub_zero]; norm_num)⟩

variable [FarApart]

theorem span_lt (hd : d.OK) (ht : t ∈ calm) : d.span t < edge := by
  refine (hd.span_le _).trans_lt ?_
  trop [hd.beacon, reach_le_one ht.1]

theorem early_ok (hd : d.OK) (m) : (d.clock.restrict (early m)).OK :=
  hd.clock.restrict (early_rep m) (fun _ ht => ht.1.1) fun ht hs =>
    ⟨hd.same_calm ht.1 hs, (Fringe.ball (lt_of_le_of_lt hs (span_lt hd ht.1))).trans ht.2⟩

theorem late_ok (hd : d.OK) (m) : (d.clock.restrict (late m)).OK :=
  hd.clock.restrict (late_rep m) (fun _ ht => ht.1.1) fun ht hs =>
    ⟨hd.same_calm ht.1 hs, ht.2.trans (Fringe.ball' (lt_of_le_of_lt hs (span_lt hd ht.1)))⟩

private lemma earlySlit (hd : d.OK) (hm : 0.181 ≤ m) {f : 𝓡 → AsymptoticVector3}
    (hr : RegularOn f (early m))
    {B} (hj : ∀ t ∈ early m, JetBound {v | ‖v‖ ≤ edge} f t B)
    (hv : ∀ t ∈ early m, ‖f t‖ ≤ A) (ht : t ∈ early m) :
    Focus d t f (A / edge) := by
  have ho := (early_rep m).isOpen
  have jet := hr.interp ho subset_rfl (spoke hm) hj hv
  have hd' : RegularOn (deriv f) (early m) := by
    simpa only [cds_singleton, dirDerivWithin_deriv] using hr.cds_univ ho [1]
  intro w hw
  obtain ⟨q, hp, hq⟩ := exists_dilator ((hd.norm_le hw).trans_lt (span_lt hd ht.1))
  have hq' : q • w ∈ {v | ‖v‖ ≤ edge} := by
    rw [mem_ofPred_eq, norm_smul]
    exact hq.le
  have ray := ((early_ok hd m).sheet.ray ht hw).stays
  exact ⟨(fare_of_cjet hr ho ray (fun _ ha => jet _ (ray _ ha)) hp hq').mono
      (le_div_self (jet _ ht).nonneg edge_pos edge_le),
    fare_of_cjet hd' ho ray (fun _ ha => by
      simpa only [dirDerivWithin_deriv, norm_one, one_mul] using
        (jet _ (ray _ ha)).dirDerivWithin_of_ball_subset edge_pos
          (fun _ hv => mem_closedBall_zero_iff.mp hv) 1) hp hq'⟩

variable [Return.Baseline] [Coupon] {e : Wind}

open Coupon

theorem Lens.outHist (h : Lens m e A) (hd : dial.OK) (hm : 0.181 ≤ m)
    {x} (hx : x ∈ VJet.cshell) :
    PathExtensionBound (dial.clock.restrict calm) (fun t => out e t x) (tier 301 * A) := by
  have ha := h.nonneg
  refine sightline hd.calm_clock (by trop [ha]) ?_ ?_
  · apply h.clear.niOut.comp (f := fun t => (t, x)) _ (fun _ ht => ⟨ht, hx⟩)
    fun_prop
  obtain ⟨r, _, j⟩ := h.clear.wide x hx
  intro t ht
  rcases le_total t m with he | hl
  · refine (earlySlit hd hm r j ?_ ⟨ht, .le he⟩ (A := A)).mono (by trop [ha])
    intro t ht
    rcases le_total 0 t with hp | hp
    · exact h.through _ (calm_spent ht.1 hp) _ (.inl ⟨x, hx, rfl⟩)
    · rw [h.clear.mute ht.1 (hp.trans startup_pos.le) hx, Pi.zero_apply, norm_zero]
      exact ha
  · exact (h.slits.outside _ ⟨ht, .le hl⟩ x hx).mono (by trop [ha])

theorem Lens.innHist (h : Lens m e A) (hd : dial.OK)
    {x} (hx : x ∈ VJet.cball) :
    PathExtensionBound (dial.clock.restrict calm) (fun t => inn e t x) (tier 301 * A) := by
  have ha := h.nonneg
  refine (sightline hd.calm_clock ha ?_ (fun t ht => h.slits.inside t ht x hx)).mono (by trop [ha])
  apply h.clear.niInn.comp (f := fun t => (t, x)) _ (fun _ ht => ⟨ht, hx⟩)
  fun_prop

/-! ## Payment -/

open Slot

/-- Extend through the warp. Actual probes on the checked window. -/
private theorem cost [HarmColShift] [HarmFrame] (h : Lens m e A)
    (hm : 0.181 ≤ m) (hd : dial.OK) {B} (hb : tier 301 * A ≤ B) :
    Cost (funds (emit e)) B := by
  let f : Ports.Line := fun t => receive (Slot.phi t) (e (Slot.phi t))
  let g : Ports.Line := fun t => send (e t)
  have hc := hd.calm_clock
  have hf : PathExtensionBound _ f (tier 301 * A) :=
    pathExtensionBound_receive hc h.clear.niInn (fun _ hx => h.innHist hd hx)
  have hg : PathExtensionBound _ g (tier 301 * A) :=
    pathExtensionBound_send hc h.clear.niOut (fun _ hx => h.outHist hd hm hx)
  refine ⟨(hours.indicator (fun t => f (Slot.warp t)), hours.indicator (fun t => g (Slot.warp t))),
    ?_, ?_, ?_, ?_, by simp, by simp⟩
  · constructor
    · intro t ht
      simp only [indicator_of_mem (calm_checked ht).1, Slot.warp_through ht.2]
      exact emit_h e (calm_checked ht).1
    · intro t ht
      simp only [indicator_of_mem (calm_checked ht).1, Slot.warp_through ht.2]
      exact emit_j e (calm_checked ht).1
  · exact (hd.warp_pathExtensionBound_calm (hf.mono hb)).congr hd.clock
      (fun _ ht => indicator_of_mem ht (fun t => f (Slot.warp t)))
  · exact (hd.warp_pathExtensionBound_calm (hg.mono hb)).congr hd.clock
      (fun _ ht => indicator_of_mem ht (fun t => g (Slot.warp t)))
  · intro t ht he
    simp only [indicator_of_mem ht]
    refine Eq.trans (send_congr ?_) send_zero
    rintro _ ⟨x, hx, rfl⟩
    exact h.clear.mute (warp_calm ht) ((Slot.warp_le _).trans he) hx

/-- Clip repricing; no aperture time extension is required here. -/
private theorem clips (h : Lens m e A) :
    Repinning.Small (emit e).2.2 (tier 301 * A) := by
  obtain ⟨_, clip⟩ := h.clear.recorded
  have ha : A ≤ tier 301 * A := by trop [h.nonneg]
  apply clip.reprice
  · intro t ht x hx
    have hi := h.through t (side_spent ht) _ (.inr (.inr (.inl ⟨ht, x, hx, rfl⟩)))
    simp only [emit_clip, Clip.trim, trimWind_eq (D := fun _ => swBall) ht hx, side, norm_smul]
    trop [hi]
  · intro t ht x hx
    simp only [emit_clip, Clip.trim, trimWind_eq ht hx]
    exact (h.through t (parent_spent ht) _ (.inr (.inr (.inr ⟨ht, hx⟩)))).trans ha
  · intro t ht x hx
    simp only [emit_clip, Clip.trim, trimWind_eq ht hx, Pi.zero_apply, norm_zero]
    exact h.nonneg.trans ha

/-- Accounting principle: outside/inside and clip fees follow. -/
theorem Lens.loss [HarmColShift] [HarmFrame]
    (hm : 0.181 ≤ m) (hd : dial.OK) (h : Lens m e A) {B} (hb : tier 301 * A ≤ B) :
    Loss (emit e) B :=
  ⟨cost h hm hd hb, (clips h).mono hb⟩

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
