module

public import OAI.Analysis.AsymptoticField.MovingDomain.ChebyshevExchange
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CleatExposure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AssemblyCost

/-! # Aperture prices

Costing emission bills: propagate temporal fees through stationary
reader domains, assemble spatial and temporal prices.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Arc and history fees for the aperture readers -/

namespace PressureFeedback

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol

variable [Scale]

namespace VJet.Reader

open Metric

variable [HarmFrame]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

variable (s : VJet.Reader) (d : ℕ) {A : ℝ}

/-- Parametric fee through a reader. Only need fees pointwise through the
aperture shell or ball, with joint NI. -/
theorem lineExtensionBound_apply {S : MovingDomain.Sheet X}
    {f : X → AsymptoticVector3 → AsymptoticVector3}
    (ni : NearlyInternalOn (Function.uncurry f) (S.dom ×ˢ s.domain))
    (h : ∀ x ∈ s.domain, MovingDomain.LineExtensionBound S (fun t => f t x) A) :
    MovingDomain.LineExtensionBound S (fun t => s.apply d (f t)) A := by
  simp only [VJet.Reader.apply_eq]
  conv_rhs => rw [← one_mul A, ← one_pow 3 (M := ℝ)]
  refine LineExtensionBound.spaceIntegral (s.niOn_kernel d ni) zero_le_one
    (fun _ _ _ hx => s.support d hx _) (fun x => ?_)
  by_cases hx : x ∈ s.domain
  · exact (h _ hx).linear_of (s.kernel d x).isLinear (fun y hy => (s.norm_kernel_le d x y).trans hy)
  obtain ⟨y, hy⟩ := s.domain_nonempty
  simp only [s.kernel_zero d hx]
  exact (LineExtensionBound.zero S).mono (h _ hy).nonneg

variable {c : MovingDomain.Clock} {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

theorem apply_deriv (hc : c.OK) (ni : NearlyInternalOn (Function.uncurry f) (c.dom ×ˢ s.domain))
    (h : ∀ x ∈ s.domain, MovingDomain.LineExtensionBound c (fun t => f t x) A) :
    NearlyInternalOn (fun p => deriv (fun t => f t p.2) p.1) (c.dom ×ˢ s.domain) ∧ ∀ t ∈ c.dom,
    deriv (fun t => s.apply d (f t)) t = s.apply d (fun x => deriv (fun t => f t x) t) := by
  obtain ⟨r, hr, small⟩ := hc.lower
  have sub {t} (ht : t ∈ c.dom) : closedBall (0 : 𝓡) r ⊆ {v | ‖v‖ ≤ c.span t} :=
    fun _ hv => (mem_closedBall_zero_iff.mp hv).trans (small _ ht)
  have thick : JetThick c.dom (closedBall 0 r) :=
    fun _ ht _ hv _ ha => (hc.thick_page ht _ (hc.page_mem ht) _ (sub ht hv) _ ha).1
  have reg (x) (hx) := (h x hx).reg hc.sheet
  have diffs := NearlyInternalOn.cds_cjet
    (g := f) ni reg hc.openRep.isOpen (closedBall_mem_nhds _ hr) thick
    (fun _ hx _ ht => ((h _ hx).cjet_clock hc ht).mono_set (sub ht))
  constructor
  · simpa only [cds_singleton, dirDerivWithin_one, derivWithin_univ] using diffs [1]
  intro t ht
  simpa only [cds_singleton, dirDerivWithin_one, derivWithin_univ] using
    ((s.functional d).regularOn_open (f := f) hc.openRep.isOpen reg diffs).2 t ht [1]

theorem pathExtensionBound_apply (hc : c.OK)
    (ni : NearlyInternalOn (Function.uncurry f) (c.dom ×ˢ s.domain))
    (h : ∀ x ∈ s.domain, MovingDomain.PathExtensionBound c (fun t => f t x) A) :
    MovingDomain.PathExtensionBound c (fun t => s.apply d (f t)) A :=
  let r := Reader.apply_deriv s d hc ni fun x hx => (h x hx).val
  ⟨Reader.lineExtensionBound_apply s d ni (fun x hx => (h x hx).val),
   (Reader.lineExtensionBound_apply s d r.1 fun x hx => (h x hx).dot).congr fun _ => r.2 _⟩

end VJet.Reader

namespace MovingDomain

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
    {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
      [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
    {A : ℝ} {c : MovingDomain.Clock} {f : 𝓡 → Y}

theorem Loan.clm_one (h : MovingDomain.LineExtensionBound c f A) {L : Y →L[𝓡] Z} (hl : ‖L‖ ≤ 1) :
    MovingDomain.LineExtensionBound c (fun t => L (f t)) A :=
  (h.clm L).mono (mul_le_of_le_one_left h.nonneg hl)

theorem Hist.clm_one (h : MovingDomain.PathExtensionBound c f A)
    (hc : c.OK) {L : Y →L[𝓡] Z} (hl : ‖L‖ ≤ 1) :
    MovingDomain.PathExtensionBound c (fun t => L (f t)) A :=
  ⟨Loan.clm_one h.val hl, (Loan.clm_one h.dot hl).congr fun _ ht =>
    (L.hasFDerivAt.comp_hasDerivAt _ (h.diff hc ht).hasDerivAt).deriv⟩

end MovingDomain

namespace Repinning

open VJet HarmonicTransfer
open scoped Fast

section

variable [p : Params] [FarApart] [HarmColShift]

theorem norm_sendScale : ‖sendScale‖ ≤ 1 :=
  (VJet.norm_cscaleOut_le ..).trans (by tfast)

theorem norm_receiveScale : ‖receiveScale‖ ≤ 1 := by
  rw [receiveScale, norm_smul]
  exact (mul_le_mul_of_nonneg_left (VJet.norm_cscale_le ..) (norm_nonneg _)).trans (by tfast)

variable [HarmFrame]
  {c : MovingDomain.Clock} {A : ℝ} {b : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {u : 𝓡 → 𝓡}

theorem lineExtensionBound_receive
    (ni : NearlyInternalOn (fun p => b p.1 (receiveAt (u p.1) p.2)) (c.dom ×ˢ VJet.cball))
    (h : ∀ x ∈ VJet.cball, MovingDomain.LineExtensionBound c (fun t => b t (receiveAt (u t) x)) A) :
    MovingDomain.LineExtensionBound c (fun t => receive (u t) (b t)) A :=
  Loan.clm_one (Reader.lineExtensionBound_apply VJet.Reader.ball
    (f := fun t => b t ∘ receiveAt (u t)) _ ni h) norm_receiveScale

theorem pathExtensionBound_send (hc : c.OK)
    (ni : NearlyInternalOn (fun p => b p.1 (sendAt p.2)) (c.dom ×ˢ VJet.cshell))
    (h : ∀ x ∈ VJet.cshell, MovingDomain.PathExtensionBound c (fun t => b t (sendAt x)) A) :
    MovingDomain.PathExtensionBound c (fun t => send (b t)) A :=
  Hist.clm_one (Reader.pathExtensionBound_apply VJet.Reader.shell (f := fun t => b t ∘ sendAt) _ hc
    ni h) hc norm_sendScale

theorem pathExtensionBound_receive (hc : c.OK)
    (ni : NearlyInternalOn (fun p => b p.1 (receiveAt (u p.1) p.2)) (c.dom ×ˢ VJet.cball))
    (h : ∀ x ∈ VJet.cball, MovingDomain.PathExtensionBound c (fun t => b t (receiveAt (u t) x)) A) :
    MovingDomain.PathExtensionBound c (fun t => receive (u t) (b t)) A :=
  Hist.clm_one (Reader.pathExtensionBound_apply VJet.Reader.ball
    (f := fun t => b t ∘ receiveAt (u t)) _ hc
    ni h) hc norm_receiveScale

end

/-! ## Aperture packing

A joint NI test on the observation points
plus only spatial prices on the two diagnostic regions and
only temporal prices on the two reader apertures.
-/

variable [p : Params]

open Ports TwoRegionControl Slot Return

variable [Baseline]

def Joint (b : Wind) : Prop :=
  NearlyInternalOn (Function.uncurry b) {p | p.1 ∈ hours ∧ p.2 ∈ watch p.1}

variable {b : Wind}

theorem Joint.send (h : Joint b) :
    NearlyInternalOn (fun p => b p.1 (sendAt p.2)) (hours ×ˢ VJet.cshell) :=
  h.comp (f := fun p : 𝓡 × AsymptoticVector3 => (p.1, sendAt p.2))
    (by unfold sendAt; fun_prop)
    (fun _ hp => ⟨hp.1, watch_send hp.2⟩)

theorem Joint.receive (h : Joint b) :
    NearlyInternalOn (fun p => b (phi p.1) (receiveAt (phi p.1) p.2)) (hours ×ˢ VJet.cball) :=
  h.comp (f := fun p : 𝓡 × AsymptoticVector3 => (phi p.1, receiveAt (phi p.1) p.2))
    (by unfold receiveAt Slot.center phi; simp only [div_eq_mul_inv]; fun_prop)
    (fun _ hp => ⟨phi_hours hp.1, watch_receive (mem_image_of_mem _ hp.1) hp.2⟩)

theorem Joint.visible (h : Joint b) : Visible b where
  send _ ht := h.send.comp ((NearlyInternalOn.const _).prod NearlyInternalOn.id)
    (fun _ hx => ⟨ht, hx⟩)
  receive := by
    rintro _ ⟨t, ht, rfl⟩
    exact h.receive.comp ((NearlyInternalOn.const _).prod NearlyInternalOn.id) (fun _ hx => ⟨ht, hx⟩)

/-- Spatial preparation on a diagnostic buffer. -/
structure Window (f : AsymptoticVector3 → AsymptoticVector3)
    (D : Set AsymptoticVector3) (r M : ℝ) : Prop where
  reg : RegularOn f D
  div : ∀ x ∈ D, cdiv univ f x = 0
  jet : ∀ x ∈ D, JetBound (Metric.closedBall 0 r) f x M

omit [Params] [Baseline] in
theorem Window.zero (D) (r) {M} (h : 0 ≤ M) : Window 0 D r M :=
  ⟨.const _, fun x _ => cdiv_const univ 0 _, fun _ _ => (JetBound.const 0).mono (by simpa)⟩

variable [FarApart] {M : ℝ}

omit [FarApart] in
private theorem soundOn {T : Set 𝓡}
    (h : NearlyInternalOn (Function.uncurry b) {p | p.1 ∈ T ∧ p.2 ∈ watch p.1})
    {I : Set 𝓡} {D : 𝓡 → Set AsymptoticVector3} {r}
    (hi : I ⊆ T) (hd : ∀ t ∈ I, D t ⊆ watch t)
    (hw : ∀ t ∈ I, Window (b t) (D t) r M) :
    Sound I D r M b where
  ni := h.mono fun _ hp => ⟨hi hp.1, hd _ hp.1 hp.2⟩
  reg _ ht := (hw _ ht).reg
  div _ ht := (hw _ ht).div
  jet _ ht := (hw _ ht).jet

/-- The diagnostic clip of the emission only needs joint NI
on the watched sets during two windows, plus spatial prices. -/
theorem small_emit {T : Set 𝓡}
    (h : NearlyInternalOn (Function.uncurry b) {p | p.1 ∈ T ∧ p.2 ∈ watch p.1}) (n : 0 ≤ M)
    (hs : swTime ⊆ T) (hp : parentTimes ⊆ T)
    (side : ∀ t ∈ swTime, Window (b t) (ofSide '' swBall) ‖rSide‖ M)
    (pad : ∀ t ∈ parentTimes, Window (b t) (parentPad t) pad M) :
    Small (emit b).2.2 M := by
  apply Small.trim
  exact {
    side := Assembly.sound_affine
      (soundOn h hs (fun _ ht _ hx => .inr (.inr (.inl ⟨ht, hx⟩))) side)
      pSide rSide rSide⁻¹ (fun _ _ _ => mem_image_of_mem _) (mul_one _).le
      (mul_le_of_le_one_left n (by rw [norm_inv]; exact inv_le_one_of_one_le₀ Assembly.norm_rSide.le))
    parent := soundOn h hp (fun _ ht _ hx => watch_parent ht hx) pad
    child := .zero n }

variable [HarmFrame] [HarmColShift]

/-- To expose, test temporal histories pointwise through apertures. -/
theorem Joint.exposed (h : Joint b) {d : Dial}
    (hd : d.OK)
    (mute : Mute b startup)
    (west : ∀ x ∈ VJet.cshell, MovingDomain.PathExtensionBound d.clock (fun t => b t (sendAt x)) M)
    (east : ∀ x ∈ VJet.cball, MovingDomain.PathExtensionBound d.clock
      (fun t => b (phi t) (receiveAt (phi t) x)) M)
    (side : ∀ t ∈ swTime, Window (b t) (ofSide '' swBall) ‖rSide‖ M)
    (pad : ∀ t ∈ parentTimes, Window (b t) (parentPad t) pad M) :
    Exposed d b M := by
  have j := pathExtensionBound_send hd.clock h.send west
  have n := j.nonneg
  refine ⟨h.visible, Bill.trim_twice _,
    (pathExtensionBound_receive hd.clock h.receive east).congr hd.clock (fun _ ht => ?_),
    j.congr hd.clock (fun _ ht => ?_), fun t ht hs => ?_,
    small_emit h n swTime_hours parentTimes_hours side pad⟩
  · exact indicator_of_mem ht _
  · exact indicator_of_mem ht _
  · exact (indicator_of_mem ht _).trans ((congrArg Repinning.send (mute t ht hs)).trans send_zero)

end Repinning
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
