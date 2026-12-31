module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus

import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColAdjoint
import OAI.Analysis.AsymptoticField.Material
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.ClosingEstimates


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField MovingDomain Set Function
open scoped Matrix Matrix.Norms.Elementwise FastMatrix FastCol CostScope

variable [Scale]

section

open scoped FastRow

/-! ## Tests and charges -/

/-- Test field for pairing at a given cap; no slope control needed here. -/
structure Probe (w : Window) (p : Cap) (ψ : Field3) : Prop where
  smooth : Smooth w.short.I ψ
  band : Band w.short.I w.R ψ
  paid : Paid p .strong (onSlit w ψ) (w.P ^ 3)

/-- Prices sufficient for strip conclusions upon ranging over caps. -/
abbrev Bill (w : Window) (p : Cap) (f g : 𝓡 → 𝓡) : Prop :=
  CostPair p (f ∘ w.run) (g ∘ w.run) (w.P ^ 1000) (w.P ^ 1000 * w.E)

abbrev Localized (w : Window) (ψ : Field3) := Home w.short.I (w.R ^ 2) ψ

variable {w : Window} {z b : Stage} {μ : 𝓡} {p : Cap} {ψ : Field3}

namespace Bill

variable {f g u v : 𝓡 → 𝓡}

lemma change (h : Bill w p f g)
    (hu : EqOn u f w.short.I) (hv : EqOn v g w.short.I) :
    Bill w p u v :=
  h.congr (fun _ hs => hu (w.short_mem hs)) (fun _ hs => hv (w.short_mem hs))

lemma add (h : Bill w p f g) (k : Bill w p u v) : Bill w p (f + u) (g + v) :=
  ⟨(h.nom.add k.nom).mono (max_le le_rfl le_rfl),
    ((h.diff.add k.diff).mono (max_le le_rfl le_rfl)).congr fun _ _ => add_sub_add_comm ..⟩

end Bill

lemma Probe.localize (h : Probe w p ψ) :
    ∃ φ, Probe w p φ ∧ Localized w φ ∧
      ∀ ⦃u⦄, Home w.short.I w.R u → EqOn (reading ψ u) (reading φ u) w.short.I := by
  let c := shade 0 (w.R ^ 2)
  have hc : BallMask 0 (w.R ^ 2) c := shade_spec 0 (by trop [])
  have s := (Asymptotic.BallTest.symbol hc.toBallTest).shrink (show w.R⁻¹ ≤ _ by trop [])
  refine ⟨fun t x => c x • ψ t x,
    ⟨Bi.smul.smooth (.static s.reg) h.smooth,
      Bi.smul.band (fun _ _ => ⟨_, s.jetNorm⟩) h.band,
      (Bi.smul.paid (.static _ _ s.reg s.norm) h.paid).mono (one_mul _).le⟩, ?_, ?_⟩
  · intro t _ x hx
    beta_reduce
    rw [hc.vanishes hx, zero_smul]
  · intro u hu t ht
    apply congrArg spaceIntegral
    funext x
    beta_reduce
    rcases le_or_gt ‖x‖ w.R with hx | hx
    · rw [hc.one (by trop [hx]), one_smul]
    · rw [hu ht hx, dotProduct_zero, dotProduct_zero]

lemma Test.probes (h : Test w.short w.R (w.P ^ 2) ψ) (p : Cap) :
    Probe w p ψ ∧ Probe w p (dt ψ) ∧ Probe w p (rot ψ) :=
  have paid := h.price.paid h.smooth p
  ⟨⟨h.smooth, h.band, paid.mono (by trop [])⟩,
    ⟨h.smooth.dt, h.slope_band, (h.slope_price.paid h.smooth.dt p).mono (by trop [])⟩,
    h.smooth.rot, h.band.rot w.R_pos,
    (Lin.ax.paid (paid.jac (h.band.retime w.short_mem) w.R_pos)).mono (by trop [])⟩

/-! ## Reading a curl law -/

section

lemma reading_comm (u v : Field3) : reading u v = reading v u :=
  funext fun _ => congrArg spaceIntegral (funext fun _ => dotProduct_comm ..)

section
variable {I : Set 𝓡} {R : ℝ} {f u v : Field3}

lemma reading_rot (h : Smooth I f) (k : Smooth I u) (r : Home I R f) :
    EqOn (reading f (rot u)) (reading (rot f) u) I :=
  fun _ ht => (NearlyInternal.spaceIntegral_ccurl_dot (h.slice ht) (k.slice ht) (r.compact ht)).symm

lemma reading_add (h : Smooth I f) (r : Home I R f)
    (hu : Smooth I u) (hv : Smooth I v) :
    EqOn (reading f (u + v)) (reading f u + reading f v) I := by
  intro t ht
  simp only [Pi.add_apply, reading, dotProduct_add]
  exact spaceIntegral_add
    (NearlyInternal.spaceable_dot (h.slice ht) (hu.slice ht) (r.compact ht))
    (NearlyInternal.spaceable_dot (h.slice ht) (hv.slice ht) (r.compact ht))

end

/-- Evolution by the curl of a flux. -/
structure Law (w : Window) (u f : Field3) : Prop where
  smooth : Smooth w.short.I u
  compact : CompactThrough w.short.I u
  home : Home w.short.I w.R u
  flux : Smooth w.short.I f
  supp : Home w.short.I w.R f
  eqn : EqOn (dt u) (rot f) w.short.I

variable {u f v g : Field3}

def Through (w : Window) (a b : 𝓡 → 𝓡) : Prop :=
  ∀ t ∈ w.short.I, HasDerivAt a (b t) t

lemma Law.through (h : Law w u f) (k : Smooth w.short.I ψ) :
    Through w (reading ψ u) (reading (rot ψ) f + reading (dt ψ) u) := by
  rw [reading_comm ψ, reading_comm (rot ψ), reading_comm (dt ψ)]
  have hc : CompactThrough w.short.I (fun t x => u t x ⬝ᵥ ψ t x) :=
    let ⟨_, ho, hi, _, c⟩ := h.compact
    ⟨_, ho, hi, _, Bi.dot.home c ψ⟩
  have d := (Bi.dot.smooth h.smooth k).integral_through hc
  intro t ht
  rw [Pi.add_apply, reading_rot h.flux k h.supp ht, reading, reading, ← spaceIntegral_add
    (NearlyInternal.spaceable_dot (h.flux.rot.slice ht) (k.slice ht) (h.supp.rot.compact ht))
    (NearlyInternal.spaceable_dot (h.smooth.slice ht) (k.dt.slice ht) (h.home.compact ht))]
  have e (x) : dt (fun t x => u t x ⬝ᵥ ψ t x) t x =
      rot f t x ⬝ᵥ ψ t x + u t x ⬝ᵥ dt ψ t x := by
    rw [dt_dirDerivWithin, ← h.eqn ht]
    exact ((h.smooth.cdt ht x).dot (k.cdt ht x)).eqn
  simpa only [funext e] using! d t ht

namespace Through

variable {a b c d : 𝓡 → 𝓡}

lemma sub (h : Through w a b) (k : Through w c d) : Through w (a - c) (b - d) :=
  fun _ ht => (h _ ht).sub (k _ ht)

lemma ticket {A} (h : Through w a b)
    (ha : ∀ p, Price p .weak (a ∘ w.run) A)
    (hb : ∀ p, Price p .weak (b ∘ w.run) A) :
    Ticket w.short a A := by
  refine ⟨fun _ ht => (h _ ht).differentiableAt, ?_, ?_⟩
  · simp_rw [w.short_tick]
    exact Price.fare ha
  · simp_rw [w.short_tick]
    exact Price.fare fun p => (hb p).congr fun _ hs => (h _ (w.short_mem hs)).deriv

lemma pair (h : Through w a b) (k : Through w c d)
    (hp : ∀ p, Bill w p a c ∧ Bill w p b d) :
    Ticket w.short c (w.P ^ 1000) ∧ Ticket w.short (a - c) (w.P ^ 1000 * w.E) :=
  ⟨k.ticket (fun p => (hp p).1.nom) (fun p => (hp p).2.nom),
    (h.sub k).ticket (fun p => (hp p).1.diff) (fun p => (hp p).2.diff)⟩

end Through

/-- Suffices to price pairings with the field and its flux against localized probes,
at each cap. Applied below at base and tangent levels. -/
lemma Law.short_tickets (h : Law w u f) (k : Law w v g)
    (ht : Test w.short w.R (w.P ^ 2) ψ)
    (hp : ∀ p φ, Probe w p φ → Localized w φ →
      Bill w p (reading φ u) (reading φ v) ∧ Bill w p (reading φ f) (reading φ g)) :
    Ticket w.short (reading ψ v) (w.P ^ 1000) ∧
    Ticket w.short (reading ψ u - reading ψ v) (w.P ^ 1000 * w.E) := by
  refine (h.through ht.smooth).pair (k.through ht.smooth) fun p => ?_
  have any {φ} (q : Probe w p φ) :
      Bill w p (reading φ u) (reading φ v) ∧ Bill w p (reading φ f) (reading φ g) := by
    obtain ⟨_, q', qr, e⟩ := q.localize
    obtain ⟨a, b⟩ := hp p _ q' qr
    exact ⟨a.change (e h.home) (e k.home), b.change (e h.supp) (e k.supp)⟩
  obtain ⟨a, b, c⟩ := ht.probes p
  exact ⟨(any a).1, (any c).2.add (any b).1⟩

end

/-! ## Preparing integrands

For the tangent, we have prices on `r` in labels, but seeking direct prices on
`η` (its curl) in labels would risk losing the actual spatial jet rate as a factor.
So in reading both `η` and its flux, we transfer the derivative to the probe.
Localization matters as `r` needn't be compactly supported. -/

/-- Part of tangent flux affordable directly, without transfer. -/
def Stage.drive (z : Stage) (μ : 𝓡) : Field3 :=
  (fun t x => z.v t x ⨯₃ z.ω t x) - μ • rot z.η

def transportProbe (z : Stage) (ψ : Field3) : Field3 :=
  rot (fun t x => ψ t x ⨯₃ z.u t x)

lemma Localized.transportProbe (hc : Localized w ψ) (z) : Localized w (transportProbe z ψ) :=
  (Bi.cross.home hc _).rot

namespace Trial

lemma flux_lift :
    followAt w z (z.flux μ) =
      (fun s x => (lab w z).U s x ⨯₃ (lab w z).W s x) -
        μ • followAt w z (rot z.ω) := rfl

variable [NearlyInternal.ColKernelTheory] (h : Trial w z b μ)
include h

lemma law : Law w z.ω (z.flux μ) :=
  ⟨h.ω.mono w.short_sub, h.ω_compact.shrink w.short_sub, h.ω_home.shrink w.short_sub,
    h.flux.mono w.short_sub, h.flux_home.shrink w.short_sub,
    fun _ ht => h.dt_ω (w.short_sub ht)⟩

lemma tanLaw : Law w z.η (z.tanFlux μ) :=
  ⟨h.η.mono w.short_sub, h.η_compact.shrink w.short_sub, h.η_home.shrink w.short_sub,
    h.tanFlux.mono w.short_sub, h.tanFlux_home.shrink w.short_sub,
    fun _ ht => h.dt_η (w.short_sub ht)⟩

lemma transfer (hk : Smooth w.short.I ψ) (hc : Localized w ψ) :
    EqOn (reading ψ z.η) (reading (rot ψ) z.r) w.short.I := by
  intro t ht
  rw [← reading_rot hk h.r_smooth_short hc ht]
  simp only [reading, h.rot_r (w.short_sub ht)]

lemma transfer_flux (hk : Smooth w.short.I ψ) (hc : Localized w ψ) :
    EqOn (reading ψ (z.tanFlux μ))
      (reading (transportProbe z ψ) z.r + reading ψ (z.drive μ)) w.short.I := by
  have su := h.velocity.smooth.mono w.short_sub
  have drive : Smooth w.short.I (z.drive μ) :=
    ((Bi.cross.smooth h.tanVel.smooth h.ω).sub (h.η.rot.scale μ)).mono w.short_sub
  have split : z.tanFlux μ = (fun t x => z.u t x ⨯₃ z.η t x) + z.drive μ := by
    funext t x
    exact add_sub_assoc ..
  intro t ht
  rw [split, reading_add hk hc (Bi.cross.smooth su h.tanLaw.smooth) drive ht,
    Pi.add_apply, Pi.add_apply, transportProbe,
    ← h.transfer (Bi.cross.smooth hk su) (Bi.cross.home hc _) ht]
  exact congrArg (· + _) (congrArg spaceIntegral (funext fun x =>
    (triple_product_permutation (z.η t x) _ _).symm.trans (dotProduct_comm ..)))

lemma drive_lift :
    EqOn (followAt w z (z.drive μ))
      ((fun s x => followAt w z z.v s x ⨯₃ (lab w z).W s x) - sink w z μ) slit := by
  intro s hs
  funext x
  simp only [Stage.drive, at_labels, Pi.sub_apply, sink, Pi.smul_apply, h.rot_rot_r (w.long_mem hs)]
  rfl

lemma pull_transportProbe (hk : Smooth w.short.I ψ) :
    EqOn (followAt w z (transportProbe z ψ)) (fun s x =>
      (followAt w z (jac ψ) s x *ᵥ (lab w z).U s x -
        (followAt w z (jac ψ) s x).trace • (lab w z).U s x) -
      (lab w z).A s x *ᵥ followAt w z ψ s x) slit := by
  intro s hs
  funext x
  simp only [at_labels, transportProbe, rot,
    Material.curl_cross (hk.sliceAt (w.short_mem hs) _)
      (h.velocity.smooth.sliceAt (w.long_mem hs) _),
    h.velocity.sol (w.long_mem hs), Pi.zero_apply, zero_smul, sub_zero,
    h.gradient_eq hs, jac_apply]
  rfl

end Trial

/-! ## Pricing readings via labels -/

/-- Strong prices of the pulled fields, sufficient to read a pairing (tally). -/
abbrev InLabels (w : Window) (z b : Stage) (p : Cap) (f g : Field3) : Prop :=
  Twins p .strong (followAt w z f) (followAt w b g) (w.P ^ 200) (w.P ^ 200 * w.E)

variable [NearlyInternal.ColKernelTheory]

lemma Trial.tally (h : Trial w z b μ)
    {φ u v} (a : InLabels w z b p ψ φ) (f : InLabels w z b p u v)
    (hψ : Localized w ψ) (hφ : Localized w φ) :
    Bill w p (reading ψ u) (reading φ v) :=
  (h.pull_cost
    (f := fun s x => ψ (w.run s) x ⬝ᵥ u (w.run s) x)
    (g := fun s x => φ (w.run s) x ⬝ᵥ v (w.run s) x)
    (Bi.dot.twins a f)
    (Bi.dot.home (h.home_at (by trop []) hψ) _)
    (Bi.dot.home (h.nom.trial.home_at (by trop []) hφ) _) (by trop [])).mono
      (by trop []) (by trop [])

namespace Working

variable (h : Working w z b μ p) (k : Probe w p ψ)
include h k

-- Prices for the probe and its Jacobian in labels.
lemma scan :
    Twins p .strong (followAt w z ψ) (followAt w b ψ)
      (w.P ^ 20) (w.P ^ 20 * w.E) :=
  (h.ride_price k.band k.band k.paid.self).mono (by trop []) (by trop [])

lemma scan_jac :
    Twins p .strong (followAt w z (jac ψ)) (followAt w b (jac ψ))
      (w.P ^ 20) (w.P ^ 20 * w.E) :=
  have r := k.band.jac w.R_pos
  (h.ride_price r r (k.paid.jac (k.band.retime w.short_mem) w.R_pos).self).mono
    (by trop []) (by trop [])

lemma charge (hc : Localized w ψ)
    {u v} (f : InLabels w z b p u v) :
    Bill w p (reading ψ u) (reading ψ v) :=
  h.tally ((h.scan k).mono (by trop []) (by trop [])) f hc hc

end Working

namespace Trial

variable (h : Trial w z b μ)
include h

-- Through all caps, weak prices give strong prices.
lemma U_price (p : Cap) :
    Twins p .strong (lab w z).U (lab w b).U 1 (w.P ^ 15 * w.E) :=
  (Twins.upgrade (fun q => (h.working q).U) p).mono (by trop []) (by trop [])

lemma r_price (p : Cap) :
    Twins p .strong (followAt w z z.r) (followAt w b b.r) (w.P ^ 10) (w.P ^ 40 * w.E) :=
  (Twins.upgrade (fun q => (h.working q).recoil_price le_rfl (h.working q).funded) p).mono
    (mul_one _).le (mul_one _).le

lemma drive_price (p : Cap) :
    InLabels w z b p (z.drive μ) (b.drive 0) :=
  have i := h.working p
  have v := i.ambient_tangent.add (h.r_price p)
  have s := i.sink_price (h.r_price p) (by trop [])
  (((Bi.cross.twins v i.W).sub s).mono (by trop []) (by trop [])).congr
    h.drive_lift h.nom.trial.drive_lift

variable (k : Probe w p ψ)
include k

lemma transportProbe_price :
    InLabels w z b p (transportProbe z ψ) (transportProbe b ψ) := by
  have u := h.U_price p
  have a := Twins.upgrade (fun q => (h.working q).A) p
  have x := (h.working p).scan k
  have y := (h.working p).scan_jac k
  have first := (Bi.mulVec.twins y u).sub (Bi.smul.twins (Lin.trace.twins y) u)
  exact ((first.sub (Bi.mulVec.twins a x)).mono (by trop []) (by trop [])).congr
    (h.pull_transportProbe k.smooth) (h.nom.trial.pull_transportProbe k.smooth)

variable (hc : Localized w ψ)
include hc

lemma base_bill :
    Bill w p (reading ψ z.ω) (reading ψ b.ω) ∧
    Bill w p (reading ψ (z.flux μ)) (reading ψ (b.flux 0)) := by
  have i := h.working p
  refine ⟨i.charge k hc (i.W.mono (by trop []) (by trop [])), i.charge k hc ?_⟩
  rw [InLabels, flux_lift, flux_lift, zero_smul]
  exact ((Bi.cross.twins (h.U_price p) i.W).sub i.diffusion_ω.1.single).mono
    (by trop []) (by trop [])

lemma tangent_bill :
    Bill w p (reading ψ z.η) (reading ψ b.η) ∧
    Bill w p (reading ψ (z.tanFlux μ)) (reading ψ (b.tanFlux 0)) := by
  have i := h.working p
  have r : InLabels w z b p z.r b.r := (h.r_price p).mono (by trop []) (by trop [])
  constructor
  · have t : Bill w p (reading (rot ψ) z.r) (reading (rot ψ) b.r) :=
      h.tally ((Lin.ax.twins (i.scan_jac k)).mono (by trop []) (by trop [])) r hc.rot hc.rot
    exact t.change (h.transfer k.smooth hc) (h.nom.trial.transfer k.smooth hc)
  · have t := h.tally (h.transportProbe_price k) r (hc.transportProbe z) (hc.transportProbe b)
    exact (t.add (i.charge k hc (h.drive_price p))).change
      (h.transfer_flux k.smooth hc) (h.nom.trial.transfer_flux k.smooth hc)

end Trial

/-- Internal strip estimate (time normalized). -/
theorem Trial.bound
    (h : Trial w z b μ) (ht : Test w.short w.R (w.P ^ 2) ψ) :
    Ticket w.short (reading ψ b.ω) (w.P ^ 1000) ∧
    Ticket w.short (reading ψ b.η) (w.P ^ 1000) ∧
    Ticket w.short (reading ψ z.ω - reading ψ b.ω) (w.P ^ 1000 * w.E) ∧
    Ticket w.short (reading ψ z.η - reading ψ b.η) (w.P ^ 1000 * w.E) := by
  obtain ⟨x, y⟩ := h.law.short_tickets h.nom.trial.law ht (fun _ _ => h.base_bill)
  obtain ⟨u, v⟩ := h.tanLaw.short_tickets h.nom.trial.tanLaw ht (fun _ _ => h.tangent_bill)
  exact ⟨x, u, y, v⟩

end

/-! ## Time chart -/

namespace Window

variable (w : Window)

/-- Time change from internal units. -/
def hour (t : 𝓡) := w.center + w.C * t

def back (t : 𝓡) := w.C⁻¹ * (t - w.center)

lemma hour_regular : Regular w.hour := by unfold hour; fun_prop
lemma back_regular : Regular w.back := by unfold back; fun_prop

lemma hour_back (t) : w.hour (w.back t) = t := by
  rw [hour, back, mul_inv_cancel_left₀ w.C_pos.ne', add_sub_cancel]

lemma back_hour (t) : w.back (w.hour t) = t := by
  rw [back, hour, add_sub_cancel_left, inv_mul_cancel_left₀ w.C_pos.ne']

lemma hour_deriv (t) : HasDerivAt w.hour w.C t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul w.C).const_add w.center

lemma back_deriv (t) : HasDerivAt w.back w.C⁻¹ t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).sub_const w.center).const_mul w.C⁻¹

lemma hour_tick (s) : w.hour (w.short.tick s) = w.tick s := by
  change w.center + w.C * (0 + (w.width / w.C) * s) = _
  rw [zero_add, ← mul_assoc, mul_div_cancel₀ _ w.C_pos.ne']
  rfl

lemma back_tick (s) : w.back (w.tick s) = w.short.tick s := by
  rw [← w.hour_tick, back_hour]

lemma hour_short : MapsTo w.hour w.short.I w.I := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, hs, (w.hour_tick s).symm⟩

lemma hour_mono : Monotone w.hour :=
  fun _ _ h => by
    unfold hour
    gcongr
    exact w.C_pos.le

lemma hour_long : MapsTo w.hour w.long w.J := by
  rintro t (ht | ht)
  · left
    simpa only [hour, mul_neg, mul_zero, add_zero, ← sub_eq_add_neg] using
      w.hour_mono.mapsTo_Icc ht
  · exact .inr (w.hour_short ht)

lemma back_mono : Monotone w.back :=
  fun _ _ h => by
    unfold back
    gcongr
    exact inv_nonneg.mpr w.C_pos.le

lemma cont_hour : Continuous w.hour :=
  continuousOn_univ.mp w.hour_regular.diff.continuousOn

/-! ## Resizing fields -/

def resize (f : Field3) : Field3 :=
  fun t => w.C • f (w.hour t)

def resized (z : Stage) : Stage :=
  ⟨w.resize z.H, w.resize z.ω, w.resize z.h, w.resize z.η⟩

lemma resize_sub (f g : Field3) :
    w.resize (f - g) = w.resize f - w.resize g :=
  funext fun _ => smul_sub ..

end Window

variable {w : Window} {f : Field3} {A : ℝ}

lemma Small.resize (h : Small w.J f A) :
    Small w.long (w.resize f) (‖w.C‖ * A) :=
  (h.retime w.hour_long).scale w.C

lemma Smooth.resize (h : Smooth w.J f) : Smooth w.long (w.resize f) :=
  (h.retime w.hour_regular w.hour_long).scale w.C

lemma Band.resize (h : Band w.J A f) : Band w.long A (w.resize f) :=
  (h.retime w.hour_long).scale w.C

lemma Home.resize (h : Home w.J A f) : Home w.long A (w.resize f) :=
  (h.retime w.hour_long).scale w.C

lemma CompactThrough.resize (h : CompactThrough w.J f) :
    CompactThrough w.long (w.resize f) :=
  (h.retime w.cont_hour w.hour_long).scale w.C

lemma Sol.resize (h : Sol w.J f) : Sol w.long (w.resize f) := by
  intro t ht
  funext x
  exact (cdiv_smul_post _ _ _).trans (by rw [h (w.hour_long ht), Pi.zero_apply, smul_zero])

lemma Priced.hour (w : Window) (h : Priced w.toStrip f A) :
    Priced w.short (fun t => f (w.hour t)) A :=
  fun x => (h x).congr (fun _ _ => by beta_reduce; rw [w.hour_tick])

lemma Priced.resize (w : Window) (h : Priced w.toStrip f A)
    {D : ℝ} (ha : ‖w.C‖ * A ≤ D) :
    Priced w.short (w.resize f) D :=
  fun x => ((LineExtensionBound.const _ w.C).smul (h.hour w x)).mono ha

lemma Small.resize_error {g} (h : Small w.J (f - g) w.E) :
    Small w.long (w.resize f - w.resize g) w.E := by
  rw [← w.resize_sub]
  exact h.resize.mono (by trop [])

lemma Priced.resize_error {g} (h : Priced w.toStrip (f - g) w.E) :
    Priced w.short (w.resize f - w.resize g) w.E := by
  rw [← w.resize_sub]
  exact h.resize w (by trop [])

/-! ## Resizing a trial -/

lemma Smooth.dt_resize {t} (h : Smooth w.J f) (ht : t ∈ w.long) :
    RankOneShear.dt (w.resize f) t = (w.C * w.C) • RankOneShear.dt f (w.hour t) := by
  funext x
  rw [mul_smul]
  exact (((h.slope (w.hour_long ht) x).scomp t (w.hour_deriv t)).const_smul w.C).deriv

lemma clap_scale (c : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) :
    clap univ (c • f) = c • clap univ f :=
  funext (clap_smul_post f c)

lemma scale_flux {t} (hf : Smooth w.J f) (ht : t ∈ w.long)
    {ν : 𝓡} {F G : AsymptoticVector3 → AsymptoticVector3}
    (he : dt f (w.hour t) = ccurl univ F + ν • clap univ (f (w.hour t)))
    (hg : ∀ x, G x = (w.C * w.C) • F x) :
    dt (w.resize f) t = ccurl univ G + (w.C * ν) • clap univ (w.resize f t) := by
  rw [hf.dt_resize ht, he, smul_add, Window.resize, clap_scale,
    show G = (w.C * w.C) • F from funext hg, ccurl_scale,
    mul_smul w.C ν, smul_comm ν w.C, ← mul_smul w.C w.C]

lemma cross_scale (c : 𝓡) (x y : AsymptoticVector3) :
    (c • x) ⨯₃ (c • y) = (c * c) • (x ⨯₃ y) := by
  rw [Bi.cross.smul_left, Bi.cross.smul_right, mul_smul]

section
variable [NearlyInternal.ColKernelTheory]

lemma resize_self {t} (hf : Smooth w.J f) (hs : Home w.J w.R f) (ht : t ∈ w.long) :
    selfVel (w.resize f) t = w.resize (selfVel f) t :=
  NearlyInternal.cBs_op.smul w.C (hf.slice (w.hour_long ht)) (hs.compact (w.hour_long ht))

namespace Evolves
variable {z : Stage} {ν t : 𝓡} (h : Evolves w.J w.R ν z)
include h

lemma resized_u (ht : t ∈ w.long) :
    (w.resized z).u t = w.resize z.u t := by
  change w.resize z.H t + selfVel (w.resize z.ω) t = _
  rw [resize_self h.ω h.ω_home ht]
  exact (smul_add ..).symm

lemma resized_v (ht : t ∈ w.long) :
    (w.resized z).v t = w.resize z.v t := by
  change w.resize z.h t + selfVel (w.resize z.η) t = _
  rw [resize_self h.η h.η_home ht]
  exact (smul_add ..).symm

lemma resized : Evolves w.long w.R (w.C * ν) (w.resized z) where
  H := h.H.resize
  h := h.h.resize
  ω := h.ω.resize
  η := h.η.resize
  H_home := h.H_home.resize
  h_home := h.h_home.resize
  ω_home := h.ω_home.resize
  η_home := h.η_home.resize
  ω_compact := h.ω_compact.resize
  η_compact := h.η_compact.resize
  H_sol := h.H_sol.resize
  h_sol := h.h_sol.resize
  ω_sol := h.ω_sol.resize
  η_sol := h.η_sol.resize
  eqn := by
    intro t ht
    rw [h.resized_u ht]
    exact scale_flux h.ω ht (h.eqn (w.hour_long ht)) (fun _ => cross_scale ..)
  tangent := by
    intro t ht
    rw [h.resized_u ht, h.resized_v ht]
    refine scale_flux h.η ht (h.tangent (w.hour_long ht)) ?_
    intro x
    rw [smul_add]
    exact congrArg₂ (· + ·) (cross_scale ..) (cross_scale ..)

end Evolves

variable {z b : Stage}

lemma Prepared.resized_shear (h : Prepared w z) :
    NilGeometry w.long 1 (w.resized z).u w.shearFee := by
  intro a b hab y hy
  have kb : MapsTo w.back (uIcc (w.hour a) (w.hour b)) (uIcc a b) := by
    intro t ht
    simpa only [w.back_hour] using w.back_mono.mapsTo_uIcc ht
  have sub : uIcc (w.hour a) (w.hour b) ⊆ w.J := by
    intro t ht
    simpa only [w.hour_back] using w.hour_long (hab (kb ht))
  have hy' : CTraj z.u (fun t => y (w.back t)) (uIcc (w.hour a) (w.hour b)) := by
    refine ⟨hy.ni.comp (w.back_regular.ni.mono (subset_univ _)) kb, fun t ht => ?_⟩
    refine ((hy.deriv _ (kb ht)).scomp t (w.back_deriv t).hasDerivWithinAt kb).congr_deriv ?_
    rw [h.resized_u (hab (kb ht)), Window.resize, Pi.smul_apply, w.hour_back,
      inv_smul_smul₀ w.C_pos.ne']
  obtain ⟨M, hm, k⟩ := h.shear sub hy'
  refine ⟨M, hm, fun t ht => ?_⟩
  rw [one_smul, h.resized_u (hab ht), Window.resize, jacobianWithin_scale]
  simpa only [w.back_hour] using! k _ (w.hour_mono.mapsTo_uIcc ht)

lemma Prepared.resized (h : Prepared w z) : Nominal w (w.resized z) where
  toEvolves := by simpa only [mul_zero] using h.toEvolves.resized
  shear := h.resized_shear
  u_size := (h.u_size.resize.congr (fun _ ht => h.resized_u ht)).mono (by trop [])
  H_size := h.H_size.resize.mono (by trop [])
  h_size := h.h_size.resize.mono (by trop [])
  η_size := h.η_size.resize.mono (by trop [])
  H_price := h.H_price.resize w (by trop [])
  h_price := h.h_price.resize w (by trop [])
  H_band := h.H_band.resize
  h_band := h.h_band.resize
  ω_band := h.ω_band.resize
  η_band := h.η_band.resize

lemma Matches.resized (h : Matches w z b) (p : Prepared w b) :
    Trial w (w.resized z) (w.resized b) w.heat where
  toEvolves := h.toEvolves.resized
  nom := p.resized
  either := .inl rfl
  H_error := h.H_error.resize_error
  h_error := h.h_error.resize_error
  H_price_error := h.H_price.resize_error
  h_price_error := h.h_price.resize_error
  H_band := h.H_band.resize
  h_band := h.h_band.resize
  ω_error := h.ω_error.resize_error
  η_error := by
    have k : Small w.short.I (w.resize (selfVel z.η - selfVel b.η)) (‖w.C‖ * w.E) :=
      (h.η_error.retime w.hour_short).scale w.C
    refine (k.mono (by trop [])).congr ?_
    intro t ht
    rw [w.resize_sub, Pi.sub_apply, Pi.sub_apply]
    exact congrArg₂ _ (resize_self h.η h.η_home (.inr ht)) (resize_self p.η p.η_home (.inr ht))

end

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelVectorSpace X X₀]

/-- Ticket along an affine time change. -/
public lemma Ticket.retime {s r : Strip} {f : 𝓡 → X} {l c B} (h : Ticket s f A)
    (hl : ∀ t, HasDerivAt l c t) (ht : ∀ z, l (r.tick z) = s.tick z)
    (le : A ≤ B) (le' : ‖c‖ * A ≤ B) :
    Ticket r (f ∘ l) B := by
  have d z (hz : z ∈ slit) : HasDerivAt (f ∘ l) (c • deriv f (s.tick z)) (r.tick z) := by
    refine HasDerivAt.scomp _ ?_ (hl _)
    rw [ht]
    exact (h.diff _ ⟨_, hz, rfl⟩).hasDerivAt
  refine ⟨?_, (h.fare.mono le).congr (fun z _ => congrArg f (ht z)),
    (((LineExtensionBound.const _ c).smul h.slope).mono le').congr (fun z hz => (d z hz).deriv)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (d z hz).differentiableAt

end

/-! ## The reading in internal units -/

namespace Window
variable (w : Window)

/-- Resize tests contragrediently, keeping the reading (apart from reparameterization). -/
def test (ψ : Field3) : Field3 :=
  fun t => w.C⁻¹ • ψ (w.hour t)

lemma reading_test (ψ f) :
    reading (w.test ψ) (w.resize f) = reading ψ f ∘ w.hour := by
  funext t
  apply congrArg spaceIntegral
  funext x
  rw [test, resize, Pi.smul_apply, Pi.smul_apply, smul_dotProduct, dotProduct_smul,
    inv_smul_smul₀ w.C_pos.ne']

lemma test_ok {ψ} (ht : Test w.toStrip w.R w.P ψ) :
    Test w.short w.R (w.P ^ 2) (w.test ψ) := by
  have d (t) (hs : t ∈ w.short.I) : dt (w.test ψ) t = dt ψ (w.hour t) := by
    funext x
    exact (((ht.smooth.slope (w.hour_short hs) x).scomp t (w.hour_deriv t)).const_smul
      w.C⁻¹).deriv.trans (inv_smul_smul₀ w.C_pos.ne' _)
  refine
    { smooth := (ht.smooth.retime w.hour_regular w.hour_short).scale _
      band := (ht.band.retime w.hour_short).scale _
      price := fun x => ((LineExtensionBound.const _ w.C⁻¹).smul
        (ht.price.hour w x)).mono (by trop [])
      slope_band := (ht.slope_band.retime w.hour_short).congr d
      slope_price := fun x => ((ht.slope_price.hour w x).congr ?_).mono (by trop []) }
  exact fun s hs => congrFun (d _ ⟨s, hs, rfl⟩) x

lemma return_ticket {f : 𝓡 → 𝓡} (h : Ticket w.short (f ∘ w.hour) A)
    {B} (le : A ≤ B) (le' : ‖w.C⁻¹‖ * A ≤ B) : Ticket w.toStrip f B := by
  have eq : f = f ∘ w.hour ∘ w.back := funext (fun t => congrArg f (w.hour_back t).symm)
  rw [eq]
  exact h.retime w.back_deriv w.back_tick le le'

end Window

/-! ## Main strip estimates -/

variable [NearlyInternal.ColKernelTheory] {b z : Stage} {ψ : Field3}

/-- Disk prices through slope for prepared vorticity readings. -/
public theorem nominal_ticket (hb : Prepared w b)
    (ht : Test w.toStrip w.R w.P ψ) :
    Ticket w.toStrip (reading ψ b.ω) (w.P ^ 10000) ∧
    Ticket w.toStrip (reading ψ b.η) (w.P ^ 10000) := by
  obtain ⟨ho, he, -⟩ := Trial.bound hb.resized.trial (w.test_ok ht)
  simp only [Window.resized, Window.reading_test] at ho he
  exact ⟨w.return_ticket ho (by trop []) (by trop []),
    w.return_ticket he (by trop []) (by trop [])⟩

/-- Disk prices through slope comparing vorticity readings. -/
public theorem compare_ticket (hb : Prepared w b) (hz : Matches w z b)
    (ht : Test w.toStrip w.R w.P ψ) :
    Ticket w.toStrip (reading ψ z.ω - reading ψ b.ω) (w.P ^ 10000 * w.E) ∧
    Ticket w.toStrip (reading ψ z.η - reading ψ b.η) (w.P ^ 10000 * w.E) := by
  obtain ⟨-, -, ho, he⟩ := Trial.bound (hz.resized hb) (w.test_ok ht)
  simp only [Window.resized, Window.reading_test] at ho he
  exact
    ⟨w.return_ticket (f := reading ψ z.ω - reading ψ b.ω) ho (by trop []) (by trop []),
     w.return_ticket (f := reading ψ z.η - reading ψ b.η) he (by trop []) (by trop [])⟩

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
