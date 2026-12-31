module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Light
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus

import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimates
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Flow
import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Testing the slits (III §RY, applied for IV RC)

Obtain aperture velocity tickets by testing the vorticity comparison
with smooth truncations of the Biot–Savart kernel. The probe can
move at constant velocity on the slit. The moving kernel and its
time derivative earn sharp fares from *spatial* jets; motion during
the slit is much smaller than the exclusion radius. Given clearance on both
vorticity supports, the test gives the velocity exactly.

Transferring tickets to child time and including both families
of apertures gives the full result `Lighting.lit`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

set_option autoImplicit false

@[expose] public section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField Set Repinning HarmonicTransfer Ports PressureFeedback RankOneShear
open scoped FastCol

variable [Scale] [Params]

def beam (m : 𝓡) : Set 𝓡 :=
  late m ∪ Slot.phi '' calm

variable [Return.Baseline]

def Shield (I : Set 𝓡) (z : RankOneShear.Stage) : Prop :=
  ∀ t ∈ I, ∀ y ∈ watch t, ∀ x, ‖x - y‖ ≤ (tier 350)⁻¹ →
    z.ω t x = 0 ∧ z.η t x = 0

/-- Data for one slit, for the nominal and varied field comparison. -/
structure Floodlight (w : Window) (z b : RankOneShear.Stage) (f g : Field3) (A : ℝ) : Prop where
  r : w.R = tier 620
  budget : w.P ^ 10000 * w.E ≤ A
  prep : Prepared w b
  match_strip : Matches w z b
  clearance : Shield w.I z ∧ Shield w.I b
  value : EqOn f (selfVel z.ω - selfVel b.ω) w.I
  dot : EqOn g (selfVel z.η - selfVel b.η) w.I

end StableCascade.ReturnCalibration

end

/-! ## Moving kernels -/

namespace StableCascade.RankOneShear

open Analysis.AsymptoticField Set MovingDomain Filter
open scoped Topology FastCol RankOneShear.CostScope

variable [Scale]

section
variable {s : RankOneShear.Strip} {f g : 𝓡 → 𝓡} {A : ℝ}

theorem Strip.isOpen (h : s.width ≠ 0) : IsOpen s.I :=
  (isOpenMap_add_left s.center).comp (Homeomorph.mulLeft₀ _ h).isOpenMap _ isOpen_slit

theorem Ticket.congr (hf : RankOneShear.Ticket s f A) (hw : s.width ≠ 0)
    (h : EqOn g f s.I) : RankOneShear.Ticket s g A where
  diff t ht := (hf.diff t ht).congr_of_eventuallyEq
    (h.eventuallyEq_of_mem ((Strip.isOpen hw).mem_nhds ht))
  fare := hf.fare.congr (fun _ ht => h ⟨_, ht, rfl⟩)
  slope := hf.slope.congr fun _ ht =>
    (h.eventuallyEq_of_mem ((Strip.isOpen hw).mem_nhds ⟨_, ht, rfl⟩)).deriv_eq

theorem Ticket.mono (hf : RankOneShear.Ticket s f A) {B} (h : A ≤ B) : RankOneShear.Ticket s f B :=
  ⟨hf.diff, hf.fare.mono h, hf.slope.mono h⟩

/-- Three scalar tickets cover a vector one. -/
lemma Ticket.pi {f : 𝓡 → AsymptoticVector3} (h : ∀ i, RankOneShear.Ticket s (fun t => f t i) A) :
    RankOneShear.Ticket s f A := by
  have d t (ht : t ∈ s.I) := hasDerivAt_pi.mpr (fun i => ((h i).diff t ht).hasDerivAt)
  have ha := (h 0).fare.nonneg
  refine ⟨fun t ht => (d t ht).differentiableAt, LineExtensionBound.pi ha (fun i => (h i).fare), ?_⟩
  exact (LineExtensionBound.pi ha fun i => (h i).slope).congr fun _ hz => (d _ ⟨_, hz, rfl⟩).deriv

end

namespace Lamp

variable {w : RankOneShear.Window} {p v : AsymptoticVector3}

/-- The test field from a moving kernel centered on the probe. -/
def shine (p v : AsymptoticVector3)
    (k : AsymptoticVector3 → AsymptoticVector3) : RankOneShear.Field3 :=
  fun t x => k (p + t • v - x)

variable {k : AsymptoticVector3 → AsymptoticVector3} {A : ℝ}

theorem spatial (h : CSymbol w.R⁻¹ k A) :
    RankOneShear.Band w.I w.R (shine p v k) := by
  intro t _
  unfold shine
  simp only [sub_eq_add_neg]
  exact ⟨_, (h.affine _ (-ContinuousLinearMap.id 𝓡 AsymptoticVector3)
    (fun x => (norm_neg x).le)).jetNorm⟩

theorem temporal (h : CSymbol w.R⁻¹ k A)
    (ha : A ≤ w.P) (hv : ‖v‖ ≤ w.R) :
    RankOneShear.Priced w.toStrip (shine p v k) w.P := by
  intro x
  have e (t) : shine p v k (w.tick t) x =
      k ((p + w.center • v - x) + t • (w.width • v)) := by
    dsimp [shine, RankOneShear.Strip.tick]
    rw [add_smul, smul_smul, mul_comm t]
    abel_nf
  simp_rw [e]
  apply LineExtensionBound.mono _ ha
  refine fare_of_cjet h.reg isOpen_univ (fun _ _ => trivial)
    (fun _ _ => h.jetNorm _) w.r_big ?_
  have hw : ‖w.width‖ ≤ ‖w.C‖ :=
    HasSolidNorm.solid (w.width_le.trans (le_abs_self _))
  change ‖w.r • w.width • v‖ ≤ _
  rw [norm_smul, norm_smul]
  trop [hv, hw]

theorem dt_shine (h : Regular k) :
    RankOneShear.dt (shine p v k) = shine p v (dirDerivWithin univ v k) := by
  ext t x : 2
  exact (hasDerivAt_dirDerivWithin_comp (h.regAt univ_mem).diff ((dc_affine p v t).sub_const x)).deriv

theorem test (hv : ‖v‖ ≤ w.R) (h : CSymbol w.R⁻¹ k (w.R ^ 2)) :
    RankOneShear.Test w.toStrip w.R w.P (shine p v k) := by
  have d := h.cd' (inv_pos.mpr w.R_pos) v
  refine ⟨?_, spatial h, temporal h (by trop []) hv, ?_, ?_⟩
  · refine ⟨_, isOpen_univ, subset_univ _, ?_⟩
    exact h.reg.after (by fun_prop)
  · rw [dt_shine h.reg]
    exact spatial d
  · rw [dt_shine h.reg]
    exact temporal d (by trop [hv]) hv

end Lamp
end StableCascade.RankOneShear

/-! ## Construction of probes and transfer between clocks -/

namespace StableCascade.ReturnCalibration.Lighting

open Analysis.AsymptoticField Set HarmonicTransfer Ports Repinning MovingDomain StableCascade
open RankOneShear
open scoped FastCol

section

variable [Scale] {A : ℝ}

variable [Params] [FarApart] {m : 𝓡} {d : Dial}

/-- Nondegenerate slits suffice (on any such slit we also learn the
center price). -/
theorem focus {t} {f : 𝓡 → AsymptoticVector3} (hd : d.OK)
    (h : ∀ w ∈ d.width t, w ≠ 0 → RankOneShear.Ticket ⟨t, w⟩ f A) :
    Focus d t f A := by
  intro w hw
  simp only [smul_eq_mul, mul_comm _ w]
  rcases ne_or_eq w 0 with hw' | rfl
  · exact ⟨(h w hw hw').fare, (h w hw hw').slope⟩
  · simp only [zero_mul, add_zero]
    obtain ⟨w, p, q⟩ := NormedField.exists_norm_lt 𝓡 (hd.span_pos t)
    obtain ⟨-, a, b⟩ := h w (hd.small q) (norm_pos_iff.mp p)
    exact ⟨(LineExtensionBound.const _ _).mono
      (by simpa [Strip.tick] using a.bound zero_mem_slit),
      (LineExtensionBound.const _ _).mono
        (by simpa [Strip.tick] using b.bound zero_mem_slit)⟩

variable [Return.Baseline] {f : RankOneShear.Field3}

/-- A test path through observations, affine in parent slot time. -/
structure Probe (m : 𝓡) (d : Dial) (s : RankOneShear.Strip) (y : 𝓡 → AsymptoticVector3) : Prop where
  center : s.center ∈ beam m
  width : s.width ∈ d.width s.center
  ne : s.width ≠ 0
  speed : ∃ p v : AsymptoticVector3, ‖v‖ ≤ tier 620 ∧ y = fun t => p + t • v
  watches : ∀ t ∈ s.I, y t ∈ watch t

open Slot

/-- To see both families of apertures with their slope prices, it
suffices to honor velocity tickets for probes. -/
theorem sharp (hd : d.OK)
    (h : ∀ {s y}, Probe m d s y → RankOneShear.Ticket s (fun t => f t (y t)) A) : Sharp d m f A where
  outside t ht x hx := by
    refine focus hd fun w hw hn => ?_
    have probe : Probe m d ⟨t, w⟩ (fun _ => sendAt x) :=
      ⟨.inl ht, hw, hn, ⟨sendAt x, 0, by rw [norm_zero]; positivity, by simp⟩,
        fun _ _ => .inl ⟨_, hx, rfl⟩⟩
    exact h probe
  inside t ht x hx := by
    refine focus hd fun w hw hn => ?_
    let s : RankOneShear.Strip := ⟨phi t, w / Nscl ^ 2⟩
    have eq (z) : phi (t + z • w) = s.tick z := by
      simp only [s, Strip.tick, phi, smul_eq_mul]
      ring
    have probe : Probe m d s (fun u => receiveAt u x) := by
      refine ⟨.inr ⟨_, ht, rfl⟩, hd.phi_width hw,
        div_ne_zero hn (pow_ne_zero _ Nscl_pos.ne'), ?_, ?_⟩
      · refine ⟨receiveAt 0 x, -boost, ?_, ?_⟩
        · rw [norm_neg, norm_boost, Slot.axial, vStar_eq]
          tfast
        · funext u
          simp only [receiveAt, Slot.center, sub_smul, smul_neg, zero_smul]
          abel
      · rintro _ ⟨z, hz, rfl⟩
        exact .inr (.inl ⟨⟨_, hd.same_hours ht.1 (hd.clock.same_slit ht.1 hw hz), eq z⟩,
          _, hx, rfl⟩)
    exact (h probe).retime hasDerivAt_phi
      (fun z => by simpa [Strip.tick, mul_comm z] using eq z) le_rfl
      (mul_le_of_le_one_left (h probe).fare.nonneg (by tfast))

/-! ## Read the floodlight -/

variable [NearlyInternal.ColKernelTheory]

/-- With clearance, apply vorticity ticket comparison to obtain velocity tickets. -/
theorem transfer {w : RankOneShear.Window} {y z b g} (probe : Probe m d w.toStrip y)
    (l : Floodlight w z b f g A) (i : Fin 3) :
    RankOneShear.Ticket w.toStrip (fun t => f t (y t) i) A ∧
      RankOneShear.Ticket w.toStrip (fun t => g t (y t) i) A := by
  obtain ⟨p, v, speed, rfl⟩ := probe.speed
  rw [← l.r] at speed
  obtain ⟨k, hk, read⟩ := RankOneShear.bs_test i (inv_pos.mpr w.R_pos)
  let ψ := Lamp.shine p v k
  obtain ⟨h, h'⟩ := RankOneShear.compare_ticket l.prep l.match_strip
    (ψ := ψ) (Lamp.test speed (by simpa using hk))

  have id {c ν} (e : RankOneShear.Evolves w.J w.R ν c) (gap : Shield w.I c) {t} (ht : t ∈ w.I) :
      RankOneShear.selfVel c.ω t (p + t • v) i = RankOneShear.reading ψ c.ω t ∧
      RankOneShear.selfVel c.η t (p + t • v) i = RankOneShear.reading ψ c.η t := by
    have hj : t ∈ w.J := .inr ht
    have clear x (hx : ‖p + t • v - x‖ ≤ w.R⁻¹) := gap t ht _ (probe.watches t ht) x
      ((norm_sub_rev ..).trans_le (hx.trans (by rw [l.r]; tfast)))
    exact ⟨read (e.ω.slice hj) (e.ω_home.compact hj) _ (fun x hx => (clear x hx).1),
      read (e.η.slice hj) (e.η_home.compact hj) _ (fun x hx => (clear x hx).2)⟩

  have iz {t} := id l.match_strip.toEvolves l.clearance.1 (t := t)
  have ib {t} := id l.prep.toEvolves l.clearance.2 (t := t)
  -- Nonzero width lets us transfer the slope tickets by agreement on a neighborhood.
  refine ⟨Ticket.congr (Ticket.mono h l.budget) probe.ne ?_,
    Ticket.congr (Ticket.mono h' l.budget) probe.ne ?_⟩
  · exact fun t ht => by simp only [l.value ht, Pi.sub_apply, (iz ht).1, (ib ht).1]
  · exact fun t ht => by simp only [l.dot ht, Pi.sub_apply, (iz ht).2, (ib ht).2]

/-- A supply of flooded slits gives both families of aperture tickets, through slope. -/
public theorem lit (hd : d.OK) {g : RankOneShear.Field3}
    (supply : ∀ s : RankOneShear.Strip, s.center ∈ beam m → s.width ∈ d.width s.center →
      ∃ w z b, w.toStrip = s ∧ Floodlight w z b f g A) :
    Sharp d m f A ∧ Sharp d m g A := by
  have both {s y} (p : Probe m d s y) :
      RankOneShear.Ticket s (fun t => f t (y t)) A ∧
        RankOneShear.Ticket s (fun t => g t (y t)) A := by
    obtain ⟨_, _, _, rfl, l⟩ := supply s p.center p.width
    exact ⟨Ticket.pi (fun i => (transfer p l i).1),
      Ticket.pi (fun i => (transfer p l i).2)⟩
  exact ⟨sharp hd (fun p => (both p).1), sharp hd (fun p => (both p).2)⟩

end

end StableCascade.ReturnCalibration.Lighting

end

end OAI.MathematicalPhysics.NavierStokes
