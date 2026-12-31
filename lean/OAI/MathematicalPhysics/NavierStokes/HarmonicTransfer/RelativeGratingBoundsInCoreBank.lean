module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Attested
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symb
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Relative grating bounds in the core bank

Compare the input to the nominal pedestal density, speed by speed.

* For the particle solver's large domain, against `nMax` (and for a
  narrow program, against `n0`). Keep startup weight.
* For positivity of incoming strands, against `nLive`. Its background
  has a very small blanket added to `n0`, to pay for the change to
  a nearby wide program.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale] {w : Width} {b : Skt} {i : Label} {a q : 𝓡}

namespace Attested

variable [Capacity]

theorem zero : Attested w 0 := by
  refine ⟨.zero, ?_, star_zero _⟩
  constructor <;> simp

variable [GratingSpectrum] [LaunchLaw]

theorem shift (h : Attested w b) (hq : q ∈ qBand.dom)
    (hne : spectra b i (a, q) ≠ 0) :
    Label.m i = 0 ∧ ∃ j : Label, Label.tl j = Label.tl i ∧ j.2 = i.2 ∧
      ‖Label.k j * q - Label.ω i‖ ≤ ‖rho‖ := by
  have hi : b i ≠ 0 := by
    intro hz
    rw [LaunchLaw.zero _ _ hz] at hne
    exact hne rfl
  refine ⟨h.axis _ hi, ?_⟩
  have H := (LaunchLaw.bounds h.toGrateShape).detune i
  rcases h.toGrateShape.k_or_d hi with hk | hd
  · obtain ⟨j, h₁, h₂, h₃⟩ := h.bend _ hk hi
    exact ⟨j, h₁, h₂, H j h₃ _ _ hq hne⟩
  · refine ⟨i, rfl, rfl, H i ?_ _ _ hq hne⟩
    exact (h.rateD _ hd).mono (fun _ _ => by positivity) (fun _ _ => by tfast)

end Attested

/-- Layer budget for either injection, relative to the relevant pedestal. -/
abbrev GratingSpectrum.rel : Cost where
  lo := Real.exp (-0.002)
  k := Real.exp (Ex.eps + 120 * Ex.D)
  d := Real.exp (-0.002)

omit [Scale] in
theorem rel_le (i : Label) : GratingSpectrum.rel.eval i ≤ Real.exp (-0.002) := by
  unfold Cost.eval
  split_ifs <;> tfast

omit [Scale] in
private theorem rel_nonneg (i : Label) : 0 ≤ GratingSpectrum.rel.eval i :=
  Cost.eval_nonneg ⟨Real.exp_nonneg _, Real.exp_nonneg _, Real.exp_nonneg _⟩ i

variable [KPop] [DPop] [DPopBounds] [BankPopBounds]

private abbrev kFee := ‖K‖⁻¹ ^ 2 / ‖D‖ ^ 100

private theorem pay (h : Grating w b) (hi : b i ≠ 0) (hd : GratingSpectrum.Detuning w i q) {M : ℝ}
    (hm : ‖n0 .core q‖ ≤ M) (hk : Label.isK i → kFee ≤ M) :
    ‖B‖ * gratingCost.eval i ≤ M * GratingSpectrum.rel.eval i := by
  rcases h.toGrateShape.k_or_d hi with ki | di
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hk ki) (rel_nonneg _))
    rw [Cost.eval_k _ ki, Cost.eval_k _ ki]
    tfast
  · rw [BankPopBounds.norm_n0_core,
      DPopBounds.floor _ ((hd.nearD di).trans_lt (by tfast))] at hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (max_le_iff.mp hm).2 (rel_nonneg _))
    rw [Cost.eval_d _ di, Cost.eval_d _ di]
    tfast

omit [DPop] [DPopBounds] [BankPopBounds] in
private theorem blanket_k [KPopBounds] (hd : GratingSpectrum.Detuning w i q) (ki : Label.isK i) :
    kFee ≤ ‖blanket q‖ :=
  KPopBounds.floor q (by rw [norm_div]; exact hd.nearK ki)

omit [DPopBounds] in
private theorem narrow_k [Capacity] [KBands] (hp : Programmed .narrow b) (hq : q ∈ qBand.dom)
    (hi : b i ≠ 0) (hd : GratingSpectrum.Detuning .narrow i q) (ki : Label.isK i) :
    kFee ≤ ‖n0 .core q‖ := by
  rw [BankPopBounds.norm_n0_core]
  refine le_max_of_le_left (KBands.floor (hp.ped rfl i ki hi) ?_)
  rw [div_sub' (qBand.ne hq), norm_div, norm_of_mem_qBand hq, div_one, norm_sub_rev, mul_comm q]
  exact hd.le

namespace GrateInjection

variable [GratingSpectrum] {g : Qpkt}

private theorem pedestal_size (hg : GrateInjection w b g) (h : Grating w b)
    (x) (hx : x ∈ qSlab.dom) {M : ℝ} (hm : ‖n0 .core x.2‖ ≤ M)
    (hk : ∀ i, b i ≠ 0 → GratingSpectrum.Detuning w i x.2 → Label.isK i → kFee ≤ M) :
    Packet.WAt g (pWeight x) x (M • GratingSpectrum.rel) := by
  intro i
  rw [Cost.eval_smul]
  by_cases hz : g i x = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (Wt.nonneg_eval ..) (mul_nonneg ((norm_nonneg _).trans hm) (rel_nonneg _))
  have hi : b i ≠ 0 := fun hi =>
    (norm_pos_iff.mpr hz).not_ge (((g i).norm_apply_le x).trans
      ((hg.norm i).trans (by rw [hi, norm_zero, mul_zero])))
  have hd := hg.detune _ _ hx hz
  apply (hg.size h.size x hx trivial i).trans
  rw [Cost.eval_smul]
  exact mul_le_mul_of_nonneg_left (pay h hi hd hm (hk i hi hd)) (Wt.nonneg_eval ..)

theorem pedestal_size_max [KPopBounds] (hg : GrateInjection w b g) (h : Grating w b)
    (x) (hx : x ∈ qSlab.dom) :
    Packet.WAt g (pWeight x) x (‖nMax .core x.2‖ • GratingSpectrum.rel) := by
  rw [BankPopBounds.norm_nMax_core]
  exact hg.pedestal_size h x hx (le_max_left ..) (fun _ _ hd ki =>
    (blanket_k hd ki).trans (le_max_right ..))

theorem pedestal_size_narrow [Capacity] [KBands] (hg : GrateInjection .narrow b g)
    (h : Grating .narrow b) (hp : Programmed .narrow b) (x) (hx : x ∈ qSlab.dom) :
    Packet.WAt g (pWeight x) x (‖n0 .core x.2‖ • GratingSpectrum.rel) :=
  hg.pedestal_size h x hx le_rfl fun _ => narrow_k hp hx.2

end GrateInjection

section

variable [GratingSpectrum] [LaunchLaw]

omit [KPop] [DPop] [DPopBounds] [BankPopBounds] in
private theorem spectra_bound (h : Grating w b) (i : Label) (x) :
    ‖spectra b i x‖ ≤ ‖B‖ * ‖b i‖ :=
  ((spectra b i).norm_apply_le _).trans ((LaunchLaw.bounds h.toGrateShape).norm _)

variable [Capacity] [KBands] [KPopBounds]

theorem Attested.spectra_live (h : Attested w b) (ht : TouchesNarrow b) (hq : q ∈ qBand.dom) :
    ‖spectra b i (a, q)‖ ≤ Real.exp (-0.002) * ‖nLive .core q‖ := by
  by_cases hz : spectra b i (a, q) = 0
  · rw [hz, norm_zero]
    positivity
  have hd := (LaunchLaw.bounds h.toGrateShape).speed _ _ _ hq hz
  rw [BankPopBounds.norm_nLive_core]
  by_cases hk : Label.isK i → kFee ≤ ‖n0 .core q‖
  · -- Basic pedestal suffices for full budget.
    have hi : b i ≠ 0 := fun hi => hz (by rw [LaunchLaw.zero _ _ hi]; rfl)
    apply (spectra_bound h.toGrating ..).trans
    apply (mul_le_mul_of_nonneg_left (h.toGrating.bound i) (norm_nonneg _)).trans
    apply (pay h.toGrating hi hd le_rfl hk).trans
    rw [mul_comm]
    exact mul_le_mul (rel_le i) (le_max_left ..) (norm_nonneg _) (Real.exp_nonneg _)
  · -- Weak pedestal at high carrier: outside spectral support of the
    -- narrow reference. Only the tiny difference needs paying for.
    obtain ⟨ki, hk⟩ := Classical.not_imp.mp hk
    obtain ⟨c, hc, he⟩ := ht
    have href : spectra c i (a, q) = 0 := by
      by_contra hn
      have hi : c i ≠ 0 := fun hi => hn (by rw [LaunchLaw.zero _ _ hi]; rfl)
      exact hk (narrow_k hc.toProgrammed hq hi
        ((LaunchLaw.bounds hc.toGrateShape).speed _ _ _ hq hn) ki)
    have hb := spectra_bound (h.toGrating.sub (hc.toGrating.widen w)) i (a, q)
    rw [map_sub, Pack.sub_apply, TrigonometricField.sub_apply, href, sub_zero] at hb
    apply hb.trans
    apply (mul_le_mul_of_nonneg_left (((b - c).norm_apply_le i).trans he) (norm_nonneg _)).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (blanket_k hd ki) (norm_nonneg _)).trans (le_max_right ..))
      (Real.exp_nonneg _))
    tfast

end

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
