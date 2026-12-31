module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Retention
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.JetHistoriesWithRateProfile
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColReadDisc
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Complex
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform

/-!
# Reading the port changes

Paper II A17: the idle-to-impulse corrections `F` and `G`.
After the kick, observe the change in the layer velocity.
In these observation regions this is given by the new jump,
with the corresponding quantitative gains; also extra far-field decay.
Apply pointwise bounds then harmonic projections.

* Ball near moving center: regular port supplied by the parent; the
  readout as a function of child time includes the frame and scale changes.
* Distant shell: singular port; own slot time for the readout.

This gives both change laws.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Impulse.Change

open Analysis.AsymptoticField Slot ThroughLayer ChamberSolution Match VJet Set Filter
open scoped FastPack Topology

/-!
## Observer lines

Locations, trajectory and gains of both types of reading.
The core estimates are pathwise on velocity. Bring a spacetime jet
onto each line, also bounding the ordinary derivative along the
line (a stronger gain than testing within the jet cap).
-/

section

variable [Scale] [Params] (r : Reader)

/-- Location as function of parent time, slot coords. -/
def atSlot (s : 𝓡) (X : AsymptoticVector3) : AsymptoticVector3 := match r with
  | .ball => Slot.lab (term s) ((1 / 8 : 𝓡) • X)
  | .shell => readRad • X

/-- Boost/rescale of parent velocity. -/
def view (v : AsymptoticVector3) : AsymptoticVector3 := match r with
  | .ball => Nscl⁻¹ • (v + boost)
  | .shell => v

/-- Readout time (slot) to parent slot time. -/
def parent (s : 𝓡) : 𝓡 := match r with
  | .ball => phi s
  | .shell => s

def opening : 𝓡 := match r with
  | .ball => onset
  | .shell => kick

def target : ℝ := match r with
  | .ball => scalePowerNorm (-2.3)
  | .shell => scalePowerNorm (-1.7)

/-- Location as function of terminal (parent) time, terminal coords. -/
def place (t : 𝓡) (X : AsymptoticVector3) : AsymptoticVector3 := match r with
  | .ball => (1 / 8 : 𝓡) • X - (t * U) • asymptoticUnitVec 2
  | .shell => rStar⁻¹ • readRad • X

def speed : AsymptoticVector3 := match r with
  | .ball => -(U • asymptoticUnitVec 2)
  | .shell => 0

def amplitude : ℝ := match r with
  | .ball => scalePowerNorm (-2.4)
  | .shell => scalePowerNorm (-3)

def unit : 𝓡 := match r with
  | .ball => Nscl⁻¹ * vStar
  | .shell => vStar

lemma atSlot_eq (s X) : atSlot r s X = rStar • place r (term s) X := by
  cases r
  · exact lab_eq ..
  · exact (smul_inv_smul₀ rStar_pos.ne' _).symm

/-- Required clearance. -/
def reach : ℝ := match r with
  | .ball => 1
  | .shell => EmissionCurve.span

def slope : 𝓡 := match r with
  | .ball => (Nscl ^ 2)⁻¹ / hStar
  | .shell => 1 / hStar

/-- Observer line in terminal spacetime. -/
def path (X : AsymptoticVector3) (s : 𝓡) :=
  (term (parent r s), place r (term (parent r s)) X)

def line : 𝓡 →L[𝓡] 𝓡 × AsymptoticVector3 :=
  (ContinuousLinearMap.id 𝓡 𝓡).smulRight ((slope r) • (1, speed r))

omit [Params] in
lemma line_apply (s) : line r s = (s * slope r) • (1, speed r) := by rw [mul_smul]; rfl

lemma path_eq (X : AsymptoticVector3) :
    path r X = fun s => path r X 0 + line r s := by
  funext s
  rw [line_apply, path, path]
  have e : term (parent r s) = term (parent r 0) + s * slope r := by
    rw [← sub_eq_iff_eq_add', term_sub_term]
    cases r
    · simp only [parent, phi_sub_phi, slope]
      ring
    · simp only [parent, slope]
      ring
  rw [e]
  apply Prod.ext
  · simp
  cases r
  · simp only [Prod.snd_add, Prod.smul_snd, place, speed]
    rw [add_mul, add_smul, ← sub_sub, smul_neg, ← mul_smul, sub_eq_add_neg _ ((_ * U) • _)]
  · simp [place, speed]

variable {s : 𝓡}

lemma from_kick : opening r ≤ s ↔ kick ≤ parent r s := by
  cases r
  · exact phi_strictMono.le_iff_le.symm
  · rfl

lemma after_kick : opening r < s ↔ kick < parent r s := by
  cases r
  · exact phi_strictMono.lt_iff_lt.symm
  · rfl

variable [FarApart]

lemma rate_le (hs : opening r < s) :
    rate (term (parent r s)) * ‖slope r‖ ≤ rapid s := by
  rw [rate_after ((after_kick r).mp hs)]
  have h₀ : 0 < ‖hStar‖ := by tfast
  cases r
  · rw [slope, norm_div, norm_inv (Nscl ^ 2), norm_pow, ← mul_div_assoc,
      mul_assoc, mul_div_cancel_left₀ _ h₀.ne', ← div_eq_mul_inv]
    rw [div_le_iff₀' (by tfast)]
    exact rapid_phi_le hs.le
  · rw [slope, norm_div, norm_one, ← mul_div_assoc, mul_one, mul_div_cancel_left₀ _ h₀.ne']
    exact le_rfl

omit [Params] [FarApart] in
lemma speed_le : ‖speed r‖ ≤ 1 := by
  cases r
  · rw [speed, norm_neg, norm_smul, norm_asymptoticUnitVec]
    tfast
  · rw [speed, norm_zero]; exact zero_le_one

lemma line_mem (hs : opening r < s) {v} (hv : v ∈ steps (rapid s)) :
    line r v ∈ steps (rate (term (parent r s))) ×ˢ {d | ‖d‖ ≤ 1} := by
  let t := term (parent r s)
  have h : ‖v * slope r‖ ≤ (rate t)⁻¹ := by
    rw [norm_mul, ← one_div, le_div_iff₀ (rate_pos _), mul_assoc, mul_comm ‖slope r‖]
    exact (mul_le_mul hv (rate_le r hs)
      (mul_nonneg (rate_pos _).le (norm_nonneg _)) (inv_pos.mpr (rapid_pos s)).le).trans_eq
        (inv_mul_cancel₀ (rapid_pos s).ne')
  rw [line_apply]
  refine ⟨?_, ?_⟩
  · change ‖(v * slope r) * 1‖ ≤ _
    rwa [mul_one]
  · have h' : 1 ≤ rate t := le_trans (by tfast) (le_max_left width⁻¹ _)
    change ‖(v * slope r) • speed r‖ ≤ 1
    rw [norm_smul]
    exact ProductBound.le_one (h.trans (inv_le_one_of_one_le₀ h')) (norm_nonneg _) (speed_le r)

lemma path_jet (hs : opening r < s) {X} {W : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    (h : JetBound (steps (rate (term (parent r s))) ×ˢ {d | ‖d‖ ≤ 1}) W
      (path r X s) (amplitude r))
    (hd : ‖dirDerivWithin univ (1, 0) W (path r X s)‖ ≤ 1) :
    JetBound (steps (rapid s)) (W ∘ path r X) s (amplitude r) ∧
      ‖dirDerivWithin univ 1 (W ∘ path r X) s‖ ≤ ‖slope r‖ := by
  have hv : ‖dirDerivWithin univ (0, speed r) W (path r X s)‖ ≤ 1 := by
    refine ((h.cd (v := (0, speed r)) ⟨?_, speed_le r⟩).norm).trans (by cases r <;> tfast)
    show ‖(0 : 𝓡)‖ ≤ _
    rw [norm_zero]
    exact (inv_pos.mpr (rate_pos _)).le
  rw [path_eq] at h hd hv ⊢
  refine ⟨JetBound.comp_affine _ _ h (fun _ => line_mem r hs), ?_⟩
  have e : dirDerivWithin univ 1 (W ∘ (fun y => path r X 0 + line r y)) s =
      dirDerivWithin univ (line r 1) W (path r X 0 + line r s) :=
    h.reg.cdr.cds_comp_affine _ _ [1]
  rw [e, line_apply, one_mul,
    show ((1 : 𝓡), speed r) = (1, 0) + (0, speed r) by simp,
    dirDerivWithin, map_smul, norm_smul, map_add]
  exact mul_le_of_le_one_right (norm_nonneg _) (um_add hd hv)

end

/-!
## Signal

The change in the velocity sample is our signal.
On the window where the parent time is available,
projecting gives the correction exactly; everywhere else in the
readout interval we are strictly before the opening and the correction
is simply zero.
-/

section

variable [Scale] [Params] (r : Reader)

omit [Params] in
lemma regular_parent : Regular (fun s => parent r s) := by
  cases r <;> simp only [parent, phi, div_eq_mul_inv] <;> fun_prop

def available : Set 𝓡 := parent r ⁻¹' hours

lemma available_open : OpenRep (available r) :=
  open_hours.preimage (regular_parent r).ni

lemma available_of_le [FarApart] {s} (hs : s ∈ collar) (e : opening r ≤ s) :
    s ∈ available r := by
  have he := (from_kick r).mp e
  refine mem_preimage.mpr (second_hours ⟨after_of_le ?_, ?_⟩)
  · exact (seam_onset.trans (onset_lt_one.trans one_lt_kick)).le.trans he
  · cases r
    · exact phi_collar hs
    · exact hs

lemma parent_term [FarApart] {s} (hs : s ∈ collar) (e : opening r < s) :
    term (parent r s) ∈ clock.dom :=
  term_mem (mem_preimage.mp (available_of_le r hs e.le)).2 ((after_kick r).mp e).le

variable [Capacity]

/-- Renormalization on velocity jets. -/
def scale : Col (VJet degree) →L[𝓡] Col (VJet degree) := match r with
  | .ball => cscale (1 / (1 / 8))
  | .shell => cscaleOut (1 / readRad)

lemma norm_scale [FarApart] [HarmColShift] [Capacity.PortLaw] :
    ‖scale r‖ ≤ Real.exp 1 := by
  cases r
  · exact (norm_cscale_le_one (by tfast) _).trans ((Real.one_le_exp_iff).mpr zero_le_one)
  · exact norm_read_le degree_le

variable [Annals]

def sample (p : Prompt) (σ s : 𝓡) (X : AsymptoticVector3) :=
  view r ((Annals.layer p).b (parent r s, σ) (atSlot r (parent r s) X))

def signal (p : Prompt) (σ s) := sample r p σ s - sample r p.idle σ s

/-- Port reading (unsubtracted). -/
def reading (p : Prompt) (σ s) := scale r (r.apply degree (sample r p σ s))

/-- Generic correction; unfolds to `F` or `G`. -/
def correction (p : Prompt) (σ s : 𝓡) :=
  if s ≤ opening r then 0 else reading r p σ s - reading r p.idle σ s

end

section

wvariable AnnalsLaw
variable (r : Reader) {p : Prompt} (hp : p.OK) {σ s : 𝓡}
include hp

lemma idle (hσ : σ ∈ disk) (hs : s ∈ hours) (he : s ≤ kick) :
    (Annals.layer p).b (s, σ) = (Annals.layer p.idle).b (s, σ) :=
  congrArg Raw.b (AnnalsLaw.idle hp (s, _) ⟨hs, hσ⟩ he)

lemma agree (hσ : σ ∈ disk) (hs : s ∈ available r) :
    correction r p σ s = reading r p σ s - reading r p.idle σ s := by
  unfold correction
  split_ifs with e
  · have h : parent r s ≤ kick := not_lt.mp (mt (after_kick r).mpr e.not_gt)
    unfold reading sample
    rw [idle hp hσ (mem_preimage.mp hs) h, sub_self]
  · rfl

variable [NearlyInternal.ColKernelTheory]

lemma reg_sample : RegularOn (fun q => sample r p q.1.1 q.1.2 q.2)
    ((disk ×ˢ available r) ×ˢ r.domain) := by
  have hv : Regular (view r) := by cases r <;> unfold view <;> fun_prop
  have ha : Regular (fun x : 𝓡 × AsymptoticVector3 => atSlot r x.1 x.2) := by
    cases r <;> simp only [atSlot, lab_term, Slot.center] <;> fun_prop
  have ht : RegularOn (fun q => parent r q.1.2) ((disk ×ˢ available r) ×ˢ r.domain) :=
    (regular_parent r).after RegularOn.id.fst.snd
  exact (hv.after (((AnnalsLaw.historic hp).toEvolving.reg_b).comp
    ((ht.prod RegularOn.id.fst.fst).prod (ha.after (ht.prod RegularOn.id.snd)))
    fun _ h => ⟨⟨mem_preimage.mp h.1.2, h.1.1⟩, trivial⟩)).congr fun _ _ => rfl

lemma reg_signal : RegularOn (fun q => signal r p q.1.1 q.1.2 q.2)
    ((disk ×ˢ available r) ×ˢ r.domain) :=
  (reg_sample r hp).sub (reg_sample r hp.idle)

lemma ni_signal (hσ : σ ∈ disk) (hs : s ∈ available r) :
    NearlyInternalOn (signal r p σ s) r.domain :=
  (reg_signal r hp).ni.holdLeft (x := (σ, s)) ⟨hσ, hs⟩

variable [HarmFrame]

lemma proj (hσ : σ ∈ disk) (hs : s ∈ available r) :
    correction r p σ s = scale r (r.apply degree (signal r p σ s)) := by
  have h : (σ, s) ∈ disk ×ˢ available r := ⟨hσ, hs⟩
  rw [agree r hp hσ hs, signal, r.apply_sub _ ((reg_sample r hp).ni.holdLeft h)
    ((reg_sample r hp.idle).ni.holdLeft h), map_sub]
  rfl

lemma reg_correction [FarApart] : RegularOn (Function.uncurry (correction r p)) (disk ×ˢ collar) := by
  have ho := open_disk.prod (available_open r)
  have hf : r.Family (fun x => signal r p x.1 x.2) (disk ×ˢ available r) :=
    .mk ho.isOpen (reg_signal r hp)
  refine (RegularOn.union ?_ ?_ (open_disk.prod (OpenRep.Iio (opening r))) ho).mono ?_
  · exact (RegularOn.const 0).congr fun _ hx => ite_eq_left (mem_Iio.mp hx.2).le
  · exact ((hf.reg_apply degree).clm (scale r)).congr fun _ hx => proj r hp hx.1 hx.2
  · intro x hx
    rcases lt_or_ge x.2 (opening r) with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, available_of_le r hx.2 h⟩

end

/-!
## Jump readout

The moving aperture is well separated from the boundary;
at distant points we have even more clearance and obtain
the extra decay.
-/

section

open EmissionCurve.Shoal (Clear)

variable [Scale] [Params] (r : Reader)

variable [FarApart] [EmissionCurve] [EmissionCurve.Props]

omit [FarApart] in
lemma one_le_reach : 1 ≤ reach r := by
  cases r
  · exact le_rfl
  · exact EmissionCurve.one_le_span

omit [FarApart] in
lemma clear_distant {x} (hx : EmissionCurve.span < ‖x‖) : Clear x (reach .shell) :=
  ⟨one_pos.trans_le (one_le_reach _), fun z =>
    hx.le.trans ((EmissionCurve.SolveTheory.clear_far x hx).away z)⟩

lemma clear {t} (ht : t ∈ clock.dom) {X} (hX : X ∈ r.domain) :
    Clear (place r t X) (reach r) := by
  cases r
  · have h : cmag ((1 / 8 : 𝓡) • X) ≤ 1 / 4 := by
      rw [cmag_smul, abs_of_nonneg (by norm_num)]
      linarith [(cmag_le_clen X).trans (Reader.clen_ball hX).le]
    rw [place, sub_eq_add_neg, ← neg_smul, add_comm]
    exact ⟨one_pos, fun _ => EmissionCurve.Track.aperture_clear (norm_clock ht) h _
      (show ‖(0 : 𝓡)‖ < 1 by simp)⟩
  · apply clear_distant
    rw [place, norm_smul, norm_smul, norm_cshell hX]
    tfast

variable [Capacity] [Record]

/-- Velocity induced by the impulse jump. -/
def wave (p : Prompt) (σ : 𝓡) (q : 𝓡 × AsymptoticVector3) :=
  Bore.re ((EmissionCurve.sea q.1 q.2 (Record.jump p σ)).2)

variable [Skyline] [Short] [RecordOK]

omit [EmissionCurve.Props] in
lemma rig_wave (q) : RigOn (fun z => wave z.1 z.2 q) (promptSet ×ˢ disk) := by
  intro f hf hm
  exact (Addendum.disc_current
    ((RecordOK.jump.mono (prod_mono Subset.rfl disk_loose)) hf hm) q.1 q.2).snd

variable {p : Prompt} (hp : p.OK) {σ : 𝓡} (hσ : σ ∈ disk)
include hp hσ

lemma wave_jet {t x} (ht : t ∈ clock.dom) (hx : Clear x (reach r)) :
    JetBound (steps (rate t) ×ˢ {d | ‖d‖ ≤ 1}) (wave p σ) (t, x) (amplitude r) := by
  obtain ⟨F, g, h⟩ := (RecordOK.good hp (disk_loose hσ)).budget
  have b := EmissionCurve.JumpSolver.sea_bound (h t ht) ht hx
  refine JetBound.mono_set (P := _ ×ˢ {d | ‖d‖ ≤ reach r}) ?_
    (prod_mono Subset.rfl fun _ e => le_trans e (one_le_reach r))
  cases r
  · exact (Asymptotic.CJet.b_re b.v).mono (by rw [min_self]; tfast)
  · exact (Asymptotic.CJet.b_re b.decay_v).mono (by tfast)

lemma wave_cost {t x} (ht : t ∈ clock.dom) (hx : Clear x (reach r)) :
    ‖dirDerivWithin univ (1, 0) (wave p σ) (t, x)‖ ≤ 1 := by
  have hm := EmissionCurve.SolveTheory.clear_iff.mp ⟨_, hx⟩
  have hr := (EmissionCurve.JumpSolver.reg_sea (Record.jump p σ)).regAt
    ((clock.isOpen.prod EmissionCurve.SolveTheory.domain_open).mem_nhds (x := (t, x)) ⟨ht, hm⟩)
  unfold wave; rw [hr.snd.cdr.dirDerivWithin_clm,
    hr.cdr.dirDerivWithin_snd, EmissionCurve.JumpSolver.sea_dt _ ht hm]
  have hd := (EmissionCurve.JumpSolver.sea_basic
    (EmissionCurve.Shoal.derivative (Record.jump p σ)) ht hx).v
  rw [min_self] at hd
  exact ((Asymptotic.CJet.b_re hd).norm.trans (div_le_div_of_nonneg_right
    (RecordOK.good hp (disk_loose hσ)).derivative_norm (by tfast))).trans (by tfast)

end

/-!
## Reading the change in the annals

The signal of velocity change at each observation point agrees with
the induced wave after opening (in appropriate units). This gives
the bounds and analytic dependence there. Combine with our raw
regularity through the opening, and project.
-/

section

wvariable ReportLaw Retention EmissionCurve.Props

variable (r : Reader) {p : Prompt} (hp : p.OK) {σ : 𝓡} (hσ : σ ∈ disk) {s : 𝓡}
include hp hσ

lemma velocity (ht : term s ∈ clock.dom) {x} (hx : EmissionCurve.Shoal.Clear x (reach r)) :
    (Annals.layer p).b (s, σ) (rStar • x) - (Annals.layer p.idle).b (s, σ) (rStar • x) =
      vStar • wave p σ (term s, x) := by
  have ha := away_of_clear hx (lt_of_lt_of_le (by tfast) (one_le_reach r))
  have h₁ := ((ReportLaw.news hp).at_away (clock_late ht) hσ ha).2
  have h₂ := ((ReportLaw.news hp.idle).at_away (clock_late ht) hσ ha).2
  rw [slot_term] at h₁ h₂
  rw [h₁, h₂,
    (Retention.kick hp σ (disk_loose hσ)).vac ht ha.outside,
    (Retention.idle hp σ (disk_loose hσ)).vac ⟨clock_late ht, clock_short ht⟩ ha.outside,
    ← smul_sub, kick_vac, Prod.snd_add, add_sub_cancel_left]
  rfl

lemma signal_eq (hs : s ∈ collar) (e : opening r < s)
    {X} (hX : X ∈ r.domain) :
    signal r p σ s X = unit r • wave p σ (path r X s) := by
  have ht := parent_term r hs e
  rw [signal, Pi.sub_apply, sample, sample, atSlot_eq]
  have E := velocity r hp hσ ht (clear r ht hX)
  cases r
  · rw [view, view, ← smul_sub, add_sub_add_right_eq_sub, E, ← mul_smul]; rfl
  · exact E

wvariable RecordOK

lemma signal_jet (hs : s ∈ collar) (e : opening r < s)
    {X} (hX : X ∈ r.domain) :
    JetBound (steps (rapid s)) (fun y => signal r p σ y X) s (‖unit r‖ * amplitude r) ∧
      ‖dirDerivWithin univ 1 (fun y => signal r p σ y X) s‖ ≤ ‖unit r‖ * ‖slope r‖ := by
  have ht := parent_term r hs e
  have h := clear r ht hX
  obtain ⟨hj, hd⟩ := path_jet r e (wave_jet r hp hσ ht h) (wave_cost r hp hσ ht h)
  have hv' : (fun y => signal r p σ y X) =ᶠ[𝓝 s]
      fun y => unit r • (wave p σ ∘ path r X) y := by
    filter_upwards [collar_open.mem_nhds hs, lt_mem_nhds e] with y hy he
    exact signal_eq r hp hσ hy he hX
  refine ⟨((JetBound.const _).smul hj).congr hv', ?_⟩
  have ha := cds_congr_nhds (S := univ) hv' [1]
  simp only [cds] at ha
  rw [ha, hj.reg.cdr.dirDerivWithin_const_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

wvariable AnnalsLaw
variable [HarmFrame] [NearlyInternal.ColKernelTheory]

omit hp hσ in
lemma rig_correction (hs : s ∈ collar) :
    RigOn (fun z => correction r z.1 z.2 s) (promptSet ×ˢ disk) := by
  intro f hf hm
  rcases le_or_gt s (opening r) with e | e
  · simp only [correction, ite_eq_left e]
    exact Disc.const _
  · have a := available_of_le r hs e.le
    have hsig {X} (hX : X ∈ r.domain) :
        Disc (fun z => signal r (f z).1 (f z).2 s X) :=
      ((Disc.const (unit r)).smul (rig_wave (path r X s) hf hm)).congr fun _ hz =>
        (signal_eq r (hm _ hz).1 (hm _ hz).2 hs e hX).symm
    exact ((r.apply_disc degree (f := fun z => signal r (f z).1 (f z).2 s)
      (fun _ hz => ni_signal r (hm _ hz).1 (hm _ hz).2 a) (fun _ => hsig)).map (scale r)).congr
      fun _ hz => (proj r (hm _ hz).1 (hm _ hz).2 a).symm

variable [HarmColShift] [Capacity.PortLaw]

lemma measured (hs : s ∈ collar) :
    JetBound (steps (rapid s)) (correction r p σ) s (target r) ∧
    ‖deriv (correction r p σ) s‖ ≤ scalePowerNorm 8 := by
  rcases le_or_gt s (opening r) with e | e
  · have h : RegularAt (correction r p σ) s :=
      ((reg_correction r hp).holdLeft hσ).regAt (collar_open.mem_nhds hs)
    have hz : ∀ y ≤ s, correction r p σ y = 0 := fun _ hy => ite_eq_left (hy.trans e)
    refine ⟨jet_left_zero h hz (by cases r <;> tfast), ?_⟩
    rw [deriv_left_zero h hz, norm_zero]
    tfast
  · have a := available_of_le r hs e.le
    have ho := (available_open r).isOpen
    have he : correction r p σ =ᶠ[𝓝 s] fun y =>
        scale r (r.apply degree (signal r p σ y)) :=
      (ho.eventually_mem a).mono fun _ => proj r hp hσ
    have hfam : r.Family (signal r p σ) (available r) :=
      .mk ho ((reg_signal r hp).comp (S := available r ×ˢ r.domain)
        (f := fun x => ((σ, x.1), x.2))
          (((RegularOn.const σ).prod RegularOn.id.fst).prod RegularOn.id.snd)
        (fun _ hx => ⟨⟨hσ, hx.1⟩, hx.2⟩))
    constructor
    · have h := hfam.apply_cjet degree a (fun _ hX => (signal_jet r hp hσ hs e hX).1)
      exact ((h.clm (scale r)).mono ((mul_le_mul_of_nonneg_right (norm_scale r)
        h.nonneg).trans (by cases r <;> tfast))).congr he
    · have hf := (hfam.reg_apply degree).regAt (ho.mem_nhds a)
      have h := hfam.norm_cds_apply_le degree a [1] (fun _ hX => (signal_jet r hp hσ hs e hX).2)
      rw [he.deriv_eq, ← derivWithin_univ, ← dirDerivWithin_one, hf.cdr.dirDerivWithin_clm]
      exact ((scale r).le_opNorm _).trans ((mul_le_mul (norm_scale r) h (norm_nonneg _)
        (Real.exp_pos _).le).trans (by cases r <;> tfast))

omit hp hσ in
lemma sharp : Sharp (correction r) (opening r) (target r) where
  clear := ⟨collar_open, fun _ hp => reg_correction r hp, fun _ => rig_correction r⟩
  early _ _ _ h := ite_eq_left h
  jet _ hp _ hσ _ hs := (measured r hp hσ hs).1
  der _ hp _ hσ _ hs := (measured r hp hσ hs).2

end

public theorem step [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmColShift] :
    WStep (AnnalsLaw ReportLaw Retention
      EmissionCurve.Props RecordOK Capacity.PortLaw)
    (: JoinedLayer.ChangeLaw) := by
  filter_upwards with cfg
  intros
  exact {
    regular := sharp .ball
    singular := sharp .shell
    agreeF := fun _ hp _ hσ _ hs => agree .ball hp hσ (mem_preimage.mpr hs)
    agreeG := fun _ hp _ hσ _ hs => agree .shell hp hσ (mem_preimage.mpr hs) }

end HarmonicTransfer.Impulse.Change

end

end OAI.MathematicalPhysics.NavierStokes
