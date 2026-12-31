module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Program.RegularCommand
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.VacuumOfShortConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Retention
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.ExtendingToPhysicalPotential
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.Length
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The exact pre-match

Paper II, A17. The requested program lives in slot velocity units,
normalized on radius Rc. The inverse problem has delivered exact
observation coordinates in terminal units. Convert those to a
statement about the sum of the regular port readings of the actual
layer (with the impulse disabled) and regular incident.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Program

open Analysis.AsymptoticField Set Filter VJet Slot ThroughLayer ChamberSolution JoinedLayer
open scoped FastPack Topology

section
variable [Scale]

/-! ## The reading field

In a cavity of the vortex layer we have zero vorticity, hence vacuum,
in particular in the scaled coordinate used to measure the regular
jet. -/

private theorem local_ball : eball (1 / 8) ∈ 𝓝 (0 : AsymptoticVector3) :=
  (isOpen_lt continuous_clen continuous_const).mem_nhds
    (show clen (0 : AsymptoticVector3) < 1 / 8 by norm_num)

/-- Moving-frame center, in neck coordinates at terminal scale. -/
private def origin (t : 𝓡) : AsymptoticVector3 := (-(t * U)) • asymptoticUnitVec 2

variable [Params]

private theorem place (t y) :
    Slot.lab (term (slot t)) y = rStar • (origin t + y) := by
  rw [lab_term, center_slot, ← smul_add]; rfl

/-- Conversion of observations, from a field in slot velocity units (frame origin)
to one in terminal velocity units (neck origin). -/
private theorem convert_units {t : 𝓡}
    {v u : AsymptoticVector3 → AsymptoticVector3} (hr : RegularAt u (origin t))
    (h : v =ᶠ[𝓝 0] fun y => Nscl⁻¹ • vStar • u (origin t + y)) {d} (l : ObsKey d) :
    (emissionTimescale * Rc)⁻¹ * observe d v 0 l = observe d u (origin t) l := by
  have hu : RegularAt u (origin t + 0) := by rwa [add_zero]
  have hf := hu.comp ((RegularAt.const _).add .id)
  unfold observe
  rw [cds_congr_nhds h, ((RegularAt.const _).smul hf).cdr.cds_const_smul,
    hf.cdr.cds_const_smul, cds_comp_add_left, add_zero,
      vStar_eq, mul_comm Rc emissionTimescale, mul_smul,
    inv_smul_smul₀ Nscl_pos.ne', Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ (mul_pos emissionTimescale_pos Rc_pos).ne']

/-- The field being read in `inhale`. -/
private def glanced (s : 𝓡) (b : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  Nscl⁻¹ • (b (Slot.lab (term s) x) + boost)

private theorem cavity_vacuum [NearlyInternal.ColKernelTheory] {B H τ L} (h : Vortex.Evolving B H τ L)
    {p : 𝓡 × 𝓡} (hp : p ∈ B) {s : 𝓡} {U : Set AsymptoticVector3}
    (clear : ∀ x ∈ U, L p (Slot.lab (term s) x) = 0) :
    VJet.Vacuum (glanced s (L.b p)) U := by
  have rv : Regular (fun x => L.b p (Slot.lab (term s) x)) :=
    (h.reg_b.holdLeft hp).after (by fun_prop)
  refine ⟨((RegularOn.const _).smul (rv.add (.const boost))).mono (subset_univ _), ?_, ?_⟩
  · intro x _
    unfold glanced
    rw [cdiv_smul_post, (rv.regAt univ_mem).cdiv_add (.const _), cdiv_const, add_zero]
    unfold Slot.lab
    rw [cdiv_on_affine, h.cdiv_b hp, Pi.zero_apply, smul_zero, smul_zero]
  · intro x hx
    unfold glanced
    rw [ccurl_smul_post, (rv.regAt univ_mem).ccurl_add (.const _), ccurl_const, add_zero]
    unfold Slot.lab at clear ⊢
    rw [ccurl_on_affine, h.ccurl_b hp, Raw.ω, clear x hx]
    simp

/-! ## In the reading window -/

variable [EmissionCurve] [EmissionCurve.Props]
variable {t : 𝓡} (ht : t ∈ timeTile.dom)
include ht

private theorem clear {y} (hy : y ∈ eball (1 / 8)) :
    EmissionCurve.Shoal.Clear (origin t + y) 1 := by
  have small := (cmag_le_clen y).trans_lt hy
  exact ⟨one_pos, fun _ => EmissionCurve.Track.aperture_clear (Time.norm_le ht)
    (small.le.trans (by norm_num)) _ (show ‖(0 : 𝓡)‖ < 1 by simp)⟩

variable [Capacity] [Short]

private def sea (r : Request) (t : 𝓡) (x : AsymptoticVector3) : Fin 3 → 𝓒 :=
  (EmissionCurve.sea t x (Short.jump .full r)).2

private theorem reg_sea (r : Request) : RegularAt (sea r t) (origin t) := by
  have hx := clear ht (mem_of_mem_nhds local_ball)
  rw [add_zero] at hx
  exact ((EmissionCurve.JumpSolver.reg_sea _).snd.holdLeft (Segment.last_sub_full ht)).regAt
    (EmissionCurve.SolveTheory.domain_open.mem_nhds (EmissionCurve.SolveTheory.clear_iff.mp ⟨_, hx⟩))

variable [FarApart]
variable [MovingLoop] [MovingLoop.Wind] [Annals]
  [Tune] [Harp] [Seam.Floe] [Prelude] [CylinderEvolution.Route] [Finale]
  [Skyline] [Report] [ReportLaw] [Impulse.Record] [Retention]
variable (hl : t ∈ ChamberSolution.late) {σ : 𝓡} (hσ : σ ∈ disk)
include hl hσ

/-- This cavity doesn't meet the rail collar. The frozen old velocity has
vanished; only the correction is left. -/
private theorem cavity {p : Prompt} (hp : p.OK) {y} (hy : y ∈ eball (1 / 8)) :
    Annals.layer p.idle (slot t, σ) (Slot.lab (term (slot t)) y) = 0 ∧
    (Annals.layer p.idle).b (slot t, σ) (Slot.lab (term (slot t)) y) =
      vStar • Bore.re (sea (p.request σ) t (origin t + y)) := by
  have away := away_of_clear (clear ht hy) (by tfast)
  have e := (ReportLaw.news hp.idle).at_away hl hσ away
  have v := (Retention.idle hp σ (disk_loose hσ)).vac ⟨hl, Segment.last_sub_full ht⟩ away.outside
  rw [place]
  rw [v, short_vac] at e
  simp only [last_freezeSpeed ht, zero_smul, zero_add] at e
  exact e

variable [NearlyInternal.ColKernelTheory] [AnnalsLaw] [HarmColRecovery]

/-- The parent's layer readout, including the boost. -/
private theorem reads {p : Prompt} (hp : p.OK) (l : ObsKey degree) :
    (emissionTimescale * Rc)⁻¹ * observe degree (ceval (inhale degree (slot t)
      ((Annals.layer p.idle).b (slot t, σ)))) 0 l =
        cre (observe degree (sea (p.request σ) t) (origin t) l) +
        if l.i = 2 ∧ l.k = 0 then U else 0 := by
  have m : (slot t, σ) ∈ base hours := ⟨second_hours hl, hσ⟩
  let v := glanced (slot t) ((Annals.layer p.idle).b (slot t, σ))
  -- Recovery of derivatives from value projections requires vacuum.
  have hv : VJet.Vacuum v (eball (1 / 8)) :=
    cavity_vacuum (AnnalsLaw.historic hp.idle).toEvolving m
      (fun _ hy => (cavity ht hl hσ hp hy).1)
  have h := cds_cin_one degree (by norm_num) hv (vs := l.word.map asymptoticUnitVec)
    (by rw [List.length_map]; exact l.length_word_le)
  have g := reg_sea ht (p.request σ)
  rw [← PhysicalExtension.Finish.observe_real g]
  change _ * (cds _ _ (ceval (cin _ _ _ v)) _ _) = _
  rw [h]
  refine convert_units ((g.clm Bore.re).add (RegularAt.const _)) ?_ l
  filter_upwards [local_ball] with y hy
  dsimp only [v, glanced]
  rw [(cavity ht hl hσ hp hy).2, boost_eq, smul_add vStar, PhysicalExtension.breeze]

/-! ## Matching by coordinates -/

variable [Shade] [ElasticDrive.Demand] [ShortJet] [NoShade]
  [Incident.ChangeAirLaw]
  [Router] [RouterLaw] [Script] [Tunes]

private theorem pre_match (hn : 0 ≤ t) (c : Codec) {q : Both} (hq : q ∈ bothSet) :
    inhale degree (slot t) ((Annals.layer q.prompt.idle).b (slot t, σ)) +
      Slot.down (slot t) (q.2.slow.ret (slot t)) = port q.1 (t / emissionTimescale) := by
  have hp := Both.prompt_ok hq
  let r := q.prompt.request σ
  have hr : r.OK := hp.request (disk_loose hσ)
  -- Compare harmonic jets by sparse Cauchy data.
  apply c.injective
  funext l
  have e := (Incident.ChangeAirLaw.good hr.slow).reads.read l ht
  change cre (r.slow.report l t) = goalCode (Slot.down (slot t) (q.2.slow.ret (slot t))) l at e
  rw [map_add, Pi.add_apply, c.reads, ← e, goalCode, reads ht hl hσ hp, goalCode,
    ← Tunes.read hq.1 _ _ ht, add_right_comm]
  have ht' : -emissionTimescale / 2 ≤ t :=
    le_trans (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr emissionTimescale_pos.le) (by norm_num)) hn
  have h := ShortJet.emits r hr l t ht ht'
  rw [NoShade.zero, TrigonometricField.zero_apply, map_zero, zero_add] at h
  exact h

end

public theorem idle [NearlyInternal.ColKernelTheory] [HarmTheory] [HarmColRecovery] :
    WStep (Retention ReportLaw AnnalsLaw EmissionCurve.Props
      ShortJet NoShade RouterLaw Tunes Incident.ChangeAirLaw) (: IdleLaw) := by
  filter_upwards
  intros
  obtain ⟨c⟩ := codec
  refine ⟨fun {q} hq s hs σ hσ => ?_⟩
  have h1 := phi_zero ▸ phi_mono hs.1
  have h2 := phi_collar (le_mem_collar hs.2)
  have late := term_late.mpr
    ⟨after_of_le ((seam_onset.trans onset_lt_one).le.trans h1), h2⟩
  have h := pre_match (term_dom h2 h1) late hσ (term_one ▸ term_mono h1) c hq
  rw [slot_term, term_phi, mul_div_cancel_right₀ _ emissionTimescale_pos.ne'] at h
  exact h

end HarmonicTransfer.Program

end

end OAI.MathematicalPhysics.NavierStokes
