module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ObservationCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DirectionalJets

/-! # Goals for the cylinder solver

Input data for finite jet prescription (Paper II, A11, “Independent
control of the jet and the cap”). A goal specifies desired observation
coordinates (using real parts) for the field in the bore, in terminal
units. Possibly **relative to a bias**, for the construction with
particle control. See the downstream `Rectification.Reads` for an example of the
precise convention (frame correction, time interval, etc.).

Here we check that the space of admissible requests is a box, and that
we can feed in suitable regular signals as requests. The goal can
change (e.g., trying to offset other fields); actually making the solver
meet such a target is part of a much larger fixed point problem.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

namespace Cap

private theorem macro_le (w) : ‖emissionTimescale‖⁻¹ ≤
    Width.tRate w := Time.le_sig.trans w.sig_le_tRate

/-- Scalar field on the time tile is slow at the given width. -/
abbrev Slow (w : Width) (f : TrigonometricField timeTile) :=
  f.Rate 1 (fun _ => Width.tRate w)

theorem Slow.of_narrow (w) {f : TrigonometricField timeTile} (hf : Slow .narrow f) : Slow w f :=
  hf.mono (fun _ _ => norm_nonneg sig) (fun _ _ => w.sig_le_tRate)

theorem Slow.of_macro (w) {f : TrigonometricField timeTile}
    (hf : f.Rate 1 (fun _ => ‖emissionTimescale‖⁻¹)) :
    Slow w f :=
  hf.mono (fun _ _ => by positivity) (fun _ _ => macro_le _)

theorem Slow.smul_real {w} {f : TrigonometricField timeTile} (hf : Slow w f) (x : 𝓡) :
    Slow w (x • f) := by
  rw [← IsScalarTower.algebraMap_smul (R := 𝓡) (A := 𝓒)]
  exact hf.smul _

theorem slow_disk (w) : IsDisk {f | Slow w f} where
  zero := TrigonometricField.Rate.zero
  add _ _ hf hg := TrigonometricField.Rate.add hf hg
  smul _ _ _ hf := Slow.smul_real hf _

theorem signal_box {ι : Type} [Fintype ι] (w : Width) {r : ℝ} (hr : 0 ≤ r) :
    IsBox {g : ι → TrigonometricField timeTile | ‖g‖ ≤ r ∧ ∀ l, Slow w (g l)} := by
  have eq : {g : ι → TrigonometricField timeTile | ‖g‖ ≤ r ∧ ∀ l, Slow w (g l)} =
      {g | ∀ l, g l ∈ Metric.closedBall 0 r ∩ {f | Slow w f}} := by
    ext
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg hr, forall_and]
  rw [eq]
  exact IsBox.pi' fun _ => (IsBox.closedBall hr).inter_closed (slow_disk w)
    (TrigonometricField.isClosed_rate (Time.rateOK (macro_le _)))

variable [Capacity]

/-- Target jet lanes (in Cauchy coordinates). -/
abbrev Goal := ObsKey degree → TrigonometricField timeTile

/-- Admissible goals. -/
def goalBox (w : Width) : Set Goal :=
  {g | ‖g‖ ≤ Real.exp (0.001 * Ex.g - 1) ∧ ∀ l, Slow w (g l)}

theorem goal_box (w) : IsBox (goalBox w) := signal_box w (Real.exp_pos _).le

theorem goalBox_narrow (w) : goalBox .narrow ⊆ goalBox w :=
  fun _ hg => ⟨hg.1, fun l => (hg.2 l).of_narrow w⟩

/-- Encoding regular real signals with quantitative bounds. -/
theorem build_goal (w : Width) {M : ℝ} (hM : 0 ≤ M)
    (r : ObsKey degree → 𝓡 → 𝓡) (hr : ∀ l, Regular (r l))
    (h : ∀ l, ∀ t ∈ timeTile.dom, JetBound {v | ‖v‖ ≤ w.tRate⁻¹} (r l) t M) :
    let g l := TrigonometricField.build timeTile (fun t => r l t)
    (‖g‖ ≤ M ∧ ∀ l, Slow w (g l)) ∧ ∀ l, ∀ t ∈ timeTile.dom, g l t = r l t := by
  intro g
  have eq l t (ht : t ∈ timeTile.dom) : g l t = r l t := TrigonometricField.build_apply
    ⟨(hr l).ofReal.mono (Set.subset_univ _), M, fun u hu =>
      (h l u hu).ofReal.mono_set fun _ hv =>
        (Time.mem_cap.mp hv).trans (by cases w <;> tfast)⟩ ht
  have jet l t (ht : t ∈ timeTile.dom) : JetBound {v | ‖v‖ ≤ w.tRate⁻¹} (g l) t M := by
    refine (h l t ht).ofReal.congr ?_
    filter_upwards [timeTile.isOpen.mem_nhds ht] using eq l
  have pos : 0 < w.tRate := lt_of_lt_of_le (by tfast) w.sig_le_tRate
  exact ⟨⟨(pi_norm_le_iff_of_nonneg hM).mpr
    (fun l => TrigonometricField.norm_le fun t ht => (jet l t ht).norm),
    fun l => ⟨M, fun t ht => (TrigonometricField.rateAt_single_iff_cjet pos ht).mpr (jet l t ht)⟩⟩,
      eq⟩

end Cap

variable [Capacity]

/-- A fixed (not controlled) jet contribution from the background waves,
to be combined with a commanded jet. This can be zero in the absence of
special protective waves. As for the commanded jet, it is the real part
that specifies the target. -/
class Shade where
  bias : ObsKey degree → TrigonometricField timeTile

/-- The jet bias vanishes. -/
class NoShade [Shade] : Prop where
  zero (l) : Shade.bias l = 0

/-- Nominal goal. This jet is fixed before varying the engine feed;
small adjustments will be allowed. This matters for solving across wake
phases: large variations of the jet could change the background of
those phases. If using a fixed bias (as for particle control), the
goal is relative to that bias. -/
class ElasticDrive.Demand where
  target : Cap.Goal
  good : target ∈ Cap.goalBox .narrow

/-- Single-layer emission intent (Cauchy coordinates of target jet, as real
signals on the entire time line with bounds on the macro scale). -/
class Intent where
  target : ObsKey degree → 𝓡 → 𝓡
  regular (l) : Regular (target l)
  bound (l t) : JetBound {v | ‖v‖ ≤ ‖emissionTimescale‖} (target l) t (Real.exp (0.001 * Ex.g - 1))

theorem Cap.intent_goal [Intent] :
    ∃ g ∈ goalBox .narrow, ∀ l, ∀ t ∈ timeTile.dom, cre (g l t) = Intent.target l t := by
  have le : Width.narrow.tRate⁻¹ ≤ ‖emissionTimescale‖ := by tfast
  obtain ⟨hg, eq⟩ := build_goal .narrow (Real.exp_pos _).le Intent.target Intent.regular
    fun l t _ => (Intent.bound l t).mono_set fun _ hv => le_trans hv le
  exact ⟨_, hg, fun l t ht => by rw [eq l t ht, cre_ofReal]⟩

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
