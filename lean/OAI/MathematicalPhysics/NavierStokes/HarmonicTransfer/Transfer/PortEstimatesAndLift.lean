module

public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.LiftOfSolution
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.MetricSpace.Ultra.Pi
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.JetHistoriesWithRateProfile
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.Port
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.TaylorMatching
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

/-!
# Port estimates and lift

Leading-degree matching, clearance and two reading radii give very
accurate matching even through a further range of degrees.
This is for the high-degree jets used in later assembly
(`Slot.highPort`), not necessary for matching as such in Paper II.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open Harmonic.SolidHarmonic NormEstimates
open PotentialTheory.BiotSavart VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Transfer

open AsymptoticField Slot Match Program TwoRegionControl Set Metric
open VJet hiding up down
open scoped FastNormed FastCol FastVector FastRealJet FastVJet

section

variable [Scale] [p : Params] [FarApart]

private theorem center_est {s} (hs : s ≤ last) (hl : 1 ≤ s) : ‖Slot.center s‖ < 1 := by
  rw [norm_center]
  trop [AsymptoticField.norm_mono (sub_nonneg.mpr hl) (sub_le_sub_right hs 1), norm_last_sub_one]

variable [Capacity] [Capacity.PortLaw]

public theorem tiny_scale [HarmColShift] {j : Col (VJet highPort)} {r : 𝓡}
    (hj : ccut degree j = 0) (ha : ‖j‖ ≤ price) (hr : ‖r‖ ≤ Real.exp (-p.S 1050)) :
    ‖cscale r j‖ ≤ liftError :=
  (norm_cscale_small hj (hr.trans portRatio_lt.le)).trans
    ((mul_comm ..).trans_le (tiny_decay (ha.trans (by trop [])) (norm_nonneg r) hr le_rfl))

end

/-! ## Emission approximation -/

section

variable [Scale] [p : Params] [Capacity] [Nominal] [Event] [Stress]

private theorem induces [NearlyInternal.ColKernelTheory] [Proper] [Foundation]
    {s} (hs : s ≤ last) : ∃ t f, Induced t f (source s) := by
  let t := max s Nominal.launch
  have ht : t ∈ Icc Nominal.launch last :=
    ⟨le_max_right .., max_le hs (launch_lt_one.trans one_lt_last).le⟩
  have e : source s = Nominal.fade s • combo t := by
    funext y
    rw [source, Pi.smul_apply]
    rcases le_total s Nominal.launch with h | h
    · rw [Proper.fade_early h, zero_smul, zero_smul]
    rw [show t = s from max_eq_left h]
  rw [e]
  exact ⟨_, _, (combo_induced ht).smul _⟩

public theorem emits [NearlyInternal.ColKernelTheory] [HarmColOutgoing] [Proper] [Foundation]
    {s} (hs : s ≤ last) : Outgoing (source s) readRad := by
  obtain ⟨t, f, h⟩ := induces hs
  rw [h.bs]
  refine outgoing_cBs h.reg (fun x hx => h.support x (fun hx' => ?_)) h.div
  exact hx'.1.not_gt (one_lt_norm_readRad.trans_le
    ((AsymptoticField.norm_mono readRad_pos.le hx.le).trans_eq
    (norm_clen x)))

variable [Commission] [Echo]

private theorem input {s} (hs : s ≤ last) : ‖Event.J (psi s)‖ ≤ emitAmp :=
  (Echo.sing _ (le_mem_collar ((psi_mono hs).trans_eq psi_last))).norm

end

section

variable [Scale] [p : Params] [Capacity] [Nominal] [Event] [Stress] [Commission] [Echo]
  [FarApart] [Capacity.PortLaw] [HarmCol] [HarmColShift] [HarmColOutgoing]

private theorem shifted {s} (hs : s ≤ last) {x : AsymptoticVector3}
    (hx : 1 < ‖x‖) (hr : ‖x‖⁻¹ ≤ portRatio) :
    JetBound {z | ‖z‖ ≤ ‖x‖} (singField s (Event.J (psi s)) -
      couter (up s (Event.J (psi s)))) x liftError := by
  rcases le_total s 1 with he | he
  · simp only [singularPort_psi_eq_zero Echo.negative he, Pi.sub_def, map_zero,
      singField, couter_zero, smul_zero, sub_self]
    exact (JetBound.const _).mono (norm_zero.trans_le (Real.exp_pos _).le)
  let j := Nscl • cscaleOut Nscl (Event.J (psi s))
  have hj : ‖j‖ ≤ readBound := by
    unfold j
    trop [input hs, norm_cscaleOut_le_one (show 1 ≤ ‖Nscl‖ by trop []) degree]
  have e : singField s (Event.J (psi s)) = fun y => couter j (-Slot.center s + y) := by
    funext y
    rw [singField, sub_eq_neg_add, couter_smul, couter_cscaleOut _ Nscl_pos]
  have eu : up s (Event.J (psi s)) = ctranslateOut (-Slot.center s) j :=
    by unfold j; rw [map_smul]; rfl
  rw [e, eu]
  exact (ctranslateOut_tail j ((norm_neg _).trans_lt (center_est hs he)) hx).mono
    (tiny_decay hj (by positivity) hr (by omega))

/-- Panorama on the exterior side. Three terms: re-expansion of the singular
child, tail in reading the source, and the very small warp residual. -/
private theorem emission [NearlyInternal.ColKernelTheory] [Proper] [Foundation] [Exterior]
    (s) (hs : s ∈ Icc 0 last) (x : AsymptoticVector3) (hx : scalePowerNorm (0.5 * Ex.ap) ≤ ‖x‖) :
    JetBound (closedBall 0 1)
      (source s + singField s (Event.J (psi s)) - couter (Event.J s)) x liftError := by
  have far : ‖readRad‖ < ‖x‖ := by trop [hx]
  have large := one_lt_norm_readRad.trans far
  have h := shifted hs.2 large (by trop [hx])
  let dirs := {z : AsymptoticVector3 | ‖z‖ ≤ ‖x‖}
  have g : JetBound dirs (source s - couter (broadcast s)) x liftError := by
    have tail := cout_tail degree readRad_pos (emits hs.2)
      (fun y hy => Exterior.bound _ hs y (one_lt_norm_readRad.trans_eq hy.symm)) far
    exact tail.mono (tiny_decay (by trop []) (by positivity) (by trop [hx]) (by omega))
  let j := Event.J s - preWarp broadcast Event.J s
  have e : JetBound dirs (couter j) x liftError := by
    refine (cjet_couter j (norm_pos_iff.mp (zero_lt_one.trans large))).mono ?_
    rw [max_eq_left (inv_le_one_of_one_le₀ large.le), one_pow, mul_one]
    have hj : ‖j‖ ≤ warpError := Echo.warp.error s hs.2
    trop [hj, hx]
  have add (a b : Col (VJet degree)) : couter (a + b) = couter a + couter b :=
    funext (couter_add a b)
  rw [show Event.J s = (broadcast s + up s (Event.J (psi s))) + j from
      (add_sub_cancel ..).symm,
    add, add, ← sub_sub, add_sub_add_comm]
  exact ((g.add_same h).sub_same e).mono_set
    (fun _ hv => (mem_closedBall_zero_iff.mp hv).trans large.le)

end

public theorem panoramic [HarmCol] [HarmColShift] [NearlyInternal.ColKernelTheory]
    [HarmColRecovery] [HarmColOutgoing] :
    WStep (FarApart Capacity.PortLaw Proper Foundation Echo Exterior)
      (: Panoramic) := by
  filter_upwards
  intros
  have match_ := Echo.exact_eq
  exact ⟨fun s hs => jetBound_plate_sub_regular s hs (match_ s hs),
    fun s hs => cds_plate_eq_cds_regular hs (match_ s hs), emission⟩

/-! ## Time prices after lift -/

section

variable [Scale] [p : Params] {f g : Wave highPort}

private theorem High.add (hf : High f) (hg : High g) : High (fun s => f s + g s) where
  reg := hf.reg.add hg.reg
  jet s hs := (hf.jet s hs).add_same (hg.jet s hs)
  der s hs := by
    rw [deriv_fun_add (hf.jet s hs).reg.diff (hg.jet s hs).reg.diff]
    exact um_add (hf.der s hs) (hg.der s hs)

private theorem High.sub (hf : High f) (hg : High g) : High (fun s => f s - g s) where
  reg := hf.reg.sub hg.reg
  jet s hs := (hf.jet s hs).sub_same (hg.jet s hs)
  der s hs := by
    rw [deriv_fun_sub (hf.jet s hs).reg.diff (hg.jet s hs).reg.diff]
    exact um_sub (hf.der s hs) (hg.der s hs)

private theorem high_map {d} {F : Wave d} (L : Col (VJet d) →L[𝓡] Col (VJet highPort))
    {A B : ℝ}
    (reg : RegularOn F band) (jet : ∀ s ∈ band, JetBound (widths s) F s A)
    (der : ∀ s ∈ band, ‖deriv F s‖ ≤ B)
    (cost : max (‖L‖ * A) (‖L‖ * B) ≤ price) :
    High (fun s => L (F s)) where
  reg := reg.clm L
  jet s hs := ((jet s hs).clm L).mono (le_of_max_le_left cost)
  der s hs := by
    change ‖deriv (L ∘ F) s‖ ≤ _
    rw [(L.hasFDerivAt.comp_hasDerivAt s (jet s hs).reg.diff.hasDerivAt).deriv]
    exact (L.le_opNorm_of_le (der s hs)).trans (le_of_max_le_right cost)

private theorem price_width (s) : price ≤ price * max 1 (rapid s) :=
  le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left ..)

private theorem high_active {a b} {d} {F : Wave d} {r : ℝ}
    (L : Col (VJet d) →L[𝓡] Col (VJet highPort))
    (h : Active a b F r) (hr : 0 < r) (hr' : r ≤ price)
    (cost : max (‖L‖ * r) (‖L‖ * (r * r)) ≤ price) :
    High (fun s => L (F s)) := by
  have jet s : JetBound (steps r) F s r :=
    (h.jet s).mono_set (fun _ hx => mem_closedBall_zero_iff.mpr hx)
  exact high_map L (h.reg.mono (subset_univ _))
    (fun s _ => (jet s).mono_set (steps_sub hr (hr'.trans (price_width s))))
    (fun s _ => deriv_of_jet hr (jet s)) cost

variable [FarApart]

private theorem widths_sub (s) : widths s ⊆ stepsAt s :=
  steps_sub ((Real.exp_pos _).trans_le (le_max_left ..)) (by trop [rapid_pos s])

variable [Capacity] [HarmColShift]

omit [FarApart] [Capacity] in
private theorem post {d e} (L : Col (VJet d) →L[𝓡] Col (VJet e)) :
    ‖(ccut highPort).comp L‖ ≤ ‖L‖ :=
  ((ccut highPort).opNorm_comp_le L).trans (mul_le_of_le_one_left (norm_nonneg _)
    (norm_ccut_le ..))

omit [FarApart] in
public theorem gap_high [Stress] [Event] [Delivered] : High gap := by
  have h := Delivered.high
  let L : Col (VJet highPort) →L[𝓡] Col (VJet highPort) :=
    (ccut highPort).comp (ccut degree)
  have cost : ‖L‖ * price ≤ price :=
    mul_le_of_le_one_left (Real.exp_pos _).le ((post _).trans (norm_ccut_le ..))
  exact h.sub (high_map L h.reg h.jet h.der (max_le cost cost))

variable [Nominal] [Commission] [Stress] [Event] [Echo]

private theorem regular_high :
    High (fun s => ccut highPort (Event.H s)) :=
  high_map (ccut highPort) (Echo.reg.mono (fun _ hs => hs.1))
    (fun s hs => (Echo.jet s hs.1).mono_set (widths_sub s))
    (fun s hs => Echo.der s hs.1)
    (by trop [norm_ccut_le degree highPort])

private theorem payload_high [Delivered] : High payload := regular_high.add gap_high

private theorem outgoing_high : High outgoing := by
  let L : Col (VJet degree) →L[𝓡] Col (VJet highPort) :=
    (ccut highPort).comp (cscaleOut Rc)
  have l : ‖L‖ ≤ 1 := (post _).trans (norm_cscaleOut_le_one (by trop []) _)
  exact high_map L (Echo.warp.reg_pre.mono (fun _ hs => hs.1))
    (fun s hs => (Echo.warp.jet_pre s hs.1).mono_set (widths_sub s))
    (fun s hs => Echo.warp.der_pre s hs.1) (by trop [l])

variable [Ready] [Foundation]

omit [FarApart] [HarmColShift] [Echo] in
private theorem active :
    Active tEnter tBack (Commission.rule.respond Event.wind Event.anchor) (e 140) :=
  Ready.adm.active Foundation.breeze Foundation.actuated

private theorem effective_high {m} (hm : Active tTurn tReset m (e 210)) :
    High (effective m) := by
  unfold effective
  simp only [map_sub]
  refine High.add (regular_high.sub (high_active (ccut highPort) active
     (Real.exp_pos _) (by trop [])
     (by trop [norm_ccut_le degree highPort]))) ?_
  let L : Col (VJet 2) →L[𝓡] Col (VJet highPort) :=
    (ccut highPort).comp (cscale Rc)
  have l : ‖L‖ ≤ (max 1 ‖Rc‖) ^ 2 := (post _).trans (norm_cscale_le ..)
  exact high_active L hm (Real.exp_pos _) (by trop []) (by trop [l])

end

/-! ## Cavity comparison and regular matching -/

/-- Control norm by evaluation. -/
private theorem of_eval [Scale] [HarmFrame] [HarmColRecovery]
    [HarmColShift] [HarmCol] {d} {j : Col (VJet d)} {A}
    (h : ∀ x : AsymptoticVector3, ‖x‖ ≤ 1 → ‖ceval j x‖ ≤ A) : ‖j‖ ≤ A := by
  have r := Reader.ball.norm_apply_le d ((regular_ceval_at_jetNorm j).ni.mono (subset_univ _))
    (fun x hx => h x (Reader.ball.norm_le_one hx))
  have e := cin_ceval j d one_pos 1
  rw [ccut_self, cscale_one] at e
  rw [← e, cin]
  simp only [div_one, one_smul, cscale_one]
  exact r

section

variable [Scale] [p : Params] [FarApart] [Capacity] [Capacity.PortLaw] [HarmColShift]

private theorem cut_low (j : Col (VJet degree)) :
    ccut degree (ccut highPort j) = j :=
  (ccut_ccut j ((min_le_left ..).trans Slot.degree_le)).trans (ccut_self j)

variable [Event] [Stress]

public theorem cut_gap (s) : ccut degree (gap s) = 0 := by
  rw [gap, map_sub, cut_low, sub_self]

public theorem tiny_gap [Delivered] {s} (hs : s ∈ band) {r : 𝓡} (hr : ‖r‖ ≤ Real.exp (-p.S 1050)) :
    ‖cscale r (gap s)‖ ≤ liftError :=
  tiny_scale (cut_gap s) (gap_high.jet _ hs).norm hr

variable [Nominal] [Commission] [Proper] [Foundation] [Echo]
  [HarmFrame] [NearlyInternal.ColKernelTheory]

/-- Resolve payload: low matching is exact, and gap supplies higher delivery. -/
private theorem resolve {s} (hs : s ∈ Icc 0 last) :
    payload s = delivery s + ccut highPort (down (phi s) (Event.H (phi s))) := by
  have reg := (clear hs).reg
  have r := reg.after ((RegularOn.const (1 / 8 : 𝓡)).smul
    (RegularOn.id (S := (univ : Set AsymptoticVector3))))
  have e : ccut degree (delivery s) = delivered s := by
    rw [delivery, delivered, inhale_reading, inhale_reading]
    exact ccut_cin (r.ni.mono (subset_univ _)) Slot.degree_le
  rw [payload, Echo.exact_eq _ hs, map_add, gap, e, add_comm _ (delivery s - _),
    ← add_assoc, sub_add_cancel]

variable [HarmCol] [HarmColRecovery]

private theorem cavity_high (s) (hs : s ∈ Icc 0 last) (x) (hx : ‖x‖ ≤ cabin) :
    JetBound (closedBall 0 cabin) (plate s - regField (payload s)) x liftError := by
  have e : plate s - regField (payload s) = viewTail highPort s := by
    rw [resolve hs, delivery, inhale_reading]
    funext y
    rw [Pi.sub_apply, plate_split, regField, regField, ceval_add, ceval_ccut _ Slot.degree_le,
      add_sub_add_right_eq_sub]
    rfl
  rw [e]
  apply ((clear hs).jet _ (by trop []) hx).mono
  have eq : cabin / ‖Rc‖ = Real.exp (-p.S 1068) := by
    rw [cabin, div_right_comm, div_self (norm_ne_zero_iff.mpr Rc_pos.ne'), one_div, Real.exp_neg]
  rw [eq, ← Real.exp_nat_mul]
  unfold highPort
  push_cast
  trop []

private theorem regular_match [Delivered] (s) (hs : s ∈ Icc 0 last) :
    ‖delivery s + down (phi s) (payload (phi s)) - payload s‖ ≤ liftError := by
  have t : phi s ∈ Icc 1 last := by simpa using phi_mono.mapsTo_Icc hs
  have b : phi s ∈ band := ⟨le_mem_collar t.2, .inl (zero_le_one.trans t.1)⟩
  rw [resolve hs, add_sub_add_left_eq_sub]
  -- At evaluation points this comes from evaluating only the gap
  -- (the low matched part of the payload cancels), far inside.
  apply of_eval
  intro x hx
  let y := Slot.center (phi s) + rStar • x
  have hy : ‖y‖ ≤ 1 := by unfold y; trop [center_est t.2 t.1, hx]
  have pos : Rc⁻¹ • Slot.center (phi s) + Nscl⁻¹ • x = Rc⁻¹ • y := by
    unfold y; rw [smul_add, smul_smul, rStar, div_eq_mul_inv,
      inv_mul_cancel_left₀ Rc_pos.ne']
  rw [ceval_sub, ceval_ccut _ Slot.degree_le, down, down, ceval_cdown, ceval_cdown,
    payload, ceval_add, ceval_ccut _ Slot.degree_le, smul_add, add_sub_cancel_left, pos,
    ← ceval_cscale]
  exact um_smul_left (by trop [])
    ((cjet_ceval_unit _ hy).norm.trans (tiny_gap b (by trop [])))

end

/-! ## Timing of effective jet -/

section

variable [Scale] [p : Params] [Capacity] [Nominal] [Commission] [Stress] [Event] [Foundation]

private theorem main [FarApart] [Proper] [Echo] (m s) (hs : s ≤ tBack) :
    effective m s = ccut highPort (cscale Rc (m s)) := by
  rw [effective, regularPort_eq_response Echo.agree hs, sub_self, map_zero, zero_add]

variable [Ready]

private theorem after {m} (hm : Active tTurn tReset m (e 210)) (s) (hs : tBack ≤ s) :
    effective m s = ccut highPort (Event.H s) := by
  rw [effective, active.after hs, hm.after (watch.reset_back.le.trans hs),
    sub_zero, map_zero, map_zero, add_zero]

end

/-! ## Exterior identity and high multipole residual -/

section

variable [Scale] [p : Params] [Capacity] [Nominal] [Commission] [Stress] [Event] [Echo]

private theorem early [Proper] [HarmFrame] (s) (hs : s ≤ Nominal.launch) :
    outgoing s = 0 := by
  rw [outgoing, preWarp_eq_zero Echo.negative (hs.trans launch_lt_one.le) (Proper.fade_early hs),
    map_zero, map_zero]

private theorem resized (s) (hs : phi s ∈ collar) :
    outgoing (warp s) = ccut highPort (cscaleOut Rc (Event.J s)) :=
  congrArg (fun j => ccut highPort (cscaleOut Rc j)) (Echo.warp.exact_warp s hs).symm

variable [FarApart] [Capacity.PortLaw] [HarmColShift]

private theorem singular (s) (hs : s ∈ collar) :
    singFieldR s (outgoing (warp (psi s))) = singField s (Event.J (psi s)) := by
  funext x
  rw [resized (psi s) (by rwa [phi_psi]), singFieldR, couter_ccut _ Slot.degree_le,
    couter_cscaleOut _ Rc_pos, smul_smul, mul_div_cancel₀ _ Rc_pos.ne', singField]

/-- Exterior match partner resized back to radius 1. -/
private def launchJet (s) :=
  exhale highPort (source s) + up s (ccut highPort (Event.J (psi s)))

variable [HarmShift]

omit [FarApart] [Capacity.PortLaw] in
private theorem zoom {s} (hs : s ∈ collar) :
    cscaleOut Rc (launchJet s) =
      exhaleR highPort (source s) + upR s (outgoing (warp (psi s))) := by
  rw [resized (psi s) (by rwa [phi_psi]), launchJet, map_add, exhaleR,
    cout_rescale, up, cscaleOut_cup _ Rc_pos, ccut_cscaleOut]
  rfl

omit [Commission] [Echo] in
private theorem launch_cut [HarmFrame] (s) (h : Regular (source s)) :
    ccut degree (launchJet s) = preWarp broadcast Event.J s := by
  have r := h.after ((RegularOn.const readRad).smul
    (RegularOn.id (S := (univ : Set AsymptoticVector3))))
  rw [launchJet, map_add, up, ccut_cup _ Slot.degree_le, cut_low, exhale,
    ccut_cout (r.ni.mono (subset_univ _)) Slot.degree_le]
  rfl

variable [HarmFrame] [Exterior]

omit [Capacity.PortLaw] [HarmShift] in
private theorem launch_bound {s} (hs : s ∈ Icc 0 last) (h : Regular (source s)) :
    ‖launchJet s‖ ≤ price := by
  refine um_add ?_ ?_
  · exact (norm_exhale_le le_rfl (h.ni.mono (subset_univ _))
      (fun x hx => Exterior.bound _ hs x (one_lt_of_readShell hx))).trans (by trop [])
  · rcases le_total s 1 with he | he
    · rw [singularPort_psi_eq_zero Echo.negative he, map_zero, map_zero, norm_zero]
      exact (Real.exp_pos _).le
    have hu := norm_cup_le highPort (show 1 ≤ ‖Nscl‖ by trop []) (Slot.center s)
    rw [max_eq_left (center_est hs.2 he).le, one_pow, mul_one] at hu
    rw [up]
    trop [input hs.2, hu, norm_ccut_le degree highPort]

/-- Match the *pre-warp* outgoing against re-expansion from the child at warped time.
Zoom to unit normalization before truncating. -/
private theorem exterior_match [NearlyInternal.ColKernelTheory] [Proper] [Foundation]
    (s) (hs : s ∈ Icc 0 last) :
    ‖exhaleR highPort (source s) + upR s (outgoing (warp (psi s))) - outgoing s‖ ≤
      liftError := by
  obtain ⟨_, _, h⟩ := induces hs.2
  have b := launch_bound hs h.v_regular
  rw [← zoom (le_mem_collar hs.2), outgoing, ccut_cscaleOut, ← map_sub,
    ← launch_cut s h.v_regular, cscaleOut, smul_apply]
  refine um_smul_left (by trop []) (tiny_scale ?_ ?_ (by trop []))
  · rw [map_sub, cut_low, sub_self]
  · trop [b, norm_ccut_le degree highPort, norm_ccut_le highPort degree]

end

public theorem liftStep [HarmCol] [HarmColShift] [NearlyInternal.ColKernelTheory] [HarmColRecovery]
    [HarmShift] [HarmFrame] :
    WStep (FarApart Capacity.PortLaw Proper Ready Foundation Echo Exterior Delivered)
      (: Lift) := by
  filter_upwards
  intros
  exact ⟨payload_high, outgoing_high, effective_high,
    early, singular, main, after, regular_match, exterior_match, cavity_high⟩

end HarmonicTransfer.Transfer

end

end OAI.MathematicalPhysics.NavierStokes
