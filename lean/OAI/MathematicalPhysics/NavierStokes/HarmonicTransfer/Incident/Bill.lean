module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Record
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Chain
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The incident bill on a material day

In slot coordinates:
* joint jets in the day-dependent boxes;
* spatial jets of one time derivative, *without* paying the
  (possibly very fast) day-dependent rate for that derivative.

Applies at seeds with clearance (no singular term needed before
time 1).

For an evaluation in either port the time derivative always uses
the same direction at all spatial points, the derivative of the
port and (when applicable) the drift of the center. Thus the
uniform bound on one time derivative of the *coefficient* (a
feature of actual matching) suffices.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Incident

open Analysis.AsymptoticField Slot Set
open Real (exp)
open Function (uncurry)
open scoped Matrix Matrix.Norms.Elementwise FastCol

namespace Invoice

open JoinedLayer Material Filter Metric
open scoped Topology

variable [Scale]

section Basic
variable {A D : ℝ} {f g : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {s : 𝓡} {x : AsymptoticVector3}

theorem add (hf : Bill A D f s x) (hg : Bill A D g s x) :
    Bill A D (fun p => f p + g p) s x where
  jet := hf.jet.add_same hg.jet
  lip := by
    refine (hf.lip.add_same hg.lip).congr ?_
    have e : Tendsto (fun y => (s, y)) (𝓝 x) (𝓝 (s, x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [e.eventually hf.jet.reg.eventually, e.eventually hg.jet.reg.eventually]
    exact fun _ h k => h.cdr.dirDerivWithin_add k.cdr _

theorem trace_left (hf : RegularAt f (s, x)) (hg : RegularAt g (s, x))
    (eq : ∀ᶠ p in 𝓝 (s, x), p.1 < s → g p = f p) (vs) :
    cds univ vs g (s, x) = cds univ vs f (s, x) := by
  have e : Tendsto (fun t => (t, x)) (𝓝 s) (𝓝 (s, x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  apply tendsto_nhds_unique_of_frequently_eq ((hg.cds vs).diff.continuousAt.tendsto.comp e)
    ((hf.cds vs).diff.continuousAt.tendsto.comp e)
  refine ((frequently_lt_nhds s).and_eventually (e.eventually eq.eventually_nhds)).mono ?_
  rintro t ⟨ht, he⟩
  apply cds_congr_nhds
  filter_upwards [he, continuous_fst.continuousAt.eventually (gt_mem_nhds ht)]
  exact fun _ h k => h k

/-- Transfer a bill across a time junction. -/
theorem left (hf : Bill A D f s x) (hg : RegularAt g (s, x))
    (eq : ∀ᶠ p in 𝓝 (s, x), p.1 < s → g p = f p) :
    Bill A D g s x where
  jet := ⟨hg, fun vs h => by
    rw [trace_left hf.jet.reg hg eq]
    exact hf.jet.bound vs h⟩
  lip := by
    apply hf.lip.congr
    have e : Tendsto (fun y => (s, y)) (𝓝 x) (𝓝 (s, x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [e.eventually eq.eventually_nhds,
      e.eventually hf.jet.reg.eventually, e.eventually hg.eventually]
    exact fun _ h k l => trace_left k l h [(1, 0)]

end Basic

/-!
## Evaluating a time-dependent coefficient
-/

variable [p : Params]

abbrev cost := exp (p.B 265)
abbrev buf := exp (p.B 240)

abbrev box (s : 𝓡) := Vortex.priceBaseDirs cost (spanWidth s)

structure Packet {d} (j : 𝓡 → Col (VJet d)) (s : 𝓡) : Prop where
  jet : JetBound (closedBall 0 (spanWidth s / cost)) j s buf
  der : ‖deriv j s‖ ≤ buf

theorem span_div (s : 𝓡) : spanWidth s / cost ≤ cost⁻¹ := by
  rw [← one_div]
  exact div_le_div_of_nonneg_right (spanWidth_le s) (Real.exp_pos _).le

section Eval
variable {s : 𝓡} {x : AsymptoticVector3} {d : ℕ} {j : 𝓡 → Col (VJet d)}

def target (d) :=
  {v : Col (VJet d) | ‖v‖ ≤ buf} ×ˢ {w : AsymptoticVector3 | ‖w‖ ≤ 1}

def addr (c : 𝓡) (v : AsymptoticVector3) (j : 𝓡 → Col (VJet d)) (q : 𝓡 × AsymptoticVector3) :=
  (j q.1, c • q.2 + q.1 • v + -v)

variable [FarApart] {c : 𝓡} {v : AsymptoticVector3}

open ContinuousLinearMap in
theorem addr_map (hc : ‖c‖ ≤ buf) (hv : ‖v‖ ≤ buf) (hj : Packet j s) :
    PositiveOrderJetBound (box s) (addr c v j) (s, x) (target d) := by
  let L : 𝓡 × AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
    c • snd _ _ _ + (fst _ _ _).smulRight v
  unfold addr
  apply PositiveOrderJetBound.prod
  · exact (hj.jet.comp_fst (fun _ h => h.1)).map
  · refine PositiveOrderJetBound.affine L _ (by simp) ?_
    intro q h
    change ‖c • q.2 + q.1 • v‖ ≤ 1
    trop [hc, hv, mem_closedBall_zero_iff.mp h.2,
      (mem_closedBall_zero_iff.mp h.1).trans (span_div _)]

omit [FarApart] in
theorem addr_dirDerivWithin (hj : Packet j s) (h : RegularAt (addr c v j) (s, x)) :
    dirDerivWithin univ (1, 0) (addr c v j) (s, x) = (deriv j s, v) := by
  rw [← h.dirDerivWithin_left, dirDerivWithin_one, derivWithin_univ]
  have g := (hasDerivAt_add_smul s (c • x) v).add_const (-v)
  exact HasDerivAt.deriv (hj.jet.reg.diff.hasDerivAt.prodMk g)

/-- Read a field (e.g. the exterior multipoles) on coefficient/position
data. For the time derivative, `addr_dirDerivWithin` lets us first differentiate
the field in a constant direction and then compose. -/
theorem eval {F : Col (VJet d) × AsymptoticVector3 → AsymptoticVector3}
    (hc : ‖c‖ ≤ buf) (hv : ‖v‖ ≤ buf) (hj : Packet j s)
    (h : JetBound (target d) F (addr c v j (s, x)) (buf ^ 2)) :
    Bill cost (spanWidth s) (fun q => F (addr c v j q)) s x := by
  have m := addr_map (x := x) hc hv hj
  refine ⟨(h.comp m).mono (by tfast), ?_⟩
  have sub : closedBall 0 1 ⊆ target d := by
    intro w hw
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hw
    exact ⟨hw.1.trans (by tfast), hw.2⟩
  have q := (h.dirDerivWithin_of_ball_subset zero_lt_one sub (deriv j s, v)).comp m
  have b : ‖(deriv j s, v)‖ * (buf ^ 2 / 1) ≤ cost := by
    rw [Prod.norm_def]
    trop [hj.der, hv]
  refine ((q.mono b).right ?_).congr ?_
  · exact fun _ h => ⟨mem_closedBall_self (by unfold spanWidth cost; positivity), h⟩
  have r : Tendsto (fun y => (s, y)) (𝓝 x) (𝓝 (s, x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [r.eventually m.reg.eventually,
    (m.reg.diff.continuousAt.tendsto.comp r).eventually h.reg.eventually] with y ry hy
  have hy' : RegularAt F (addr c v j (s, y)) := hy
  rw [hy'.cdr.dirDerivWithin_comp ry.cdr (mapsTo_univ _ _), addr_dirDerivWithin hj ry]

variable [VJet.ColFunctions]

theorem inner (hj : Packet j s) (hx : ‖x‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    Bill cost (spanWidth s) (fun q => VJet.ceval (j q.1) (c • q.2)) s x := by
  have a (q) : addr c 0 j q = (j q.1, c • q.2) := by simp [addr]
  have hz : max 1 ‖c • x‖ ≤ 1 := by trop [hc, hx]
  have h := VJet.cjet_ceval_joint hj.jet.norm hz
  rw [one_pow, mul_one, ← a (s, x)] at h
  simpa only [a, Function.uncurry] using eval (hc.trans (by tfast))
    (by rw [norm_zero]; tfast) hj (h.mono (by tfast))

theorem outer (hj : Packet j s) (hx : ‖Nscl‖⁻¹ < ‖x - center s‖) :
    Bill cost (spanWidth s) (fun q => singField q.1 (j q.1) q.2) s x := by
  let v := Nscl • boost
  let y := Nscl • (x - center s)
  have a (q) : addr Nscl v j q = (j q.1, Nscl • (q.2 - center q.1)) := by
    simp only [addr, Slot.center, v, sub_smul, one_smul, smul_sub, smul_comm Nscl q.1]
    rw [sub_sub_eq_add_sub, sub_eq_add_neg]
  have hy : 1 ≤ ‖y‖ := by
    unfold y
    trop [hx]
  have h := VJet.cjet_couter_far hj.jet.norm hy
  have h' : JetBound (target d) (fun q => Nscl • uncurry VJet.couter q)
      (addr Nscl v j (s, x)) (buf ^ 2) := by
    rw [a]
    refine ((JetBound.const _).smul (h.mono_set ?_)).mono (by tfast)
    exact prod_mono (Subset.refl _) (fun _ (hw : ‖_‖ ≤ 1) => hw.trans hy)
  have hv : ‖v‖ ≤ buf := by rw [norm_smul, norm_boost]; tfast
  simpa only [a, Function.uncurry, singField] using eval (by tfast) hv hj h'

end Eval

/-!
## Application to the incident terms of a page
-/

open Match Transfer

section Pack

variable {s : 𝓡} {d : ℕ} {j k : 𝓡 → Col (VJet d)}

theorem Packet.add (hj : Packet j s) (hk : Packet k s) :
    Packet (fun t => j t + k t) s where
  jet := hj.jet.add_same hk.jet
  der := by
    rw [deriv_fun_add hj.jet.reg.diff hk.jet.reg.diff]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hj.der hk.der)

variable [FarApart]

theorem span_rate {r : ℝ} (hr : 0 < r) (h : r ≤ max (scalePowerNorm 4) (rapid s)) :
    closedBall 0 (spanWidth s / cost) ⊆ steps r := by
  intro v hv
  show ‖v‖ ≤ _
  refine (mem_closedBall_zero_iff.mp hv).trans ?_
  unfold spanWidth
  trop [hr, h]

theorem slow_packet {b a : ℝ}
    (h : JetBound (closedBall 0 b) j s a) (hb : cost⁻¹ ≤ b)
    (ha : a ≤ buf) (hba : a / b ≤ buf) :
    Packet j s where
  jet := (h.mono_set (closedBall_subset_closedBall ((span_div _).trans hb))).mono ha
  der := by
    have bp : 0 < b := lt_of_lt_of_le (by tfast) hb
    have r := (h.dirDerivWithin_ball bp 1).norm
    rw [dirDerivWithin_one, derivWithin_univ, norm_one, one_mul] at r
    exact r.trans hba

theorem from_slow {y : Slow d} (hy : y.OK) (s) :
    Packet (fun t => y.emit (psi t)) s := by
  have m : PositiveOrderJetBound (closedBall 0 (scalePowerNorm (-3))) psi s (steps emitRate) :=
    (jet_psi (u := scalePowerNorm 3) (by tfast) (by tfast) (by tfast)).mono_set
      (fun _ h => (mem_closedBall_zero_iff.mp h).trans (by tfast))
  exact slow_packet ((hy.emit.jet trivial).comp m) (by tfast) (by tfast) (by tfast)

theorem from_trial {y : Trial d} {r : Readouts d} (hy : y.Matches r) (hs : s ∈ collar) :
    Packet (fun t => y.sing (psi t)) s := by
  simp only [Trial.sing_psi]
  exact (from_slow hy.ok.slow s).add {
    jet := ((hy.ok.fast.emit.jet hs).mono_set
      (span_rate (rapid_pos _) (le_max_right ..))).mono (by tfast)
    der := (hy.der_emit s hs).trans (by tfast) }

variable [Capacity] [Nominal]

theorem main_packet [Transfer.Proper] (s) : Packet Nominal.main s :=
  slow_packet (Proper.active.jet s) (by tfast) (by tfast) (by tfast)

variable [Commission] [Stress] [Event]

theorem regular_packet [Echo] (hs : s ∈ collar) : Packet Event.H s where
  jet := ((Echo.jet s hs).mono_set (span_rate (lt_max_of_lt_right (rapid_pos _))
    le_rfl)).mono (by tfast)
  der := (Echo.der s hs).trans (by tfast)

theorem singular_packet [AlgebraLaw] (hs : s ∈ collar) :
    Packet (fun t => Event.J (psi t)) s := by
  obtain ⟨y, _, hy, -, e, -⟩ := AlgebraLaw.matched
  rw [e]
  exact from_trial hy hs

end Pack

section Day
variable [Page] [Evolving] {s : 𝓡} {x : AsymptoticVector3}

theorem near_day (hs : s ∈ Page.day) (x : AsymptoticVector3) :
    RegularAt (uncurry Page.v) (s, x) ∧ (∀ᶠ q in 𝓝 (s, x), q.1 ∈ Page.day) := by
  have mem : (s, 0) ∈ Page.domain := ⟨hs, mem_ball_self (Real.exp_pos _)⟩
  have m : RegularAt (fun q : 𝓡 × AsymptoticVector3 => (q.1, (0 : 𝓡))) (s, x) := by fun_prop
  have n := Evolving.evolving.isOpen.mem_nhds mem
  refine ⟨?_, (m.diff.continuousAt.tendsto.eventually n).mono (fun _ h => h.1)⟩
  exact (Evolving.evolving.ambient.regAt (prod_mem_nhds n univ_mem)).comp
    (f := fun q : 𝓡 × AsymptoticVector3 => ((q.1, 0), q.2)) (m.prod RegularAt.id.snd)

variable [Capacity] [Nominal] [Stress] [Event] [Verbatim] [FarApart] [VJet.ColFunctions]

theorem main [Transfer.Proper] (hs : s ∈ Page.day) (hx : ‖x‖ ≤ 1)
    (h : s ≤ TwoRegionControl.tBack) :
    Bill cost (spanWidth s) (uncurry Page.v) s x := by
  obtain ⟨r, n⟩ := near_day hs x
  apply left (inner (main_packet s) hx (norm_one (α := 𝓡)).le) r
  filter_upwards [n] with q hq t
  rw [Function.uncurry, Verbatim.main _ hq (t.le.trans h), one_smul]

variable [Commission] [Echo]

theorem late [AlgebraLaw] (hs : s ∈ Page.day) (hx : ‖x‖ ≤ 1)
    (clear : 1 ≤ s → ‖Nscl‖⁻¹ < ‖x - center s‖) (h : TwoRegionControl.tBack < s) :
    Bill cost (spanWidth s) (uncurry Page.v) s x := by
  obtain ⟨r, n⟩ := near_day hs x
  have t : Tendsto Prod.fst (𝓝 (s, x)) (𝓝 s) := continuous_fst.continuousAt
  have b := t.eventually (lt_mem_nhds h)
  have u : ∀ᶠ q in 𝓝 (s, x), ‖q.2‖ < ‖Rc‖ :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (hx.trans_lt (by tfast)))
  have i : Bill cost (spanWidth s) (uncurry regular) s x :=
    inner (regular_packet hs.1) hx (c := Rc⁻¹) (by tfast)
  rcases le_total s 1 with k | k
  · -- Before the singular field enters. Use the left at the junction.
    apply left i r
    filter_upwards [n, b, u] with q hq h' norm lt
    have h₁ := lt.le.trans k
    rw [Function.uncurry, Function.uncurry, Verbatim.afterBack _ hq h'.le _ ⟨norm, .inl h₁⟩,
      singularPort_psi_eq_zero Echo.negative h₁, singField, VJet.couter_zero,
      smul_zero, add_zero]
  · apply left (add i (outer (singular_packet hs.1) (clear k))) r
    have a : ContinuousAt (fun q : 𝓡 × AsymptoticVector3 => ‖q.2 - center q.1‖) (s, x) := by
      unfold Slot.center
      fun_prop
    filter_upwards [n, b, u, a.eventually (lt_mem_nhds (clear k))]
    exact fun _ hq h' norm sep _ => Verbatim.afterBack _ hq h'.le _ ⟨norm, .inr sep⟩

end Day

end Invoice

open JoinedLayer Transfer

public theorem invoice [HarmCol] :
    WStep (FarApart Transfer.Proper AlgebraLaw Echo Evolving Verbatim) (: Material.Air) := by
  filter_upwards
  intros
  refine ⟨fun s hs x hx clear => ?_⟩
  rcases le_or_gt s TwoRegionControl.tBack with h | h
  · exact Invoice.main hs hx h
  · exact Invoice.late hs hx clear h

end HarmonicTransfer.Incident

end

end OAI.MathematicalPhysics.NavierStokes
