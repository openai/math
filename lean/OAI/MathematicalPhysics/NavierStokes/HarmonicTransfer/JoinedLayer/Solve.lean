module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Bind
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.Proof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.JetHistoriesWithRateProfile
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.Regular
import Mathlib.Topology.MetricSpace.Contracting


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.JoinedLayer

open Analysis.AsymptoticField Set Metric
open BoundedContinuousFunction
open scoped FastCol FastVJet FastControl FastPack

/-!
## The box for proxy feedback

Closure argument as for the anchor motors (`TwoRegionControl.isBox_handle`).
Uniform smaller jet directions work throughout the arena; this
suffices even though the full proxy directions vary.
-/

section
open Function Filter Topology Slot ChamberSolution

variable [Scale] [Params]

theorem open_arena : IsOpen arena :=
  open_early.isOpen.prod (isOpen_lt continuous_const continuous_norm)

namespace Proxy.Valid
variable {f g : Proxy} {A : ℝ}

theorem mono (hf : f.Valid A) {B} (h : A ≤ B) : f.Valid B where
  __ := hf
  jet q hq := (hf.jet q hq).mono h

theorem atPoint (hf : f.Valid A) {q} (hq : q ∈ arena) :
    RegularAt (fun x => f (q.1, x)) q.2 :=
  (hf.reg.regAt (open_arena.mem_nhds hq)).comp ((RegularAt.const q.1).prod .id)

theorem zero (h : 0 ≤ A) : (0 : Proxy).Valid A where
  outside _ _ := rfl
  initial _ _ _ := rfl
  reg := RegularOn.const 0
  jet _ _ := (JetBound.const 0).mono (by simpa)
  div _ _ := cdiv_const univ 0 _

theorem add (hf : f.Valid A) (hg : g.Valid A) : (f + g).Valid A where
  outside _ h := by simp [hf.outside _ h, hg.outside _ h]
  initial _ h _ := by simp [hf.initial _ h, hg.initial _ h]
  reg := hf.reg.add hg.reg
  jet q h := ((hf.jet q h).add (hg.jet q h)).mono (max_le le_rfl le_rfl)
  div q h := ((hf.atPoint h).cdiv_add (hg.atPoint h)).trans
    (by rw [hf.div q h, hg.div q h, add_zero])

theorem smul (hf : f.Valid A) (a : 𝓡) : (a • f).Valid (‖a‖ * A) where
  outside _ h := by simp [hf.outside _ h]
  initial _ h _ := by simp [hf.initial _ h]
  reg := (RegularOn.const a).smul hf.reg
  jet q h := (JetBound.const _).smul (hf.jet q h)
  div q h := by
    change cdiv univ (fun x => a • f (q.1, x)) q.2 = 0
    rw [cdiv_smul_post, hf.div q h, smul_zero]

theorem bound (hf : f.Valid A) (h : 0 ≤ A) : ‖f‖ ≤ A := by
  refine norm_le_of_nonempty.mpr fun x => ?_
  by_cases hx : x ∈ arena
  · exact (hf.jet x hx).norm
  rw [hf.outside _ hx, norm_zero]; exact h

def P := ball (0 : 𝓡) (min tiny HyperfiniteJoining.sight) ×ˢ ball (0 : AsymptoticVector3) 1

theorem P_sub (q) (h : q ∈ arena) : P ⊆ proxyDirections q.2 := by
  intro _ hv
  exact ⟨mem_closedBall_zero_iff.mpr (lt_min_iff.mp (mem_ball_zero_iff.mp hv.1)).2.le,
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv.2).trans h.2).le⟩

theorem thick : JetThick arena P := by
  apply JetThick.prod
  · intro t ht v hv s hs
    rw [early] at ht ⊢
    have l : ‖s • v‖ < tiny :=
      (um_smul_left hs.le (le_refl _)).trans_lt (lt_min_iff.mp (mem_ball_zero_iff.mp hv)).1
    exact Fringe.trans (.ball (by rwa [add_sub_cancel_left])) ht
  intro x hx v hv s hs
  change 1 < ‖x‖ at hx
  change 1 < ‖x + s • v‖
  have l : ‖s • v‖ < ‖x‖ :=
    (um_smul_left hs.le (le_refl _)).trans_lt ((mem_ball_zero_iff.mp hv).trans hx)
  rwa [um_add_eq_left l]

/-- The box is closed despite derivative and internality conditions:
use the smaller uniform jet directions for the limit, then the full ones
for the estimate, and pass the divergence constraint as well. -/
theorem limit {F : ℕ → Proxy} (h : ∀ n, (F n).Valid A) (ht : Tendsto F atTop (𝓝 f)) :
    f.Valid A := by
  have hu := tendsto_iff_tendstoUniformly.mp ht
  have hp : P ∈ 𝓝 0 :=
    prod_mem_nhds (ball_mem_nhds _ (lt_min (Real.exp_pos _) (Real.exp_pos _)))
      (ball_mem_nhds _ zero_lt_one)
  obtain ⟨hr, -, hc⟩ := regularOn_limit_cjet open_arena hp thick.step
    (fun n => (h n).reg) (fun n x hx => ((h n).jet x hx).mono_set (P_sub x hx))
    hu.tendstoUniformlyOn
  refine ⟨fun q hq => ?_, fun t h' x => ?_, hr, fun q hq => ?_, fun q hq => ?_⟩
  · exact tendsto_nhds_unique (hu.tendsto_at q)
      (tendsto_const_nhds.congr fun n => ((h n).outside q hq).symm)
  · exact tendsto_nhds_unique (hu.tendsto_at (t, x))
      (tendsto_const_nhds.congr fun n => ((h n).initial t h' x).symm)
  · exact ⟨hr.regAt (open_arena.mem_nhds hq), fun vs hv =>
      le_of_tendsto ((hc vs).tendsto_at hq).norm
        (Eventually.of_forall fun n => ((h n).jet q hq).bound vs hv)⟩
  apply tendsto_nhds_unique (f := fun n => cdiv univ (fun x => F n (q.1, x)) q.2) (l := atTop) _
    (tendsto_const_nhds.congr fun n => ((h n).div q hq).symm)
  unfold cdiv
  refine tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp ?_ i
  have eq (w : Proxy) (hw : RegularOn w arena) :
      dirDerivWithin univ (asymptoticUnitVec i) (fun x => w (q.1, x)) q.2 =
        dirDerivWithin univ (0, asymptoticUnitVec i) w q :=
    (hw.regAt (open_arena.mem_nhds hq)).dirDerivWithin_right _
  simp only [eq f hr, eq _ (h _).reg]
  exact (hc [(0, asymptoticUnitVec i)]).tendsto_at hq

theorem box (h : 0 ≤ A) : IsBox {f : Proxy | f.Valid A} where
  zero := zero h
  add _ _ hx hy := add hx hy
  smul a _ ha hx := (smul hx a).mono (mul_le_of_le_one_left h ha)
  isClosed := IsSeqClosed.isClosed fun _ _ hx ht => limit hx ht
  isBounded := (isBounded_closedBall (x := 0) (r := A)).subset fun _ hx =>
    mem_closedBall_zero_iff.mpr (bound hx h)

end Proxy.Valid

theorem closed_arena : IsClosed arena := by
  apply closed_early.prod
  have e : {x : AsymptoticVector3 | 1 < ‖x‖} = (closedBall 0 1)ᶜ := by ext; simp
  rw [e]
  exact (IsUltrametricDist.isOpen_closedBall _ (by norm_num)).isClosed_compl

/-- Store a valid field without needing regularity or NI outside. -/
theorem store_proxy (g : 𝓡 × AsymptoticVector3 → AsymptoticVector3) {A} (a : 0 ≤ A)
    (early : ∀ t ≤ 0, ∀ x, g (t, x) = 0) (r : RegularOn g arena)
    (j : ∀ q ∈ arena, JetBound (proxyDirections q.2) g q A)
    (d : ∀ q ∈ arena, cdiv univ (fun x => g (q.1, x)) q.2 = 0) :
    ∃ f : Proxy, f.Valid A ∧ EqOn f g arena := by
  classical
  let p := arena.indicator g
  have e : EqOn p g arena := fun _ h => indicator_of_mem h _
  have z : ∀ q ∉ arena, p q = 0 := fun _ h => indicator_of_notMem h _
  have Rp : RegularOn p arena := r.congr e
  have bound (x) : ‖p x‖ ≤ A := by
    by_cases h : x ∈ arena
    · rw [e h]; exact (j x h).norm
    rw [z x h, norm_zero]; exact a
  have c : Continuous p := by
    refine continuous_indicator ?_ (closed_arena.closure_eq.symm ▸ r.continuousOn)
    rw [(show IsClopen arena from ⟨closed_arena, open_arena⟩).frontier_eq]
    exact fun _ h => h.elim
  let f : Proxy := ofNormedAddCommGroup p c A bound
  have near {q} (h : q ∈ arena) : f =ᶠ[𝓝 q] g :=
    e.eventuallyEq_of_mem (open_arena.mem_nhds h)
  refine ⟨f, ⟨z, ?_, Rp, fun q h => (j q h).congr (near h), ?_⟩, e⟩
  · intro t ht x
    by_cases h : (t, x) ∈ arena
    · exact (e h).trans (early _ ht x)
    exact z _ h
  · intro q h
    rw [← d q h]
    exact cdiv_congr ((continuousAt_const.prodMk_nhds continuousAt_id).eventually (near h))

end

/-!
## Control boxes and reading on the side ball
-/

section
open TwoRegionControl

section
variable [Scale] [Params] [FarApart]

variable [Tick]

public theorem side_sample {t x} (ht : t ∈ swTime) (hx : x ∈ deck) : (t, ofSide x) ∈ arena :=
  ⟨Or.inl (ht.2.trans (Tick.rt.trans Tick.tip).le),
    (show 1 < ‖rSide‖ by trop []).trans_eq (Eq.symm hx)⟩

theorem breeze {f : Proxy} (hf : f.Good) : Breeze f.wind := by
  have reg : RegularOn (Function.uncurry f.wind) (swTime ×ˢ swBall) :=
    (RegularOn.const _).smul (hf.reg.comp
      (RegularOn.id.fst.prod ((RegularOn.const _).add ((RegularOn.const _).smul RegularOn.id.snd)))
      (fun _ h => side_sample h.1 (swBall_sub h.2)))
  refine ⟨reg.ni, fun _ ht => reg.holdLeft ht, fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · have j : JetBound (closedBall 0 ‖ofSide x‖) (fun y => f (t, y)) (ofSide x) (pe (-100)) :=
      (hf.jet _ (side_sample ht (swBall_sub hx))).right
        (fun _ hy => ⟨mem_closedBall_self (Real.exp_pos _).le, hy⟩)
    have step : MapsTo (fun y => rSide • y)
      (closedBall (0 : AsymptoticVector3) 1) (closedBall 0 ‖ofSide x‖) :=
      fun _ hy => mem_closedBall_zero_iff.mpr
        (um_smul_right (Eq.symm (swBall_sub hx)).le (mem_closedBall_zero_iff.mp hy))
    exact ((JetBound.const rSide⁻¹).smul
      (j.comp_affine pSide (rSide • ContinuousLinearMap.id 𝓡 AsymptoticVector3) step)).mono
        (by trop [])
  · change cdiv univ (fun y => rSide⁻¹ • f (t, pSide + rSide • y)) x = 0
    have b : cdiv univ (fun y => f (t, y)) (pSide + rSide • x) = 0 :=
      hf.div _ (side_sample ht (swBall_sub hx))
    rw [cdiv_smul_post, cdiv_on_affine (fun y => f (t, y)), b, smul_zero, smul_zero]

end

theorem knob_box [Scale] [Params] [Capacity] : IsBox knobBox := by
  apply (Match.univ_box (.const (Real.exp_pos _)) (Real.exp_pos _).le).inter_closed
  · refine ⟨fun _ _ => rfl, fun f g hf hg t ht => ?_, fun c f _ hf t ht => ?_⟩
    · change f t + g t = 0
      rw [hf t ht, hg t ht, add_zero]
    · change c • f t = 0
      rw [hf t ht, smul_zero]
  · simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq (evalCLM 𝓡 t).continuous continuous_const

public theorem Steps.boxes [Tip.CtrlAPI] :
    WStep (FarApart Tick Capacity) (: Boxes) := by
  filter_upwards with p
  intros
  have b : IsBox shellBox :=
    Tip.CtrlAPI.box.prod (Proxy.Valid.box (Real.exp_pos _).le)
  have c : IsBox controlBox := b.prod knob_box
  have g : ‖trimDown‖ < 1 := by trop []
  exact ⟨b, c, c.scale _, c.smul_subset g.le, g, fun _ h => breeze h.1.2⟩

/- Additional consequence for wind measurement at the final dials. -/

open Transfer

public theorem Steps.gentle : WStep (FarApart Tick Caption) (: Gentle) := by
  filter_upwards with p
  intros
  constructor
  rw [Caption.wind]
  intro t ht x hx
  have ok : Final.control.proxy.Good := Caption.control.1.2
  have j : JetBound (closedBall 0 (Real.exp (-1))) (fun s => Final.control.proxy (s, ofSide x))
      t (pe (-100)) :=
    (ok.jet _ (side_sample ht hx)).left (fun _ hy =>
      ⟨closedBall_subset_closedBall (Real.exp_le_exp.mpr (by norm_num)) hy,
        mem_closedBall_self (norm_nonneg _)⟩)
  exact ((JetBound.const rSide⁻¹).smul j).mono (by trop [])

end

/-!
## Voyage with frozen trim

On restricting the stress radius further, one trim setting works for
all stresses, by exposing this variation on a disc in the larger
domain. Thus each setting of control dials in the smaller box gives
a valid season (input family for the Tip and RT solvers).
-/

section
open Tip
wvariable FarApart

omit [Scale] in
theorem fits : seasonRadius ≤ passengerRadius := by trop []

wvariable Tuned PassengerLaw

theorem run {s} (h : s ∈ smallerBox) {σ} (hs : ‖σ‖ ≤ seasonRadius) :
    runs ((Passenger.season s).input σ) (Passenger.season s).trim := by
  let a := ds (-400)
  have ha : a ≠ 0 := (cpowN_pos _).ne'
  have e : ‖a‖ = de (-400) := norm_cpowN _
  have b (z) (hz : ‖z‖ < 1) : ‖z * (σ / a)‖ ≤ passengerRadius := by
    trop [hz, hs, e]
  have k := Tuned.runs_frozen
    (PassengerLaw.plot (Disc.const _) (fun _ _ => h) (Disc.id.mul (Disc.const _)) b)
    (fun _ hz => PassengerLaw.valid _ h _ (b _ hz)) a e.le
  rw [mul_div_cancel₀ _ ha, zero_mul] at k
  exact k

theorem plot {s} (es : Disc s) (hs : ∀ z, ‖z‖ < 1 → s z ∈ smallerBox) :
    Season.Plot (fun z => Passenger.season (s z)) := by
  have zero : ‖(0 : 𝓡)‖ ≤ passengerRadius := (norm_zero).trans_le (Real.exp_pos _).le
  exact ⟨fun d h => PassengerLaw.plot es hs d (fun z hz => (h z hz).trans fits),
    Tuned.tune_disc (PassengerLaw.plot es hs (Disc.const 0) (fun _ _ => zero))
      (fun z hz => PassengerLaw.valid _ (hs z hz) _ zero)⟩

theorem valid (u) (hu : u ∈ smallerBox) : (Passenger.season u).Valid :=
  ⟨fun _ => run hu, fun _ hs => PassengerLaw.stress _ hu _ (hs.trans fits),
    plot (Disc.const _) (fun _ _ => hu)⟩
end

/-!
## Report back

Feedback from the actual early-layer solves: trim, from solving for
the patterns of the packing solvers; and a field, from the actual
layer produced on the first part of the slot with this trim.
-/

open Transfer
open scoped Pointwise

section
open Slot

section
wvariable Program.Reference BufferedCylinder.SignalOK Tick FarApart

public theorem active {t} (ht : t ∈ early) (l : Nominal.launch ≤ t) : t ∈ prefixTime :=
  prefix_edges ▸ ⟨Or.inl (Program.Reference.launch ▸ l), ht⟩

omit [Tick] in
theorem jet_fade (t) (x) :
    JetBound (proxyDirections x) (fun p => Nominal.fade p.1) (t, x) 1 := by
  rw [Program.Reference.fade]
  exact (BufferedCylinder.SignalOK.shutter_jet t).comp_fst (fun v hv => closedBall_subset_closedBall
    (by trop []) hv.1)
end

section
wvariable BufferedCylinder.Tale Tip.Tale BufferedCylinder.Signal Nominal Stress

/-- Proposed proxy, just as an ordinary field, before storing. -/
@[expose] public def report (s : Tip.Season) (p : 𝓡 × AsymptoticVector3) :=
  Nominal.fade p.1 • (prefixLayer s).combined p.1 p.2

wvariable Program.Reference BufferedCylinder.SignalOK Tick FarApart Proper
wvariable BufferedCylinder.TaleLaw Tip.TaleLaw PrefixLaw Tip.Tuned Boxes

theorem jet_report
    {s : Tip.Season} (hs : s.Valid) {t} (ht : t ∈ early) {x} (hx : 1 < ‖x‖) :
    JetBound (proxyDirections x) (report s) (t, x) (pe (-1000)) := by
  rcases lt_or_ge t Nominal.launch with h | h
  · refine ((JetBound.const 0).congr ?_).mono (norm_zero.trans_le (Real.exp_pos _).le)
    filter_upwards [(continuousAt_fst (p := (t, x))) (gt_mem_nhds h)] with p hp
    rw [report, Proper.fade_early (show p.1 < _ from hp).le, zero_smul]
  refine ((jet_fade t x).smul ?_).mono (one_mul _).le
  have b : ‖tau‖ * HyperfiniteJoining.variationCost ≤ pe (-1000) := by trop [Stress.bound]
  obtain ⟨_, j⟩ := exists_joint hs
  rcases active ht h with g | g
  · exact j.left.exterior (BufferedCylinder.TaleLaw.ambient hs).toHarvest le_rfl b g hx
  · exact j.right.exterior (Tip.TaleLaw.ambient hs).toHarvest le_rfl b g hx

theorem report_disc {s : 𝓡 → Tip.Season} (h : Tip.Season.Plot s)
    (v : ∀ z, ‖z‖ < 1 → (s z).Valid) {t} (ht : t ∈ early) {x} (hx : 1 < ‖x‖) :
    Disc (fun z => report (s z) (t, x)) := by
  rcases le_total t Nominal.launch with l | l
  · simp_rw [report, Proper.fade_early l, zero_smul]
    exact Disc.const 0
  have g : Disc (fun z => (prefixLayer (s z)).combined t x) := by
    have j z hz := (exists_joint (v z hz)).choose_spec
    rcases active ht l with a | a
    · exact glow_disc (fun z hz => (j z hz).left) (BufferedCylinder.TaleLaw.glow h v) a hx
    · exact glow_disc (fun z hz => (j z hz).right) (Tip.TaleLaw.glow h v) a hx
  exact (Disc.const _).smul g

theorem stored [NearlyInternal.ColKernelTheory] {s : Tip.Season} (hs : s.Valid) :
    ∃ f : Proxy, f.Valid (pe (-1000)) ∧ EqOn f (report s) arena := by
  obtain ⟨_, ⟨rb, _, _⟩⟩ := exists_joint hs
  refine store_proxy _ (Real.exp_pos _).le ?_
    ((reg_fade rb.reg_combined open_prefix (fun _ => active)).mono (fun _ h => ⟨h.1, trivial⟩))
    (fun _ h => jet_report hs h.1 h.2) ?_
  · intro t ht x
    have hl := ht.trans (Tick.turn.le.trans Proper.launch.1.le)
    rw [report]
    change Nominal.fade t • _ = _
    rw [Proper.fade_early hl, zero_smul]
  rintro ⟨t, x⟩ h
  change cdiv univ (fun y => Nominal.fade t • (prefixLayer s).combined t y) x = 0
  rcases le_total t Nominal.launch with l | l
  · simp_rw [Proper.fade_early l, zero_smul]
    exact cdiv_const _ _ _
  have a := active h.1 l
  rw [cdiv_smul_post, rb.evolving.div_combined (HyperfiniteJoining.zero_mem_scope a), smul_zero]

end

section

wvariable FarApart Tip.Tuned PassengerLaw

/-- Both channels of shell feedback, fitting a doubly-small box.
One factor of smallness for the domain, one for the contraction. -/
theorem downsized [Tip.CtrlAPI] {u} (hu : u ∈ smallerBox)
    {f : Proxy} (hf : f.Valid (pe (-1000))) :
    ((Passenger.season u).trim, f) ∈ trimDown • trimDown • shellBox := by
  rw [smul_smul]
  let a := (trimDown * trimDown)⁻¹
  have nz : trimDown ≠ 0 := (cpowN_pos _).ne'
  refine ⟨a • _, ?_, smul_inv_smul₀ (mul_ne_zero nz nz) _⟩
  refine ⟨?_, (hf.smul a).mono (by trop [])⟩
  have t := Tip.Tuned.tune_tiny
    (PassengerLaw.valid _ hu 0 (norm_zero.trans_le (Real.exp_pos _).le))
  have h : ‖a * ds (-0.005)‖ ≤ 1 := by trop []
  have v := Tip.CtrlAPI.box.smul h t
  rw [mul_smul, smul_inv_smul₀ (cpowN_pos _).ne'] at v
  exact v

end

wvariable Tick BufferedCylinder.SignalOK Program.Reference Proper
wvariable FarApart Tip.Tuned PassengerLaw PrefixLaw BufferedCylinder.TaleLaw Tip.TaleLaw Boxes

/-- Analyticity of feedback along a disc of control settings.
For the exterior reading, we even get this as a bounded continuous
function (including its extension by zero). -/
theorem reports [NearlyInternal.ColKernelTheory] [Tip.CtrlAPI] :
    ∃ feedback : Control → Shell, RigOn feedback smallerBox ∧
      MapsTo feedback smallerBox (trimDown • trimDown • shellBox) ∧
      ∀ u ∈ smallerBox, (feedback u).1 = (Passenger.season u).trim ∧
        EqOn (feedback u).2 (report (Passenger.season u)) arena := by
  choose! f hf h using fun u hu => stored (valid u hu)
  refine ⟨fun u => ((Passenger.season u).trim, f u), ?_,
    fun _ hu => downsized hu (hf _ hu), fun _ hu => ⟨rfl, h _ hu⟩⟩
  intro u du hu
  refine (plot du hu).trim.prodMk (show Disc (fun z => f (u z)) from ?_)
  apply (disc_iff_family (evalCLM 𝓡) (fun _ _ => norm_le_of_nonempty)).mpr
  rintro ⟨t, x⟩
  change Disc (fun z => f (u z) (t, x))
  by_cases hx : (t, x) ∈ arena
  · exact (report_disc (plot du hu) (fun z hz => valid _ (hu z hz)) hx.1 hx.2).congr
      (fun z hz => (h _ (hu z hz) hx).symm)
  · exact (Disc.const 0).congr (fun z hz => ((hf _ (hu z hz)).outside _ hx).symm)

end

/-! ## The last dials

For each small change in early program, we can solve for packing trim and
exterior proxy (`Shell`) by the usual overrun/discs method. This will give us
analytic dependence of the diagnoses on the program, which automatically
means an excellent Lipschitz bound. Then to set the actual program computed
from those diagnoses we use a plain old metric contraction on waveforms.
-/

open TwoRegionControl Program

section
variable [Scale] [Params] [Capacity]

/-! ### A sup-norm ball

A bounded jet constraint (at a given time scale) behaves actually like a
*linear subspace* plus a sup norm bound (`tighten`, interpolation). This
is why analytic dependence on these dials gives Lipschitz dependence in
just sup norm.
-/

theorem knob_mem {k : Knob} {A : ℝ}
    (hr : Match.Pulse univ knobRate k A)
    (he : ∀ t ≤ tEnter, k t = 0) (hl : ∀ t, tBack ≤ t → k t = 0)
    (h : ∀ t, ‖k t‖ ≤ tolerance) : k ∈ knobBox :=
  ⟨(hr.tighten .univ (.const (Real.exp_pos _)) (fun t _ => h t)).allowed he, hl⟩

theorem knob_scale {k} (hk : k ∈ knobBox) {a : 𝓡}
    (h : ‖a‖ * ‖k‖ ≤ tolerance) : a • k ∈ knobBox := by
  refine knob_mem (hr := hk.1.pulse.smul a) ?_ ?_ (fun t => ?_)
  · intro t ht; change a • k t = 0; rw [hk.1.early ht, smul_zero]
  · intro t ht; change a • k t = 0; rw [hk.2 t ht, smul_zero]
  exact ((a • k).norm_coe_le_norm t).trans ((norm_smul ..).trans_le h)

theorem knob_lip {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [IsUltrametricDist Y] [CompleteSpace Y]
    {f : Knob → Y} (hf : RigOn f knobBox)
    {r : ℝ} (hr : ∀ k ∈ knobBox, ‖f k‖ ≤ r)
    {x y} (hx : x ∈ knobBox) (hy : y ∈ knobBox) :
    ‖f x - f y‖ ≤ (‖x - y‖ / tolerance) * r := by
  have pos : 0 < tolerance := Real.exp_pos _
  rcases eq_or_ne x y with rfl | hne
  · simp
  rcases lt_or_ge (‖x - y‖ / tolerance) 1 with h | h
  · have p := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) pos
    refine hf.norm_sub_le hr p h (fun _ ht => knob_box.add (knob_scale (knob_box.sub hx hy) ?_) hy)
    rw [inv_div] at ht
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mp ht
  · exact (um_sub (hr x hx) (hr y hy)).trans
      (le_mul_of_one_le_left ((norm_nonneg _).trans (hr x hx)) h)

/-! ### Solving with the program knob left as a parameter -/

/-- Given the strict feedback to shell, the control solution:
for each knob parameter, a compatible narrow control tuple,
varying analytically.

Convenient rescaling: the knob parameter lives in the full
`knobBox`; knob feedback will run there. -/
theorem family [Boxes] {f : Control → Shell} (rig : RigOn f smallerBox)
    (vld : MapsTo f smallerBox (trimDown • trimDown • shellBox)) :
    ∃ c : Knob → Control, RigOn c knobBox ∧
      ∀ k ∈ knobBox, c k ∈ smallerBox ∧
        f (c k) = (c k).1 ∧ (c k).knob = trimDown • k := by
  have pair {k u} (hk : k ∈ knobBox) (hu : u ∈ trimDown • shellBox) :
      (u, trimDown • k) ∈ smallerBox := by
    rcases hu with ⟨v, hv, rfl⟩
    exact ⟨(v, k), ⟨hv, hk⟩, rfl⟩
  have b := Boxes.shell.scale trimDown
  obtain ⟨g, r, m, h⟩ := b.solve (s := knobBox) (fun k u => f (u, trimDown • k))
    (rig.comp (RigOn.id.snd.prodMk ((RigOn.const _).smul RigOn.id.fst))
      (fun _ h => pair h.1 h.2))
    Boxes.strict (fun _ hk _ hu => vld (pair hk hu))
  refine ⟨_, r.prodMk ((RigOn.const trimDown).smul RigOn.id), fun k hk => ?_⟩
  exact ⟨pair hk (m hk), h k hk, rfl⟩

/-! ### Diagnosis bounds -/

variable [FarApart]

theorem wind_bound {c : Control} (hc : c ∈ controlBox) (t x) :
    ‖c.wind t x‖ ≤ pe (-100) := by
  exact um_smul_left (by trop [])
    ((c.proxy.norm_coe_le_norm _).trans (Proxy.Valid.bound hc.1.2 (Real.exp_pos _).le))

variable [Responder] [ResponseLaw]

theorem answer {c} (hc : c ∈ controlBox) : Responder.reply c ∈ anchorBox :=
  isBox_anchor.smul_subset (by trop []) (ResponseLaw.valid hc)

theorem answer_bound {c} (hc : c ∈ controlBox) :
    ‖Responder.reply c‖ ≤ pe (-100) := by
  obtain ⟨v, hv, h⟩ := ResponseLaw.valid hc
  rw [← h, norm_smul]
  exact (mul_le_mul_of_nonneg_left (anchor_norm hv) (norm_nonneg _)).trans (by trop [])

/-! ### Program update -/

variable [Boxes] [Nominal] [Commission] [Ready]

abbrev received (c : Control) :=
  Commission.rule.respond c.wind (Responder.reply c)

/-- Ask the rule and compare with its zero-input response.
Particularly small by its Lipschitz property — fits the knob box
even after enlarging for our small-box convention. -/
def update (c : Control) : Wave degree :=
  trimDown⁻¹ • (received c - atZero)

theorem update_norm {c} (hc : c ∈ controlBox) (t) : ‖update c t‖ ≤ tolerance := by
  have h : ‖received c t - atZero t‖ ≤ pe 5 * pe (-100) := by
    refine Ready.adm.lip (Boxes.breeze _ hc) (Boxes.breeze _ Boxes.control.zero)
      (answer hc) isBox_anchor.zero (fun s _ x _ => ?_) (by simpa using answer_bound hc) t
    rw [show Control.wind 0 s x = 0 from smul_zero _, sub_zero]
    exact wind_bound hc s x
  rw [update, Pi.smul_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by trop [])

/-- Strict Lipschitz gain: knob dependence of diagnoses via
`knob_lip`; the response need only have a direct Lipschitz bound. -/
theorem update_lip {c : Knob → Control} (r : RigOn c knobBox)
    (m : MapsTo c knobBox controlBox)
    {x y} (hx : x ∈ knobBox) (hy : y ∈ knobBox) (t) :
    ‖update (c x) t - update (c y) t‖ ≤ pe (-3) * ‖x - y‖ := by
  have h : ‖received (c x) t - received (c y) t‖ ≤
      pe 5 * (‖x - y‖ / tolerance * pe (-100)) := by
    refine Ready.adm.lip (Boxes.breeze _ (m hx)) (Boxes.breeze _ (m hy))
      (answer (m hx)) (answer (m hy)) (fun s _ z _ => ?_)
      (knob_lip (ResponseLaw.rig.comp r m) (fun _ hk => answer_bound (m hk)) hx hy) t
    have d : RigOn (fun k => (c k).wind s z) knobBox :=
      (RigOn.const _).smul (r.fst.snd.map (evalCLM 𝓡 (s, ofSide z)))
    exact knob_lip d (fun _ hk => wind_bound (m hk) s z) hx hy
  rw [update, update, Pi.smul_apply, Pi.smul_apply, ← smul_sub, Pi.sub_apply, Pi.sub_apply,
    sub_sub_sub_cancel_right, norm_smul]
  trop [h]

theorem update_mem {c} (hc : c ∈ controlBox) :
    ∃ k ∈ knobBox, ⇑k = update c := by
  have hr := Ready.adm.active (Boxes.breeze _ hc) (answer hc)
  have h0 := Ready.adm.active (Boxes.breeze _ Boxes.control.zero) isBox_anchor.zero
  have pulse {w : Wave degree} (hw : Active tEnter tBack w (e 140)) :
      Match.Pulse univ knobRate w (e 140) :=
    ⟨hw.reg, fun _ _ => (hw.jet _).mono_set (fun _ hx => mem_closedBall_zero_iff.mpr hx)⟩
  have q := ((pulse hr).sub (pulse h0)).smul trimDown⁻¹
  let k : Knob := ofNormedAddCommGroup (update c)
    (continuousOn_univ.mp q.reg.continuousOn) _ (update_norm hc)
  refine ⟨k, knob_mem q ?_ ?_ (update_norm hc), rfl⟩
  · intro t ht
    change trimDown⁻¹ • (Commission.rule.respond _ _ t - Commission.rule.respond _ _ t) = _
    rw [hr.before ht, h0.before ht, sub_zero, smul_zero]
  · intro t ht
    change trimDown⁻¹ • (Commission.rule.respond _ _ t - Commission.rule.respond _ _ t) = _
    rw [hr.after ht, h0.after ht, sub_zero, smul_zero]

/-! ### Metric contraction -/

/-- Match the unscaled knob parameter to the update. -/
theorem tune {c : Knob → Control} (r : RigOn c knobBox)
    (m : MapsTo c knobBox controlBox) :
    ∃ k ∈ knobBox, update (c k) = ⇑k := by
  choose f hf hf' using fun (k : knobBox) => update_mem (m k.property)
  let : Nonempty knobBox := ⟨⟨0, knob_box.zero⟩⟩
  let : CompleteSpace knobBox := knob_box.isClosed.completeSpace_coe
  have h : ContractingWith ⟨pe (-3), (Real.exp_pos _).le⟩
      (fun k => (⟨f k, hf k⟩ : knobBox)) := by
    refine ⟨show pe (-3) < 1 by trop [], LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ pe (-3) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    refine norm_le_of_nonempty.mpr fun t => ?_
    change ‖f x t - f y t‖ ≤ _
    rw [hf', hf']
    exact update_lip r m x.2 y.2 t
  let k := h.fixedPoint
  have e : f k = k.val := congrArg Subtype.val h.fixedPoint_isFixedPt
  exact ⟨k, k.2, (hf' k).symm.trans (congrArg (fun v : Knob => ⇑v) e)⟩

end

section
wvariable Final Tip.Rigging Passenger BufferedCylinder.Signal BufferedCylinder.Tale Tip.Tale Responder
wvariable Nominal Commission Slot.Stress

/-- Conclusions at final settings, including exact feedback. Also see
`SeasonSet` and, for matching on the other side, `Testimony` in Gauge. -/
public class Solved : Prop where
  smaller : Final.control ∈ smallerBox
  proxy : EqOn Final.control.proxy (report Final.season) arena
  actuated : Final.anchor ∈ TwoRegionControl.anchorBox
  responds : Final.control.lead =
    Commission.rule.respond Final.control.wind Final.anchor

end

public theorem Steps.finalStep [NearlyInternal.ColKernelTheory] [Tip.CtrlAPI] :
    WStep (FarApart Tick Boxes BufferedCylinder.SignalOK Program.Reference Proper PassengerLaw
          Tip.Tuned PrefixLaw BufferedCylinder.TaleLaw Tip.TaleLaw ResponseLaw Ready)
        (Final SeasonSet : Solved) := by
  filter_upwards
  intros
  -- Analytic dependence is what lasts through the shell solve.
  obtain ⟨f, rig, m, spec⟩ := reports
  obtain ⟨c, r, h⟩ := family rig m
  have m := fun k hk => Boxes.sub (h k hk).1
  -- Now the analytic diagnoses feed into a merely Lipschitz rule.
  obtain ⟨k, hk, e⟩ := tune r m
  obtain ⟨small, fixed, knob⟩ := h k hk
  have fb := spec _ small
  rw [fixed] at fb
  let i : Final := ⟨c k⟩
  -- Both fixed point conditions are at this very choice of controls.
  refine ⟨i, ⟨valid _ small, fb.1.symm⟩, small, fb.2, answer (m k hk), ?_⟩
  change atZero + ⇑(c k).knob = received (c k)
  rw [knob]
  change atZero + trimDown • ⇑k = _
  rw [← e, update, smul_inv_smul₀ (cpowN_pos _).ne', add_sub_cancel]

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
