module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Solve
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Gauge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.LiftOfSolution
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
import OAI.Analysis.NormEstimates.Triangle

/-!
# After closing all the feedback loops

With all dials set, even the last seam can be glued.
Here we finish binding, verify that all the stage readings can
be taken on the actual assembled layer, get the event data and
some of the main solution properties, and also show delivery to
high order.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.Stress Harmonic.SolidHarmonic
open NormEstimates PotentialTheory.BiotSavart
open scoped AsymptoticField.Hyperfinite AsymptoticField.StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.JoinedLayer

open AsymptoticField Set Slot Transfer
open scoped FastCol FastVJet FastControl FastPack

/-! ## The final gluing -/

@[expose] public section
wvariable Inner Final Passenger Tip.Rigging Router FoldingLayer.Tale ChamberSolution.Annals
wvariable BufferedCylinder.Tale BufferedCylinder.Signal Tip.Tale

abbrev Final.left := prefixLayer Final.season
abbrev Final.right := suffixLayer Final.pair

wvariable Program.Script Nominal Stress Page

/-- The halves successfully glued. -/
class Binding : Prop where
  gamma : Page.gamma = Nominal.gamma
  vector : Page.v = Final.pair.vector
  ribbon : Ribbon Final.pair Page.day Page.layer
  left : Reads prefixTime Page.layer Final.left
  right : Reads suffixTime Page.layer Final.right

end

namespace Steps
open HyperfiniteJoining

public theorem prompt :
    WStep (Solved Boxes RouterLaw InnerLaw) (: PromptSet) := by
  filter_upwards with p
  intros
  have c := Boxes.sub Solved.smaller
  exact ⟨Inner.prompt_ok c, InnerLaw.valid c⟩

public theorem assemble [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Tick Scripted BufferedCylinder.SignalOK
      SeasonSet PromptSet PrefixLaw SuffixLaw Solved
          Tip.TaleLaw FoldingLayer.TipSeam)
        (Page Evolving Contained Binding Tock FromRT FromTip FromFold : FromArchive) := by
  filter_upwards
  intros
  have p := PromptSet.pair
  have l := PrefixLaw.joint _ p SeasonSet.valid SeasonSet.trim
  have r := SuffixLaw.joint _ p

  -- Exact handclasp at the cut.
  have seam (σ) (h : ‖σ‖ < tiny) : Final.left (Slot.flip, σ) = Final.right (Slot.flip, σ) := by
    refine (l.right (mem_scope.mpr ⟨right_mem_stage Tick.tip.le, h⟩)).trans ?_
    refine (Tip.TaleLaw.input SeasonSet.valid σ h).trans ?_
    refine (FoldingLayer.TipSeam.seam _ Solved.smaller σ h).symm.trans ?_
    exact (r.left (mem_scope.mpr ⟨left_mem_stage Tick.fold.le, h⟩)).symm

  let b : Page := ⟨BufferedCylinder.Signal.launch, staple prefixTime Final.left Final.right,
    Final.pair.vector, Nominal.gamma⟩
  obtain ⟨rb, left, right⟩ := l.ribbon.glue r.ribbon Scripted.reg
    open_prefix open_suffix Tick.fold.le two_overlap seam
  change Ribbon _ (prefixTime ∪ suffixTime) Page.layer at rb
  rw [day_of rfl] at rb

  -- Faithful to each of the four stages.
  have part {I J L M v g} (h : Reads I Page.layer L) (k : Reads J L M)
      (s : J ⊆ I) (a : Lines Final.pair J v g) : Shows J M v g :=
    ⟨h.chain k s, a.ambient, a.gamma⟩
  refine ⟨b, ⟨rb.evolving, Scripted.bound⟩, ⟨rb.contains⟩,
    ⟨rfl, rfl, rb, left, right⟩, tock_of rfl,
    ⟨part left l.left subset_union_left (Scripted.rt _ p)⟩,
    ⟨part left l.right subset_union_right ?_⟩,
    ⟨part right r.left subset_union_left (Scripted.fold _ p)⟩,
    ⟨part right r.right subset_union_right (Scripted.archive _ p)⟩⟩
  rw [SeasonSet.trim]
  exact Scripted.tip _ p

/-! ## Event data -/

public theorem record :
    WStep (FarApart Tick Tock Binding Solved Proper
          Boxes Program.Programmed Program.Reference BufferedCylinder.SignalOK)
        (Event Recorded : Caption) := by
  filter_upwards
  intros
  let evt : Event :=
    { domain := Page.day
      body := Page.layer.base
      omega1 := Page.layer.omega1
      b1 := Page.layer.b1
      ambient := Page.v
      H s := Program.port Final.control s + Final.pair.2.slow.ret s + Final.pair.2.fast.ret s
      J := Final.pair.2.sing
      wind := Final.control.wind
      anchor := Final.anchor
      trim := Final.control.trim }
  refine ⟨evt,
    ⟨rfl, Tock.launch.trans Program.Reference.launch.symm, Binding.gamma, rfl, rfl, rfl, rfl⟩,
    ⟨Boxes.sub Solved.smaller, ?_, fun _ => rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  · intro s
    rw [Program.Programmed.eq, Solved.responds]
    rfl
  -- Preserve the shell feedback as a statement on the actual source.
  intro s hs x hx
  have h := Solved.proxy (show (s, x) ∈ arena from ⟨hs, hx⟩)
  refine Eq.trans ?_ h.symm
  change Nominal.fade s • Page.layer.combined s x =
    Nominal.fade s • Final.left.combined s x
  rcases le_total s Nominal.launch with he | hl
  · rw [Proper.fade_early he, zero_smul, zero_smul]
  rw [(Binding.left.agrees (active hs hl)).combined]

/-! ## Support and exterior -/

theorem confined [Scale] [Params] [Page] [Evolving] [Contained] {s} (hs : s ∈ Page.day)
    (x) (hx : Page.layer.base s x ≠ 0 ∨ Page.layer.omega1 s x ≠ 0) :
    Slot.clearance s x := by
  obtain ⟨_, hp, hn⟩ := (Vortex.Proof.frequent Evolving.evolving (zero_mem_scope hs) hx).exists
  exact Contained.contains _ hp x hn

section
wvariable Evolving Contained Binding

/-- The amplitude bound in the exterior improves to a full jet bound. -/
theorem faint [NearlyInternal.ColKernelTheory]
    {s} (hs : s ∈ Page.day) {x} (hx : 1 < ‖x‖) :
    JetBound (Metric.closedBall 0 ‖x‖) (Page.layer.combined s) x (Real.exp (-10)) := by
  have far : ∀ y ∈ Metric.ball x ‖x‖, 1 < ‖y‖ := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rwa [um_eq_of_near hy]
  have h := Evolving.evolving
  refine NearlyInternal.cjet_vacuum (f := Page.layer.combined s) (zero_lt_one.trans hx)
    ((Binding.ribbon.reg_combined.holdLeft hs).mono (subset_univ _))
    (fun y _ => h.div_combined (zero_mem_scope hs) y) ?_
    (fun y hy => Binding.ribbon.small s hs y (far y hy))
  intro y hy
  have z : Page.layer.base s y = 0 ∧ Page.layer.omega1 s y = 0 :=
    not_or.mp (fun hw => (far y hy).not_ge (confined hs y hw).1)
       |>.imp not_ne_iff.mp not_ne_iff.mp
  rw [h.curl_combined (zero_mem_scope hs), Raw.ω, z.1, z.2, smul_zero, add_zero]
  rfl

end

/-! ## Fields through the slot collar -/

public theorem verbatim [HarmColAlgebra] [HarmCol] [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Proper PromptSet Binding Recorded Caption Evolving Contained Scripted)
        (: Verbatim) := by
  filter_upwards
  intros
  have day {s} (hs : s ∈ collar) (hl : Nominal.launch ≤ s) : s ∈ Page.day :=
    ⟨hs, Or.inl (Recorded.launch.symm ▸ hl)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s _ hearly
    exact (congrFun Binding.vector s).trans (Scripted.main _ PromptSet.pair s hearly)
  · intro s _ hback x hx
    rw [Binding.vector, Both.vector, ite_eq_right hback.not_gt, Pi.add_apply,
      Incident.trial_field PromptSet.pair.2 hx, regular, Caption.H, Caption.J,
      Match.Trial.sing_psi, add_assoc (Program.port Final.control s), regField, regField,
      VJet.ceval_add (Program.port Final.control s), add_assoc]
    rfl
  · unfold source
    rw [Recorded.combo]
    exact reg_fade Binding.ribbon.reg_combined
      (ChamberSolution.open_collar.inter (ChamberSolution.open_after _)) (fun _ => day)
  · intro s hs x hx
    unfold source
    rw [Recorded.combo]
    rcases le_total s Nominal.launch with l | r
    · simp_rw [Proper.fade_early l, zero_smul]
      exact (JetBound.const _).mono (norm_zero.trans_le (Real.exp_pos _).le)
    have hb : ‖Nominal.fade s‖ ≤ 1 :=
      (AsymptoticField.norm_mono (Proper.fade_range s).1 (Proper.fade_range s).2).trans_eq (norm_one)
    exact ((JetBound.const _).smul (faint (day hs r) hx)).mono
      (mul_le_of_le_one_left (Real.exp_pos _).le hb)

public theorem exterior :
    WStep (Verbatim) (: Exterior) := by
  filter_upwards
  intros
  exact ⟨fun s hs x hx =>
    (Verbatim.exterior s (le_mem_collar hs.2) x hx).norm.trans
      (Real.exp_le_one_iff.mpr (by norm_num))⟩

/-! ## Solution properties -/

public theorem foundation [NearlyInternal.ColKernelTheory] [HarmCol] :
    WStep (FarApart Tick Tock PromptSet Boxes
      ChamberSolution.AnnalsLaw ChamberSolution.ParcelLaw FromArchive
          Recorded Caption Solved Evolving Historic Contained Verbatim)
        (: Foundation) := by
  filter_upwards
  intros
  have day : Icc Nominal.launch last ⊆ Page.day := Recorded.launch ▸ Tock.interval
  constructor
  · exact Recorded.domain ▸ day
  · rw [Recorded.domain, Recorded.ambient, ← Recorded.gamma, Recorded.body,
      Recorded.omega1, Recorded.b1]
    have same : {s | (s, 0) ∈ Page.domain} = Page.day :=
      Set.ext fun _ => ⟨fun h => h.1, zero_mem_scope⟩
    exact same ▸ Vortex.Historic.read (v := Page.v) (γ := Page.gamma) Historic.historic
  · rw [Recorded.body, Recorded.omega1]
    exact fun _ hs => confined (day hs)
  · rw [Recorded.ambient]
    -- Identify the incident: note singular input is zero early on both sides.
    intro s hs x hx clear
    rw [incident]
    split
    · rename_i he
      rw [Verbatim.main s (day hs) he]
      have h := (Tick.rt.trans Tick.tip).trans Tick.fold
      have h1 : s < 1 := he.trans_lt (h.lt.trans (by norm_num [ChargingGeometry.entry]))
      rw [ite_eq_right h1.not_ge, add_zero]
    rename_i h
    have zone : Incident.zone s x := by
      refine ⟨hx.trans_lt (by trop []), ?_⟩
      rcases le_total s 1 with l | r
      · exact Or.inl l
      exact Or.inr (lt_of_lt_of_le (by trop []) (clear r))
    rw [Verbatim.afterBack s (day hs) (le_of_not_ge h) x zone]
    split
    · rfl
    rename_i k
    have ok := PromptSet.pair.2
    have l := (not_le.mp k).le
    rw [Caption.J, Match.Trial.sing_psi, ok.slow.emit.early (psi_one ▸ psi_mono l),
      ok.fast.emit.early (l.trans one_lt_kick.le), zero_add, singField, VJet.couter_zero, smul_zero]
  · rw [Caption.wind]; exact Boxes.breeze _ Caption.control
  · intro s hs x hx
    have m := side_sample hs hx
    rw [Caption.wind, Caption.proxy s m.1 (TwoRegionControl.ofSide x) m.2]
    rfl
  · rw [Caption.anchor]; exact Solved.actuated
  · rw [Caption.trim]; exact Caption.control.1.1
  · intro s hs X _
    have h := phi_archive hs
    rw [Recorded.combo, (FromArchive.shows.agrees h).combined]
    exact (coarse_jet PromptSet.ok h _).norm.trans (by trop [])

public theorem algebra [HarmFrame] :
    WStep (Tick Binding Recorded Caption Proper Testimony Program.Sound)
        (: AlgebraLaw) := by
  filter_upwards
  intros
  constructor
  · intro s hs
    rw [← Caption.score]
    exact Program.Sound.late Caption.control hs
  · rw [← funext Caption.score]
    exact Program.Sound.playable Caption.control
  obtain ⟨r, receipt⟩ := Testimony.matched _ Caption.control
  refine ⟨Final.pair.2, r, receipt.matched, ?_, Caption.J, ?_, ?_⟩
  · intro s
    rw [← Caption.score, Caption.H]
  · intro s hs
    rw [delivered, Recorded.combo, (Binding.right.agrees (Or.inr (phi_archive hs))).combined,
      ← Caption.score]
    exact receipt.regular _ hs
  -- Both the proxy on the left and the suffix on the right now give
  -- the actual singular-port readout of this layer (including on the
  -- overlap). Thus the splicing of measurements must be exact.
  have right : EqOn broadcast (hearRight Final.pair) suffixTime := by
    intro s hs
    unfold broadcast source
    rw [Recorded.combo, (Binding.right.agrees hs).combined, Proper.fade_late (suffix_after hs).le]
    simp only [one_smul]
    rfl
  have left : EqOn broadcast (hearLeft Final.pair) early :=
    fun _ hs => exhale_congr _ (fun _ hx => Caption.proxy _ hs _ (one_lt_of_readShell hx))
  have splice := receipt.left
    (fun _ hs => (left hs.1).symm.trans (right hs.2))
  intro s hs
  rcases early_or_suffix hs with h | h
  · exact (splice h).trans (left h).symm
  · exact (receipt.right h).trans (right h).symm

end Steps

/-!
## Higher-order delivery

The actual combined velocity has the necessary jet bounds to read delivery
even to much higher degree. This uses the improved coarse estimates near
the end (from parking; not using deep winding costs). Crucial:
a good bound on the first time derivative even at high derivative
rate.
-/

namespace Delivery

open Metric

section

variable [Scale] [p : Params]

/-- The two costs we propagate through regular-port reading. -/
structure Quick (s : 𝓡) (f : 𝓡 → AsymptoticVector3) : Prop where
  jet : JetBound (widths s) f s price
  cd : ‖dirDerivWithin univ 1 f s‖ ≤ price

theorem Quick.add {s f g} (hf : Quick s f) (hg : Quick s g) :
    Quick s (fun t => f t + g t) where
  jet := (hf.jet.add hg.jet).mono (max_le le_rfl le_rfl)
  cd := by
    rw [hf.jet.reg.cdr.dirDerivWithin_add hg.jet.reg.cdr]
    exact um_add hf.cd hg.cd

theorem Quick.scale {s f} (hf : Quick s f) {a : 𝓡} (ha : ‖a‖ ≤ 1) :
    Quick s (fun t => a • f t) where
  jet := ((JetBound.const a).smul hf.jet).mono
    (mul_le_of_le_one_left (Real.exp_pos _).le ha)
  cd := by
    rw [hf.jet.reg.cdr.dirDerivWithin_const_smul]
    exact um_smul_left ha hf.cd

/-! ### Reading -/

/-- For use with the 1/8 spatial sampling. -/
def fit (f : AsymptoticVector3 → AsymptoticVector3) :=
  VJet.cscale (1 / (1/8)) (VJet.Reader.ball.apply highPort f)

theorem open_band : IsOpen band := by
  let w := Real.exp (-p.B 301)
  have e : band = collar ∩ {s | Fringe w 0 s} := by
    ext
    rw [mem_inter_iff, mem_ofPred, Fringe.rev, sub_zero]
    rfl
  exact e ▸ collar_open.inter (Fringe.openRep_right (Real.exp_pos _) _).isOpen

theorem reading [HarmFrame] [HarmColShift]
    {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
      (h : RegularOn (Function.uncurry f) (band ×ˢ univ))
    (k : ∀ s ∈ band, ∀ x, Quick s (fun t => f t x)) :
    High (fun s => fit (f s)) := by
  let J := VJet.Reader.ball
  have hm : J.Family f band := ⟨open_band, h.mono (fun _ hx => ⟨hx.1, trivial⟩)⟩
  have r := hm.reg_apply highPort
  have small : ‖VJet.cscale (d := highPort) (1 / (1/8))‖ ≤ 1 :=
    (VJet.norm_cscale_le ..).trans (by norm_num [norm_div, norm_ofNat_col])
  refine ⟨r.clm _, fun s hs => ?_, fun s hs => ?_⟩
  · exact ((hm.apply_cjet _ hs (fun x _ => (k s hs x).jet)).clm _).mono
      (mul_le_of_le_one_left (Real.exp_pos _).le small)
  · have t := open_band.mem_nhds hs
    unfold fit
    rw [deriv, ← dirDerivWithin_univ, (r.regAt t).cdr.dirDerivWithin_clm]
    refine (shrinks_norm small _).trans ?_
    exact hm.norm_cds_apply_le highPort hs [1] (fun x _ => (k s hs x).cd)

/-! ### Billing on a slanted line

Note `phi s` is used because the delivery is read as function
of *child* time. First time derivative can pick up a spatial
derivative as well.
-/

def spot (x : AsymptoticVector3) : 𝓡 × AsymptoticVector3 := (1, rStar • ((1/8 : 𝓡) • x))

def slope : 𝓡 →L[𝓡] (𝓡 × AsymptoticVector3) :=
  ContinuousLinearMap.toSpanSingleton 𝓡
    ((Nscl ^ 2)⁻¹, (-(Nscl ^ 2)⁻¹) • boost)

theorem ray (s) (x) :
    spot x + slope s = (phi s, lab (term (phi s)) ((1/8 : 𝓡) • x)) := by
  rw [lab_term, Slot.center, phi, spot]
  change (1 + s * (Nscl ^ 2)⁻¹, _ + s • (-(Nscl ^ 2)⁻¹) • boost) = _
  rw [div_eq_mul_inv s, sub_add_eq_sub_sub, sub_self, zero_sub, ← mul_smul s, mul_neg]
  exact Prod.ext rfl (add_comm ..)

abbrev fee : ℝ := (Real.exp (p.B 265)) ^ 30

variable [FarApart]

/-- Estimate on the slanted line using a bill at sampled space-time. -/
theorem bill {F : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {s} {x}
    (h : Material.Bill fee (spanWidth (phi s)) F (phi s) (lab (term (phi s)) ((1/8 : 𝓡) • x))) :
    Quick s (fun t => F (spot x + slope t)) := by
  have hb : ‖boost‖ ≤ scalePowerNorm 2 := by rw [norm_boost]; trop []
  have a : 0 < fee := pow_pos (Real.exp_pos _) _
  have small : fee ≤ price := by trop []
  constructor
  · have j := h.jet
    rw [← ray] at j
    refine (j.comp_affine (spot x) slope ?_).mono small
    -- Slot rapid rate at corresponding times.
    intro v hv
    change ‖v‖ ≤ (price * max 1 (rapid s))⁻¹ at hv
    constructor <;> rw [mem_closedBall_zero_iff]
    · change ‖v * (Nscl ^ 2)⁻¹‖ ≤ _
      unfold spanWidth
      trop [hv, rapid_phi s, rapid_pos s, rapid_pos (phi s)]
    · change ‖v • (-(Nscl ^ 2)⁻¹) • boost‖ ≤ _
      trop [hv, hb]
  · have r := h.jet.reg
    rw [← ray] at r
    rw [show dirDerivWithin univ 1 (fun t => F (spot x + slope t)) s =
      dirDerivWithin univ (slope 1) F (spot x + slope s) from r.cdr.cds_comp_affine _ _ [1]]
    rw [ray]
    have split : slope 1 = (Nscl ^ 2)⁻¹ • (1, 0) + (0, (-(Nscl ^ 2)⁻¹) • boost) := by
      simp [slope, Prod.smul_mk]
    rw [split, dirDerivWithin_add_dir, dirDerivWithin_smul_dir]
    -- Use the separate slow derivative estimate for ∂t; for the
    -- purely spatial derivative we can afford the jet-estimate loss.
    refine um_add (um_smul_left (by trop []) (h.lip.norm.trans small))
      ((h.jet.dirDerivWithin_of_cost _ (Real.exp_pos (p.B 270)) ?_).norm.trans (by trop []))
    intro c hc
    constructor
    · change c • (0 : 𝓡) ∈ closedBall 0 (spanWidth (phi s) / fee)
      rw [smul_zero]
      exact mem_closedBall_self (by unfold spanWidth; positivity)
    · change c • (-(Nscl ^ 2)⁻¹) • boost ∈ closedBall 0 fee⁻¹
      exact mem_closedBall_zero_iff.mpr (by trop [hb, hc])

end

/-! ### Final application -/

section

open BufferedCylinder Day

wvariable FarApart Dates Tock

theorem late {s} (hs : s ∈ band) : phi s ∈ lateDay := by
  have pos : ChargingGeometry.entry ≤ phi s := by
    rcases hs.2 with h | h
    · exact (show ChargingGeometry.entry ≤
        1 by norm_num [ChargingGeometry.entry]).trans (phi_zero ▸ phi_mono h)
    rw [phi]
    refine le_add_of_sub_left_le ?_
    rw [← neg_le_neg_iff, neg_sub, show 1 - ChargingGeometry.entry =
      3 / 5 by norm_num [ChargingGeometry.entry]]
    exact (col_lt (by norm_num) (by trop [h])).le
  exact ⟨Tock.archive ⟨Or.inl pos, phi_collar hs.1⟩,
    Or.inl (Dates.park_lt.le.trans (le_trans (by norm_num [ChargingGeometry.entry]) pos))⟩

wvariable Evolving Stress Story

def winds (s : 𝓡) (x : AsymptoticVector3) :=
  Nscl⁻¹ • (Function.uncurry Page.layer.combined (spot x + slope s) + Slot.boost)

theorem high [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmColShift] :
    High (fun s => fit (winds s)) := by
  refine reading ?_ ?_
  · have r : Regular (fun p : 𝓡 × AsymptoticVector3 => spot p.2 + slope p.1) :=
      ((RegularOn.const _).prod
        ((RegularOn.const _).smul ((RegularOn.const _).smul RegularOn.id.snd))).add
        (RegularOn.id.fst.clm _)
    refine (RegularOn.const _).smul ((Evolving.evolving.reg_combined.comp
      (r.mono (subset_univ _)) ?_).add (RegularOn.const Slot.boost))
    rintro ⟨s, x⟩ ⟨hs, -⟩
    change spot x + slope s ∈ _
    rw [ray]
    exact ⟨HyperfiniteJoining.zero_mem_scope (late hs).1, trivial⟩
  intro s hs x
  have g := Story.late.write _ (late hs)
  have b : Quick s (fun _ => Slot.boost) :=
    ⟨(JetBound.const _).mono (by rw [norm_boost]; trop []),
      by rw [dirDerivWithin_const, norm_zero]; exact (Real.exp_pos _).le⟩
  exact (((bill (x := x) (g.b _)).add
    ((bill (x := x) (g.b1 _)).scale (a := tau) (by trop [Stress.bound]))).add b).scale
      (a := Nscl⁻¹) (by trop [])

end

public theorem deliveryStep [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmColShift] :
    WStep (FarApart Tock Evolving Recorded BufferedCylinder.Dates Story Stress) (: Delivered) := by
  filter_upwards
  intros
  constructor
  have e : delivery = fun s => fit (winds s) := by
    funext s
    unfold delivery
    rw [Recorded.combo]
    unfold winds
    simp only [ray]
    rfl
  rw [e]
  exact high

end Delivery

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
