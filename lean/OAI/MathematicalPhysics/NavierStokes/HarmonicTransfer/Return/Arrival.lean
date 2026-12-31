module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.MeasuringInverseReturn
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Layover
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Transit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Tale
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapBeam
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Bind
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Perturb
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Anchor feedback and return diagnosis

Paper II A18. We read winds from trial layers and dials: they meet
the hypotheses of the return solver, and so (after the inner solve)
provide analytic feedback for the anchors. At matched settings this
measurement actually applies to the assembled layer, and we can
propagate it to perturbed winds as well.

Outline:

* Define trial `voyage`; we want it suitable for the compass
  (`CompassLaw`) for **all** trials, before even the inner solve.
* Set up packing models (`fleet`).
* Pay for the trial winds for each phase. Record the voyage guarantees
  in `TrialLaw`, checking velocity dependence in discs and vacuum clearance.
* Make the anchor reply (`respond`), reading off measurements after
  the inner solve.
* Reconcile fields for final settings and layer (`baseline`): both
  trips including the measurement in the reply actually work for
  those fields, and this also verifies clearance.
* Compare with neighboring fields for transfer (`returnStep`).
-/

open OAI.Analysis AsymptoticField.AnalyticDisc AsymptoticField.Flow
open AsymptoticField.SeparatedParameters Harmonic.SolidHarmonic
open PotentialTheory.BiotSavart
open scoped AsymptoticField.Hyperfinite AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.Return

open AsymptoticField TwoRegionControl Set Slot JoinedLayer Metric
open scoped FastPack

/-! ## Trial winds -/

section
variable [Scale] [Params] [Capacity] [Program.Script]

/-- Trial regular field (trial ports). -/
def swell (q : Both) (s : 𝓡) :=
  regField (Program.port q.1 s + q.2.slow.ret s + q.2.fast.ret s)

/-- Velocity up to the flip; only used in exterior. -/
def fair (q : Both) : Wind :=
  (fun t x => q.1.proxy (t, x)) + swell q

variable [Router] [Stress] [FoldingLayer.Tale] [ChamberSolution.Annals]

/-- Velocity after flip: now using actual phase-solver layers, still trial. -/
def current (q : Both) := (FoldingLayer.Tale.layer q.prompt).combined + swell q

def flood (q : Both) := (ChamberSolution.Annals.layer q.prompt).combined + swell q

/-- Voyage for reading at trial dials. -/
def voyage (q : Both) : Voyage where
  lay := fair q
  shuttle := current q
  late := flood q

end

/-! ### Schedule facts -/

section
variable [Scale] [Params]

theorem in_first : Inlet.times ⊆ ChamberSolution.first :=
  fun _ h => ⟨ChamberSolution.after_of_le h.1, h.2.trans_lt ChamberSolution.seam_onset⟩

/-- Before onset the trial regular field is simply the dials' program. -/
theorem swell_early [Capacity] [Program.Script] [FarApart] {q t}
    (hq : q ∈ bothSet) (h : t ≤ onset) : swell q t = Program.play q.1 t := by
  rw [swell, hq.2.slow.ret.early h, hq.2.fast.ret.early (h.trans onset_lt_kick.le),
    add_zero, add_zero]
  rfl

/-! ### The layover zone is exterior -/

theorem lay_exterior [FarApart] [Fleet] [FleetLaw] {t} (ht : t ∈ layTimes)
    {x} (hx : x ∈ firstDeck.zone t) : 1 < ‖x‖ := by
  rw [lay_zone ht hx]
  trop []

end

/-! ## Charging regular velocities on any of the zones -/

section
variable [Scale] [Params] {I : Set 𝓡} {d : 𝓡 → Set AsymptoticVector3} {r : ℝ}

/-- Zone within the port normalization radius. -/
private abbrev Reads (I : Set 𝓡) (d : 𝓡 → Set AsymptoticVector3) :=
  Through I d (fun _ x => ‖x‖ ≤ ‖Rc‖)

wvariable HarmCol Program.Sound

theorem swell_disc {q} (e : Disc q) (h : ∀ z, ‖z‖ < 1 → q z ∈ bothSet) (t x) :
    Disc (fun z => swell (q z) t x) :=
  (((Program.Sound.rig t e.fst fun z hz => (h z hz).1).add
      (Asymptotic.Disc.history_eval e.snd.fst.fst t)).add
        (Asymptotic.Disc.history_eval e.snd.snd.fst t)).map
    (VJet.cevalL (Rc⁻¹ • x))

variable [FarApart]

private theorem play {c} (hc : c ∈ controlBox)
    (hd : Reads I d) (hr : r ≤ ‖Rc‖) :
    Sound I d r (fee 266) (Program.play c) :=
  let h := Program.Sound.playable hc
  spread_sound hd hr (h.reg.ni.mono (subset_univ _)) (fun t _ => (h.jet t).norm.trans (by trop []))

/-- Before port onset the regular field differs little, even on trials,
from its zero-dial setting. -/
private theorem variation [Boxes] {q} (hq : q ∈ bothSet)
    (hi : ∀ t ∈ I, t ≤ onset)
    (hd : Reads I d) (ho : ∀ t ∈ I, IsOpen (d t)) :
    Sound I d 1 (e 160)⁻¹ (swell q - Program.play 0) := by
  have reg := (Program.Sound.playable hq.1).reg.sub
    (Program.Sound.playable Boxes.control.zero).reg
  have h := fun t (_ : t ∈ I) => (Program.Sound.near hq.1 t).trans
    (show _ ≤ (e 160)⁻¹ by trop [])
  refine (spread_sound hd (show 1 ≤ _ by trop []) (reg.ni.mono (subset_univ _)) h).congr ?_ ho
  intro t ht x _
  rw [Pi.sub_apply, swell_early hq (hi _ ht)]
  exact congrFun (regField_sub ..).symm x

end

/-! ## The packing models -/

section
variable [Scale] {a b c : 𝓡}

/-- Pointwise elimination for gluing along two legs. -/
@[elab_as_elim]
private theorem glue {X : Type} {t : 𝓡} {P : X → Prop}
    {x y : X} (z : X) (hz : z = if t ≤ b then x else y) (ht : t ∈ Icc a c)
    (l : t ∈ Icc a b → P x) (r : t ∈ Icc b c → P y) : P z := by
  rw [hz]
  split
  · rename_i h; exact l ⟨ht.1, h⟩
  · rename_i h; exact r ⟨le_of_not_ge h, ht.2⟩

variable [Params] {v w f g u : Wind}

/-- Carry on with the next layover. -/
private theorem concat (h : Layover a b v f) (k : Layover b c w g)
    (ab : a ≤ b) (bc : b ≤ c) (hv : EqOn u v (Icc a b)) (hw : EqOn u w (Icc b c)) :
    CanLayover a c u := by
  let m : Wind := fun t => if t ≤ b then f t else g t
  have left {t} (ht : t ∈ Icc a b) : m t = f t := ite_eq_left ht.2
  have right {t} (ht : t ∈ Icc b c) {x} (hx : ‖x‖ < 1) : m t x = g t x := by
    rcases ht.1.lt_or_eq with lt | rfl
    · exact congrFun (ite_eq_right lt.not_ge) _
    · rw [left ⟨ab, le_rfl⟩, h.stop x hx, k.start x hx]
  refine ⟨m, {
    start := by rw [left ⟨le_rfl, ab⟩]; exact h.start
    stop := fun _ hx => (right ⟨bc, le_rfl⟩ hx).trans (k.stop _ hx)
    ni := NearlyInternalOn.Icc_prod_union
      (h.ni.congr fun _ hp => congrFun (left hp.1) _)
      (k.ni.congr fun _ hp => right hp.1 (mem_ball_zero_iff.mp hp.2))
    traj := fun x hx =>
      (((h.traj x hx).congr_field (fun _ ht => congrFun (hv ht) _)).congr
        (fun _ ht => congrFun (left ht) _)).Icc_union
        (((k.traj x hx).congr_field (fun _ ht => congrFun (hw ht) _)).congr
          (fun _ ht => right ht hx))
    reg := fun t ht => glue (m t) rfl ht (h.reg t) (k.reg t)
    jet := fun t ht => glue (m t) rfl ht (h.jet t) (k.jet t)
    det := fun t ht => glue (m t) rfl ht (h.det t) (k.det t)
    loc := fun t ht => glue (m t) rfl ht (h.loc t) (k.loc t)
    far := fun t ht => glue (m t) rfl ht (h.far t) (k.far t)
  }⟩

private theorem readDeck [FarApart] {d : Deck}
    (h : Portage a b d.v d.map) : Reads (Icc a b) d.zone := by
  rintro t ht x ⟨y, hy, hx⟩
  trop [hx, h.loc _ ht _ hy]

end

section
wvariable Fleet FoldingLayer.Carriage Program.Script

/-- For the packing motions in the reference fleet, same velocity (for
zero dials) in both. Also identify the shuttling zone. -/
class Uniform : Prop where
  first : firstDeck.v = Program.play 0
  second : secondDeck.v = Program.play 0
  pocket : ∀ t, secondDeck.zone t = FoldingLayer.pocket t

end

theorem fleet [HarmCol] :
    WStep
      (FarApart Tick Boxes Program.Sound Program.OnRT Program.OnTip Program.OnFold
        BufferedCylinder.HasLayover Tip.HasLayover FoldingLayer.CarriageLaw)
      (Fleet FleetLaw : Uniform) := by
  filter_upwards
  intros
  have z := Boxes.control.zero
  obtain ⟨f, h⟩ := BufferedCylinder.HasLayover.canLayover
  obtain ⟨g, k⟩ := Tip.HasLayover.canLayover
  obtain ⟨m, p⟩ := concat (u := Program.play 0) h k Tick.rt.le Tick.tip.le
    (fun _ ht => Program.OnRT.eq z (HyperfiniteJoining.Icc_subset_stage ht))
    (fun _ ht => Program.OnTip.eq z (HyperfiniteJoining.Icc_subset_stage ht))
  let : Fleet := ⟨⟨Program.play 0, m⟩, ⟨Program.play 0, FoldingLayer.Carriage.map⟩⟩
  have q : Portage Slot.flip ChargingGeometry.entry secondDeck.v secondDeck.map :=
    { FoldingLayer.CarriageLaw.portage with
      traj := fun _ hx => (FoldingLayer.CarriageLaw.portage.traj _ hx).congr_field
        (fun _ ht => congrFun (Program.OnFold.eq z (HyperfiniteJoining.Icc_subset_stage ht)) _) }
  exact ⟨inferInstance, ⟨p, play z (readDeck p.toPortage) (by trop []),
    q, play z (readDeck q) (by trop []), FoldingLayer.CarriageLaw.arrive⟩, ⟨rfl, rfl, fun _ => rfl⟩⟩

/-! ## The proxy wind -/

section
wvariable FarApart FleetLaw

/-- Proxy: a dial for reading in the exterior before we can even use
actual layers. At every point we need in the first phase, this
exterior clearance is available. -/
private theorem proxy {f : Proxy} (h : f.Good) :
    Sound layTimes firstDeck.zone 1 (e 160)⁻¹ (fun t x => f (t, x)) := by
  have mem {t} (ht : t ∈ layTimes) {x} (hx : x ∈ firstDeck.zone t) :
      (t, x) ∈ arena := ⟨Or.inl ht.2, lay_exterior ht hx⟩
  refine {
    ni := h.reg.ni.mono fun _ p => mem p.1 p.2
    reg := fun t ht => h.reg.comp ((RegularOn.const t).prod RegularOn.id) fun _ hx => mem ht hx
    div := fun _ ht _ hx => h.div _ (mem ht hx)
    jet := ?_
  }
  intro t ht x hx
  refine ((h.jet _ (mem ht hx)).right (fun y hy => ⟨?_, ?_⟩)).mono (by trop [])
  · exact mem_closedBall_self (Real.exp_pos _).le
  · exact closedBall_subset_closedBall (lay_exterior ht hx).le hy

end

section
wvariable HarmCol FarApart Tick Boxes FleetLaw Uniform Program.Sound

private theorem lift_proxy {q} (hq : q ∈ bothSet) :
    firstDeck.Accept layTimes (fair q) := by
  have ho := fun t (_ : t ∈ layTimes) => firstDeck.zone_open t
  rw [Deck.Accept, fair, Uniform.first, add_sub_assoc]
  exact Sound.add_same (proxy hq.1.1.2)
    (variation hq (fun _ ht => (early_lt_onset (Or.inl ht.2)).le)
      (readDeck FleetLaw.lay.toPortage) ho)

end

/-! ## Using layer winds -/

section
variable [Scale]

def emptyAt (L : Vortex) (t : 𝓡) (x : AsymptoticVector3) : Prop := L.base t x = 0 ∧ L.omega1 t x = 0

theorem layer_clear {L : Vortex} {t x} {r : ℝ} (hr : 0 < r)
    (h : ∀ σ, ‖σ‖ < r → L (t, σ) x = 0) :
    emptyAt L t x := by
  refine ⟨h 0 (by simpa), ?_⟩
  have e : (fun σ => (L (t, σ)).ω x) =ᶠ[nhds 0] fun _ => 0 :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hr) fun σ hs =>
      congrArg Prod.fst (h σ (mem_ball_zero_iff.mp hs))
  exact (cds_congr_nhds (S := univ) e [1]).trans (dirDerivWithin_const ..)

private theorem sound {I d r A} {v : Wind}
    (h : RegularOn (Function.uncurry v) (I ×ˢ univ))
    (div : ∀ t ∈ I, ∀ x, cdiv univ (v t) x = 0)
    (jet : Through I d (fun t x => JetBound (closedBall 0 r) (v t) x A)) :
    Sound I d r A v where
  ni := h.ni.mono fun _ hx => ⟨hx.1, trivial⟩
  reg t ht := h.comp ((RegularOn.const t).prod RegularOn.id) fun _ _ => ⟨ht, trivial⟩
  div t ht x _ := div t ht x
  jet := jet

variable [Params] [NearlyInternal.ColKernelTheory] [Stress]

/-- Take a combined layer wind; we reduce soundness on the solver zone
to just a spatial jet estimate there. -/
private theorem layer_sound {I d r A B H τ L} (h : Vortex.Evolving B H τ L)
    (hi : ∀ t ∈ I, (t, 0) ∈ B)
    (jet : Through I d (fun t x => JetBound (closedBall 0 r) (L.combined t) x A)) :
    Sound I d r A L.combined :=
  sound (h.reg_combined.mono (prod_mono (fun _ ht => hi _ ht) (Subset.refl _)))
    (fun _ ht => h.div_combined (hi _ ht)) jet

end

section
wvariable NearlyInternal.ColKernelTheory FarApart Stress
  ChamberSolution.AnnalsLaw ChamberSolution.ParcelLaw

/-- A single coarse price suffices on both parts of the archive. -/
private theorem price_archive {p : ThroughLayer.Prompt} (hp : p.OK) {I d}
    (hs : I ⊆ ChamberSolution.hours) : Priced I d (ChamberSolution.Annals.layer p).combined :=
  layer_sound (ChamberSolution.AnnalsLaw.historic hp).toEvolving
    (fun _ ht => ⟨hs ht, ChamberSolution.zero_mem_disk⟩)
    (fun _ ht x _ => ((Steps.coarse_jet hp (hs ht) x).mono (by trop [])).mono_set
      (closedBall_subset_closedBall (by trop [])))

end

section
wvariable HarmCol NearlyInternal.ColKernelTheory FarApart
  Tick Boxes FleetLaw Uniform RouterLaw Program.Sound
  Stress FoldingLayer.TaleLaw FoldingLayer.PocketLaw

private theorem lift_fold {q} (hq : q ∈ bothSet) :
    secondDeck.Accept shuttleTimes (current q) := by
  have p := Both.prompt_ok hq
  have ho := fun t (_ : t ∈ shuttleTimes) => secondDeck.zone_open t
  rw [Deck.Accept, Uniform.second, current, add_sub_assoc]
  refine Sound.add_same (layer_sound (FoldingLayer.TaleLaw.ambient p).evolving ?_ ?_)
    (variation hq (fun _ ht => ht.2.trans Tick.arch.le)
      (readDeck FleetLaw.shuttle) ho)
  · exact fun _ ht => ⟨HyperfiniteJoining.Icc_subset_stage ht, mem_ball_self (Real.exp_pos _)⟩
  · intro t ht x hx
    rw [Uniform.pocket] at hx
    have j := FoldingLayer.PocketLaw.jet p t ht x hx
    exact (j.1.add ((JetBound.const tau).smul j.2)).mono (by trop [Stress.bound])

end

/-! ## During straining

Here it's crucial that even the combined reading is controlled
after normalizing the thin directions.
-/

namespace Inlet

open MovingLoop

wvariable FarApart

private theorem patch_unit {x} (hx : x ∈ patch) : ‖x‖ < 1 :=
  (mem_closedBall_zero_iff.mp hx).trans_lt (by trop [])

wvariable Contraction

section
wvariable Strain

private theorem accept {v}
    (h : Priced times channel v)
    (j : ∀ t ∈ times, ∀ x ∈ patch,
      JetBound (closedBall 0 1) (wind v t - Function.curry thinWind t) x (scalePowerNorm (-0.99))) :
    Accept v where
  ni :=
    regular_tube.ni.comp
      (((Contraction.reg.ni.inv (fun _ _ => (Contraction.pos _).ne')).comp
        NearlyInternalOn.id.fst (mapsTo_univ ..)).prod
      (h.ni.comp (NearlyInternalOn.id.fst.prod (regular_pos.ni.mono (subset_univ _)))
        (fun _ hp => ⟨hp.1, _, hp.2, rfl⟩))) (mapsTo_univ ..)
  reg t ht :=
    regular_tube.comp ((RegularOn.const _).prod
      ((h.reg t ht).comp (regular_pos.comp ((RegularOn.const t).prod RegularOn.id) (mapsTo_univ ..))
        (fun _ hx => ⟨_, hx, rfl⟩))) (mapsTo_univ ..)
  jet := by
    intro t ht
    refine ⟨max (scalePowerNorm (-0.99)) 1, fun x hx => ?_⟩
    have profile : JetBound (closedBall 0 1) (Function.curry thinWind t) x 1 :=
      (Strain.jetWind t (patch_unit hx).le).right
        (fun y hy => by
          simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp hy)
    have main := ((j t ht x hx).add profile).mono_set (fun _ hy =>
      mem_closedBall_zero_iff.mpr (patch_unit hy).le)
    simpa only [Pi.sub_apply, sub_add_cancel] using main
  error t ht x hx := (j t ht x hx).norm.trans (by trop [])

end

wvariable Program.OnAccel TrackMatches Router Stress ChamberSolution.Annals

/-- Difference from the model in normalized coordinates: due solely to
the layer. (No port yet active here beyond the program.) -/
private theorem residual {q} (hq : q ∈ bothSet) {t} (ht : t ∈ times) :
    wind (flood q) t - Function.curry thinWind t =
      wind (ChamberSolution.Annals.layer q.prompt).combined t := by
  have e : swell q t = VJet.ceval (Meridian.zjet (tone t)) := by
    rw [swell_early hq (ht.2.trans ChamberSolution.seam_onset.le),
      Program.OnAccel.eq hq.1 (ChamberSolution.after_of_le ht.1)]
    exact (eval_tone t).symm
  funext x
  rw [Pi.sub_apply, wind, flood, Pi.add_apply, e, Pi.add_apply, tube_eq, map_add]
  rw [← tube_eq, ← tube_eq]
  exact add_sub_cancel_right ..

end Inlet

section
open Inlet MovingLoop

wvariable HarmCol NearlyInternal.ColKernelTheory FarApart RouterLaw Program.Sound Program.OnAccel
  MovingLoop.TrackMatches MovingLoop.Strain Stress ChamberSolution.AnnalsLaw
    ChamberSolution.ParcelLaw ChamberSolution.BeamLaw

private theorem lift_inlet {q} (hq : q ∈ bothSet) :
    Strains (flood q) := by
  have nz := fun t => (Contraction.pos t).ne'
  have le := fun (t y) => Strain.le (t, y)
  have p := Both.prompt_ok hq
  have j : ∀ t ∈ times, ∀ x ∈ patch, JetBound (closedBall 0 1)
      (wind (ChamberSolution.Annals.layer q.prompt).combined t) x (scalePowerNorm (-0.99)) :=
    fun t ht x hx =>
      (ChamberSolution.BeamLaw.beam p t (in_first ht) _ (nz t) (le t) x (patch_unit hx)).2
  have ho := fun t (_ : t ∈ times) => channel_open t
  have price : Priced times channel (flood q) := by
    have hd : Reads times channel :=
      fun t _ _ hx => (channel_size t hx).trans (by trop [])
    exact Sound.add_same (price_archive p (fun _ h => ChamberSolution.first_hours (in_first h)))
      ((play hq.1 hd (by trop [])).congr
        (fun _ ht _ _ => congrFun (swell_early hq (ht.2.trans ChamberSolution.seam_onset.le)) _) ho)
  exact ⟨accept price (fun t ht => (residual hq ht).symm ▸ j t ht), price⟩

end

/-! ## Collection

Here at slot end the program has again stopped. We add just a tiny
regular velocity.
-/

section
wvariable Program.Sound FarApart

/-- After handoff to collection: beyond the program, when ports come online,
just small fields in the aperture. -/
private theorem collecting_swell [HarmCol] {q} (hq : q ∈ bothSet) :
    Sound collecting pond 1 (scalePowerNorm (-0.2)) (swell q) := by
  have late : 0.75 ≤ ChamberSolution.seam := by
    rw [ChamberSolution.seam, le_sub_comm, show (1 : 𝓡) - 0.75 = 1 / 4 by norm_num]
    by_contra! h
    trop [AsymptoticField.norm_mono (by norm_num) h.le]
  have hc : collecting ⊆ collar := fun _ ht => (in_second ht).2
  have reg :=
    (((Program.Sound.playable hq.1).reg.add hq.2.slow.ret.reg).mono
      (subset_univ collecting)).add (hq.2.fast.ret.reg.mono hc)
  refine spread_sound (r := Rc) (fun t _ x hx => hx.1.trans (by trop [])) (by trop []) reg.ni ?_
  intro t ht
  rw [Program.Sound.late hq.1 (late.trans ht.1), zero_add]
  trop [hq.2.slow.ret.norm (mem_univ t), hq.2.fast.ret.norm (hc ht)]

end

section
wvariable HarmCol NearlyInternal.ColKernelTheory FarApart
  RouterLaw Program.Sound ChamberSolution.AnnalsLaw
  ChamberSolution.ParcelLaw Collect.Gather Collect.Law

private theorem lift_collect {q} (hq : q ∈ bothSet) :
    Gathers (flood q) := by
  have p := Both.prompt_ok hq
  have s := collecting_swell hq
  constructor
  · refine Collect.Law.nearby (Collect.Gather.speed p) ?_
    intro t ht x hx
    rw [flood, Pi.add_apply, add_sub_cancel_left]
    exact (s.jet t ht x hx).mono_set (closedBall_subset_closedBall (by trop []))
  · exact Sound.add_same (price_archive p (fun _ h => ChamberSolution.second_hours (in_second h)))
      (s.mono subset_rfl (fun _ _ => subset_rfl) (by trop []) (by trop []))

end

/-! ## Full voyage -/

section
open Inlet MovingLoop

section
wvariable Program.Script Router Stress FoldingLayer.Tale ChamberSolution.Annals Fleet Collect.Barge
  MovingLoop.Track MovingLoop.Contraction

/-- Our trial winds pay for an acceptable voyage; dependence in discs;
solver zones clear throughout the phases using actual layer solutions. -/
class TrialLaw : Prop where
  valid {q} : q ∈ bothSet → (voyage q).Accept
  plot {q} : Disc q → (∀ z, ‖z‖ < 1 → q z ∈ bothSet) → Voyage.Plot (voyage ∘ q)
  shuttle : ∀ q ∈ bothSet,
    Through shuttleTimes secondDeck.zone (emptyAt (FoldingLayer.Tale.layer q.prompt))
  inlet : ∀ q ∈ bothSet,
    Through Inlet.times channel (emptyAt (ChamberSolution.Annals.layer q.prompt))
  collect : ∀ q ∈ bothSet,
    Through collecting pond (emptyAt (ChamberSolution.Annals.layer q.prompt))

end

theorem trial [HarmCol] [NearlyInternal.ColKernelTheory] :
    WStep
      (FarApart Tick Boxes FleetLaw Uniform RouterLaw Program.Sound Program.OnAccel
        Stress FoldingLayer.TaleLaw FoldingLayer.PocketLaw MovingLoop.TrackMatches MovingLoop.Strain
        ChamberSolution.AnnalsLaw ChamberSolution.ParcelLaw
          ChamberSolution.BeamLaw Collect.Gather Collect.Law)
      (: TrialLaw) := by
  filter_upwards
  intros
  have nz := fun t => (Contraction.pos t).ne'
  have le := fun (t y) => Strain.le (t, y)
  constructor
  · exact fun h => ⟨lift_proxy h, lift_fold h, lift_inlet h, lift_collect h⟩
  · intro q e h
    have s := swell_disc e h
    have pe := Both.prompt_rig e h
    have ph := fun z hz => Both.prompt_ok (h z hz)
    constructor
    · intro t _ x _
      exact (e.fst.fst.snd.map (BoundedContinuousFunction.evalCLM 𝓡 (t, x))).add (s t x)
    · intro t ht x hx
      rw [Uniform.pocket] at hx
      have j := FoldingLayer.PocketLaw.disc pe ph t ht x hx
      exact (j.1.add ((Disc.const tau).smul j.2)).add (s t x)
    · rintro t ht _ ⟨x, hx, rfl⟩
      exact (ChamberSolution.BeamLaw.rig t (in_first ht) _ (nz t) (le t)
        x (patch_unit hx) pe ph).add (s _ _)
    · intro t ht x hx
      exact (Collect.Gather.rig ht hx pe ph).add (s t x)
  · intro q hq t ht x hx
    rw [Uniform.pocket] at hx
    exact layer_clear (Real.exp_pos _) (FoldingLayer.PocketLaw.vacuum (Both.prompt_ok hq) t ht x hx)
  · rintro q hq t ht _ ⟨x, hx, rfl⟩
    have h := ChamberSolution.BeamLaw.beam (Both.prompt_ok hq) t (in_first ht) _
      (nz t) (le t) x (patch_unit hx)
    exact layer_clear (Real.exp_pos _) (fun σ ha => (h.1 σ ha).1)
  · intro q hq t ht x hx
    exact layer_clear (Real.exp_pos _)
      (fun _ => Collect.Gather.vacuum (Both.prompt_ok hq) ht hx)

end

/-! ## The rule feeding back the measured return -/

open Compass Transfer

section
wvariable Program.Script Router Stress FoldingLayer.Tale
  ChamberSolution.Annals JoinedLayer.Inner Compass Commission

/-- The anchor reply in the outer matching equations. Precisely: inner solve →
measurement (solving backwards through all four phases, for the issue diagnosis)
→ recoding according to the commission. This recoding gives us the
strict gain, and the operations respect dependence in discs. -/
class Dispatch [Responder] : Prop where
  rule (c) : Responder.reply c =
    Commission.rule.recode (Compass.measure (voyage (Inner.pair c)))

end

theorem respond :
    WStep
      (CompassLaw TrialLaw
        Program.OnShore Transfer.Ready InnerLaw)
      (Responder ResponseLaw : Dispatch) := by
  filter_upwards
  intros
  let r : Responder := ⟨Commission.rule.recode ∘ measure ∘ voyage ∘ Inner.pair⟩
  refine ⟨r, ?_, ⟨fun _ => rfl⟩⟩
  have rule := Ready.adm.recodes
  rw [Program.OnShore.shore] at rule
  constructor
  · exact fun _ hc => rule.gain (CompassLaw.cove (TrialLaw.valid (InnerLaw.valid hc)))
  · intro c e hc
    have e' := InnerLaw.rig e hc
    have hc' := fun z hz => InnerLaw.valid (hc z hz)
    have a := fun z hz => TrialLaw.valid (hc' z hz)
    exact rule.disc (fun z hz => CompassLaw.cove (a z hz))
      (CompassLaw.disc a (TrialLaw.plot e' hc'))

/-! ## Reconciliation after solving -/

section
wvariable Caption

theorem regular_eq : regular = swell Final.pair := by
  funext t
  rw [regular, Caption.H]
  rfl

wvariable FarApart Tick FleetLaw Foundation Proper

/-- Up to the flip: identity with actual velocity, and in fact
the field comes from exterior. -/
private theorem lay_lands :
    Through layTimes firstDeck.zone (fun t x =>
      (combo + regular) t x = fair Final.pair t x ∧
      Event.body t x = 0 ∧ Event.omega1 t x = 0) := by
  intro t ht x hx
  have ext := lay_exterior ht hx
  constructor
  · have e := Caption.proxy t (Or.inl ht.2) x ext
    rw [source, Proper.fade_late ht.1, one_smul] at e
    rw [regular_eq, Pi.add_apply, Pi.add_apply, e]
    rfl
  · have h := Foundation.support t
      ⟨(Proper.launch.2.le.trans watch.reset_back.le).trans ht.1,
        (early_lt_onset (Or.inl ht.2)).le.trans onset_lt_last.le⟩ x
    constructor
    · by_contra bad
      exact ext.not_ge (h (.inl bad)).1
    · by_contra bad
      exact ext.not_ge (h (.inr bad)).1

end

section
wvariable Caption Recorded

/-- For the remaining fields the source is read directly
from one of the phase solver layers. -/
private theorem same_lands {L : Vortex} {t x}
    (h : LocalAgreement Page.layer L t)
    (vac : emptyAt L t x) :
    (combo + regular) t x = (L.combined + swell Final.pair) t x ∧
    Event.body t x = 0 ∧ Event.omega1 t x = 0 := by
  rw [regular_eq, Recorded.combo, Recorded.body, Recorded.omega1, h.base, h.omega1]
  exact ⟨by rw [Pi.add_apply, h.combined]; rfl, vac⟩

end

theorem baseline [HarmCol] :
    WStep
      (CompassLaw TrialLaw Program.OnShore
        PromptSet Caption Dispatch FarApart Tick FleetLaw Program.Sound Proper
        FromFold FromArchive Recorded Foundation)
      (Baseline BaselineLaw : Reaches) := by
  filter_upwards
  intros
  have lands :
      (voyage Final.pair).Lands (combo + regular) regular
        (fun t x => Event.body t x = 0 ∧ Event.omega1 t x = 0) := by
    constructor
    · exact lay_lands
    · intro t ht x hx
      exact same_lands (FromFold.shows.agrees (HyperfiniteJoining.Icc_subset_stage ht))
        (TrialLaw.shuttle _ PromptSet.pair t ht x hx)
    · intro t ht x hx
      exact same_lands (FromArchive.shows.agrees (ChamberSolution.first_hours (in_first ht)))
        (TrialLaw.inlet _ PromptSet.pair t ht x hx)
    · intro t ht x hx
      exact same_lands (FromArchive.shows.agrees (ChamberSolution.second_hours (in_second ht)))
        (TrialLaw.collect _ PromptSet.pair t ht x hx)
    · intro t ht
      have early : t ≤ Slot.flip :=
        ht.2.trans (watch.enter_turn.le.trans ((Tick.back.trans Tick.rt).trans Tick.tip).le)
      rw [regular_eq, swell_early PromptSet.pair (early_lt_onset (Or.inl early)).le]
      funext x
      rw [Program.play, Program.Sound.early PromptSet.pair.1 ht.2, VJet.ceval_zero]
      rfl
  have h := TrialLaw.valid PromptSet.pair
  obtain ⟨c, ch, ci, cl, cv⟩ := CompassLaw.issues h lands
  have e : Commission.rule.recode c.inverse = Event.anchor := by
    rw [ci, Caption.anchor]
    exact (Dispatch.rule Final.control).symm
  let b : Baseline := ⟨c⟩
  refine ⟨b, ⟨?_, e, ?_, cv⟩, ⟨?_⟩⟩
  · rwa [Program.OnShore.shore]
  · exact fun _ ht le => cl.far _ ⟨ht.1, le⟩
  · rw [Program.OnShore.shore]
    exact CompassLaw.pockets h lands

/-! ## Comparison in neighbor fields -/

open Baseline

theorem returnStep :
    WStep (FarApart BaselineLaw NearField) (: Returns) := by
  filter_upwards with p
  intros
  have D := BaselineLaw.diagnoses
  have g := NearField.sound
  have mem {x : AsymptoticVector3} (h : ‖x‖ ≤ ‖rSide‖) : x ∈ closedBall 0 ‖rSide‖ := by
    simpa [mem_closedBall] using h
  have loc {f : AsymptoticVector3 → AsymptoticVector3} (h : ∀ x ∈ coveBall, ‖f x‖ ≤ ‖rSide‖) :
      tube coveBall (fee 267)⁻¹ f ⊆ closedBall 0 ‖rSide‖ :=
    fun _ hy => mem (tube_norm_le (by trop []) h _ hy)
  have a : Admits chart (combo + regular) regular (combo + plate) plate := by
    have wr : (fee 267)⁻¹ ≤ (fee 265)⁻¹ := by trop []
    have small : Real.exp (-p.B 1030) ≤ (fee 270)⁻¹ := by trop []
    constructor
    · rw [add_sub_add_left_eq_sub]
      exact g.mono parent_subset_Icc (fun _ ht => loc (D.parent_loc _ ht)) wr small
    · exact g.mono child_subset_Icc (fun _ ht => loc (D.child_loc _ ht)) wr small
  have b : Close chart (combo + regular) regular (combo + plate) plate
      (Real.exp (-p.B 1030)) := by
    constructor
    · intro t ht x hx
      rw [norm_sub_rev]
      simp only [Pi.add_apply, add_sub_add_left_eq_sub]
      exact (g.jet _ (parent_subset_Icc ht) _ (mem (D.parent_loc _ ht _ hx))).norm
    · intro t ht x hx
      rw [norm_sub_rev]
      exact (g.jet _ (child_subset_Icc ht) _ (mem (D.child_loc _ ht _ hx))).norm
  obtain ⟨c', h⟩ := D.perturb
  refine ⟨_, _, D, h.diagnoses a, BaselineLaw.recode, ?_⟩
  intro x hx
  exact ((h.near a b).inverse x hx).trans (by trop [])

end HarmonicTransfer.Return

end

end OAI.MathematicalPhysics.NavierStokes
