module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Commission
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Wander
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes

/-!
# Shooting and pricing a full branch
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open BufferedCylinder (Day Hall)
open scoped Matrix Matrix.Norms.Elementwise
open scoped Estimates

/-!
## Shooting triple scripts

Correspondence of Roll's constant flags (recorded relative to the
α mount) to the physical axes. Also the eligibility chart comparison
to assign through Sharp's low-rate theory. See Sharp's `Pulse` for rotation,
normal and stroke lemmas.

-/

section
open PlaneKinematics (Flag)
variable [Scale]

variable [Params]

lemma flag_tilt (e : AsymptoticVector2) (t : Triple) :
    (GramTriple.mount e α).rotate t.flag = GramTriple.mount e (tilt t) := rotate_mount ..

lemma flag_det (t : Triple) : t.flag.det = 1 := by
  simp [Triple.flag, inclination, Flag.det, Flag.x, Flag.y]

lemma sight_tilt (t : Triple) : Sight (tilt t) := Sight.digit _

variable {a b : 𝓡}

variable [HarmonicTransfer.FarApart]

lemma sight_inv (ha : Sight a) : ‖ - a⁻¹‖ ≤ kp 1.642 := by
  rw [norm_neg, norm_inv, ha.norm]
  tfast

lemma pitch_unit (ha : Sight a) (hb : ‖b‖ ≤ high 0.87) : ‖1 - a * b‖ = 1 := by
  trop [ha.norm, hb]

public lemma pitch_ne (ha : Sight a) (hb : ‖b‖ ≤ high 0.87) : 1 - a * b ≠ 0 :=
  norm_pos_iff.mp ((pitch_unit ha hb).symm ▸ zero_lt_one)

lemma tangent_fee (ha : Sight a) (hb : ‖b‖ ≤ high 0.87) :
    ‖tangentSlope a b‖ ≤ kp 0.87 := by
  rw [tangentSlope, norm_div, pitch_unit ha hb, div_one]
  exact hb

variable {e : AsymptoticVector2}

omit [HarmonicTransfer.FarApart] in
lemma clock_axis (he : e ⬝ᵥ e = 1) (t : Triple) (L : 𝓡) :
    Aimed e (strong (tilt t) L) (t.flag, L) := by
  dsimp only [Aimed, PlaneKinematics.Shear.flag]
  rw [flag_tilt]
  have h := (sight_tilt t).ne_zero
  exact ⟨flag_det t, lens_axis he h _, lens_amp e h _⟩

lemma brush_axis (he : e ⬝ᵥ e = 1) {t : Triple} (ht : t.OK) :
    Aimed e (brushSlope t, t.kick) (t.weak, t.kick) := by
  dsimp only [Aimed, PlaneKinematics.Shear.flag]
  rw [show t.weak = t.flag.compose (kicker t.b) from rfl,
    GramTriple.rotate_compose, flag_tilt, Flag.compose_det, flag_det, kicker_det, mul_one]
  have h := pitch_ne (sight_tilt t) ht.pitch
  exact ⟨rfl, kick_axis he h _, kick_amp he h _⟩

/-! ## Licensing a triple -/

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]

public lemma suffix_launch [GridOK] (i : Port) {t} (ht : t ∈ (scene i).c.S) :
    (scene i).c.a' < t := by
  have L := GridOK.timed₂
  have f : Fringe collar (t2.gate t2.m) t :=
    Fringe.rev.mpr ((mem_thicken_Ici (Real.exp_pos _)).mp ht.2)
  change t2.start t2.m < t
  refine f.lower (L.laws.start_lt le_rfl) ?_
  rw [L.laws.norm_start le_rfl, L.speed]
  tfast

variable [Canvas] [FinalInsertion.Collars] [Framed]
open Canvas

omit [HarmonicTransfer.FarApart] in
lemma tilted_shape (i : Port) {x} (hx : x ∈ (chart i).U) (p : Triple)
    {t} (ht : t ∈ (chart i).tape) :
    (chart i).g p.tilt x t =
      ((GramTriple.mount (scene i).e (tilt p)).push ((scene i).N x t)).shape := by
  rw [Chart.g, Chart.tri, Framed.axes i _ hx _ ht, ← GramTriple.rotate_push,
      show inclination p.tilt = p.flag from rfl, flag_tilt]
  rfl

variable [Switch] [Kit] [Releases]
open Releases

lemma eligible [GridOK] (i j k) {x} (hx : x ∈ (chart i).U)
    (hok : ((book i).script j k).OK)
    (hlow : ((book i).script j k).Low (chart i) x) :
    (stamp i j).Admits (scene i) k x := by
  let p := (book i).script j k
  refine ⟨p.b, rfl, pitch_ne (sight_tilt p) hok.pitch, ?_⟩
  intro t ht hm f
  have handtime : t ∈ Icc (chart i).launch (PressureLaw.hand 1) :=
    ⟨(Framed.launch i).trans_le (suffix_launch i ht).le, hm.1.2⟩
  have tape : t ∈ (chart i).tape :=
    ⟨handtime.1, handtime.2.trans (hand_lt_finish (by simp)).le⟩
  have hf : EqOn ((chart i).g p.tilt x) f (chart i).tape :=
    fun _ => tilted_shape i hx p
  have hc : (chart i).clock p.tilt x t = PlaneKinematics.Shape.clock f (scene i).c.a' t := by
    rw [Chart.clock, ← Framed.launch i]
    apply intervalIntegral_congr
    rw [uIcc_of_le tape.1]
    exact fun _ hs => congrArg _ (hf ⟨hs.1, hs.2.trans tape.2⟩)
  rw [← hf tape, ← hc]
  exact (hlow _ handtime).trans (mul_le_mul_of_nonneg_right (by tfast)
    ((norm_nonneg _).trans (le_max_left ..)))
end


namespace Account
-- Work under common stage hypotheses.
variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]
variable [FinalInsertion.Collars]

open Releases
open Canvas
variable [Canvas] [Album]
variable [HarmonicTransfer.FarApart] [Framed]

abbrev slopeFee := kp 1.642
abbrev doseFee := spn 1.062

omit [Switch] [Kit] [Releases] [Album] [FarApart] in
lemma sub (i : Port) : (station i).U ⊆ (chart i).U := (Framed.region i).ge

/-! ## Lens panels -/

variable [Terminal] [Planned]

lemma kick_slope (i j) {x} (hx : x ∈ (station i).U) :
    ‖((panels i j).kick x).slope‖ ≤ kp 0.87 := by
  rw [Planned.slope i j _ (sub i hx)]
  exact tangent_fee .base (((Planned.issued i).price.tab j).jet_norm (sub i hx) |>.trans (by tfast))

omit [FinalInsertion.Collars] [Framed] in
lemma kick_dose (i j) {x} (hx : x ∈ (station i).U) :
    ‖((panels i j).kick x).dose‖ ≤ doseFee :=
  ((Planned.ticket i j).kick x hx).trans (by tfast)

omit [FinalInsertion.Collars] [FarApart] [Framed] in
lemma focus_ok (i j) {x} (hx : x ∈ (station i).U) :
    ((panels i j).focus x).OK :=
  ((Planned.ticket i j).focus x hx).focus

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
    [Screen] [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Canvas] [Album] [Framed]
    [Terminal] [Planned] in
lemma kick_le : kp 0.87 ≤ slopeFee := by tfast

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
    [Screen] [Switch] [Kit] [Releases] [FinalInsertion.Collars] [Canvas] [Album] [Framed]
    [Terminal] [Planned] in
lemma smaller : doseFee ≤ slopeFee := by tfast

lemma focus_fee (i j) {x} (hx : x ∈ (station i).U) :
    ‖(panels i j).focus x‖ ≤ slopeFee := by
  have g := focus_ok i j hx
  have hr : ‖B‖ ^ 2 * cap 728 ≤ slopeFee := by
    rw [norm_B]
    tfast
  simp only [Prod.norm_def]
  refine max_le (max_le ?_ (g.r_bound.trans hr)) (max_le (g.D_bound.trans (by tfast))
    (g.L_bound.trans (by tfast)))
  change ‖((panels i j).focus x).time‖ ≤ _
  rw [Planned.time i j _ (sub i hx)]
  exact (span_small (span_focus ((Planned.issued i).mem j))).trans (by tfast)

variable [FinalInsertion.StationLaw]

lemma raw_bill (i) : Bill (stand i) (fun j => raw (panels i j)) slopeFee := by
  refine Bill.jet_of_disc (showRegion i) ((Planned.ni i).mono (prod_mono Subset.rfl (sub i)))
    (Real.exp_pos _).le (fun j x hx => Planned.wide i j x (sub i hx)) ?_
  intro j x hx
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (max_le (((Planned.ticket i j).power x hx).trans smaller) ?_) (focus_fee i j hx)
  rw [Prod.norm_def]
  exact max_le ((kick_slope i j hx).trans kick_le) ((kick_dose i j hx).trans smaller)

lemma focus_bill (i) :
    Bill (stand i) (aim i) slopeFee :=
  (raw_bill i).snd.pull (Planned.ok i).date

/-! ## Triple parameters -/

abbrev r (i : Port) (k : Fin 4) (j : CueNo) := (book i).script j k

omit [FinalInsertion.Collars] [FarApart] [Framed] [FinalInsertion.StationLaw] in
lemma triples (i k) : Triple.ListOK (r i k) := (Planned.ok i).triple k

omit [FinalInsertion.Collars] [Framed] [FinalInsertion.StationLaw] in
lemma triple_dose (i k j) : ‖(r i k j).L‖ ≤ doseFee :=
  ((triples i k).ok j).slope.trans (by tfast)

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm] [LaunchLabels.Address]
  [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases] [FinalInsertion.Collars]
  [Canvas] [Album] [Framed] [Terminal] [Planned] [FinalInsertion.StationLaw] in
lemma varies_tangent (a b : CueNo → 𝓡) (ha : Varies a) (hb : Varies b)
    (hsa : ∀ j, Sight (a j)) (hpb : ∀ j, ‖b j‖ ≤ high 0.87) :
    Varies (fun j => tangentSlope (a j) (b j)) :=
  hb.ni.div ((NearlyInternalOn.const _).sub (ha.ni.mul hb.ni))
    fun _ _ => pitch_ne (hsa _) (hpb _)

/-- A posting schedule by constant tilt at each marker, exact wherever
the bin is active. -/
structure Posting (i : Port) (b : Fin 14) : Prop where
  actual : Bill (stand i) (fun j x => (shots i j x b).slope) slopeFee
  table : Varies (ad b i)
  bound (j) : ‖ad b i j‖ ≤ slopeFee
  swing (j) : ∀ x ∈ (station i).U, ∀ y ∈ (station i).U,
    ‖(shots i j x b).slope - (shots i j y b).slope‖ ≤ kp 0.87
  agrees (j) : ∀ x ∈ (station i).U, bin i j x ≠ 0 → ad b i j = (shots i j x b).slope

omit [Hall] [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [FinalInsertion.Collars] [Canvas] [Album] [FarApart]
  [Framed] [Terminal] [Planned] [FinalInsertion.StationLaw] in
lemma post_const {i p} (hne : p ≠ Part.kick)
    (f : CueNo → 𝓡) (hf : Varies f) (hb : ∀ j, ‖f j‖ ≤ slopeFee)
    (he : ∀ j x, ((stamp i j).full (brushIn i j) x p).slope = f j) :
    Posting i p.index := by
  have h : ∀ j x, (shots i j x p.index).slope = f j := by
    intro j x
    rw [shots_full]
    exact he j x
  have e : ad p.index i = f := by
    funext j
    rw [ad, ite_eq_right (Part.index_bij.injective.ne hne), h]
  constructor
  · simp only [h]
    exact Bill.varies hf hb
  · rwa [e]
  · rwa [e]
  · simp only [h, sub_self, norm_zero]
    intros
    exact (Real.exp_pos _).le
  · simp [h, e]

lemma post_kick (i) : Posting i Part.kick.index := by
  let b j := (grid i).aim ((book i).date j)
  have hb : ∀ j, ‖b j‖ ≤ high 0.87 := fun _ => ((Planned.issued i).rim _).trans (by tfast)
  have e : ad Part.kick.index i = fun j => tangentSlope α (b j) := by
    funext j; rw [ad, ite_eq_left rfl]
  constructor
  · simp only [shots_full]
    exact (raw_bill i).fst.snd.fst.pull (Planned.ok i).date
  · rw [e]
    exact varies_tangent _ _ (.const _) ((Planned.issued i).call.pull (Planned.ok i).date)
      (fun _ => .base) hb
  · rw [e]
    exact fun j => (tangent_fee .base (hb j)).trans kick_le
  · intro j x hx y hy
    rw [shots_full, shots_full]
    let a := (book i).date j
    change ‖((panels i a).kick x).slope - ((panels i a).kick y).slope‖ ≤ _
    trop [kick_slope i a hx, kick_slope i a hy]
  · intro j x hx hx'
    rw [e, shots_full]
    change tangentSlope α (b j) = ((panels i ((book i).date j)).kick x).slope
    rw [Planned.slope i _ x (sub i hx), (Planned.issued i).plateau _ x (sub i hx) hx']

lemma post (i b) : Posting i b := by
  have h (k) : Varies fun j => -(tilt (r i k j))⁻¹ :=
    (triples i k).tilt.varies (fun l => -(α + (inclination l).x.2)⁻¹)
  obtain ⟨p, rfl⟩ := Part.index_bij.surjective b
  cases p with
  | clock k | reset k =>
    exact post_const (by simp) _ (h k) (fun _ => sight_inv (sight_tilt _)) fun _ _ => rfl
  | brush k =>
    have hb := fun j => ((triples i k).ok j).pitch
    refine post_const (by simp) (fun j => brushSlope (r i k j)) ?_
      (fun j => (tangent_fee (sight_tilt _) (hb j)).trans kick_le) fun _ _ => rfl
    exact varies_tangent _ _ ((triples i k).tilt.varies fun l => α + (inclination l).x.2)
      (triples i k).pitch (fun _ => sight_tilt _) hb
  | lens => exact post_const (by simp) _ (.const _) (fun _ => sight_inv .base) fun _ _ => rfl
  | kick => exact post_kick i

lemma doses (i b) : Bill (stand i) (fun j x => (shots i j x b).dose) doseFee := by
  obtain ⟨p, rfl⟩ := Part.index_bij.surjective b
  simp only [shots_full]
  cases p with
  | clock k => exact .varies (triples i k).slope (triple_dose i k)
  | reset k => exact (Bill.varies (triples i k).slope (triple_dose i k)).neg
  | brush k =>
    exact .varies (triples i k).kick (fun j => ((triples i k).ok j).kick.trans (by tfast))
  | lens =>
    exact ((raw_bill i).fst.fst.pull (Planned.ok i).date).jet_reprice (showRegion i)
      (Real.exp_pos _).le (fun _ x hx => (Planned.ticket i _).power x hx)
  | kick =>
    exact ((raw_bill i).fst.snd.snd.pull (Planned.ok i).date).jet_reprice (showRegion i)
      (Real.exp_pos _).le (fun _ _ hx => kick_dose i _ hx)

/-! ## Shooting commission -/

omit [FinalInsertion.Collars] [Framed] [FinalInsertion.StationLaw] in
lemma good (i j) : (stamp i j).Good (scene i) :=
  ⟨fun _ => sight_tilt _, fun k => triple_dose i k j, Planned.ticket i _⟩

lemma ordinary (i j) : ∀ x ∈ (station i).U, Address.Ordinary (run i j x) := by
  intro x hx
  unfold run
  refine ⟨fun b => ((post i b).actual.tab j).jet_norm hx, ?_, ?_⟩
  · intro n
    induction n using Fin.lastCases with
    | last =>
      change ‖(0 : 𝓡)‖ ≤ _
      rw [norm_zero]; exact (Real.exp_pos _).le
    | cast b =>
      rw [Address.dose_cast]
      exact ((doses i b).tab j).jet_norm hx
  · intro k
    simp only [Part.place, Address.dose_cast, shots_full]
    exact ((triples i k).ok j).kick.trans (by tfast)

lemma shot_bill (i b) : Bill (stand i) (fun j x => shots i j x b) slopeFee :=
  ((post i b).actual.prod (doses i b)).mono (max_le le_rfl smaller)

lemma papers : Commissioned where
  good := good
  ordinary := ordinary
  axes i j x h := by
    rw [shots, Function.comp_apply, Part.ofIndex_early, Script.word]
    have he : (station i).e ⬝ᵥ (station i).e = 1 := FinalInsertion.StationLaw.unit _
    generalize @Fin.divNat 4 3 h = k
    generalize @Fin.modNat 4 3 h = n
    fin_cases n
    · exact clock_axis he ..
    · exact brush_axis he ((triples i k).ok j)
    · exact clock_axis he ..
  store i := .pi fun b => (shot_bill i b).store.joint
  wide i j _ hx _ hv := .pi fun b => ((shot_bill i b).tab j).jet_disc (showRegion i) hx hv

/-! ## Posted schedule -/

omit [FinalInsertion.StationLaw] in
lemma mask (i) : Bill (stand i) (bin i) 1 :=
  ((Planned.issued i).mask.pull (Planned.ok i).date).restrict
    (.jet (sub i) (steps_subset (by tfast) (by tfast)))

omit [FinalInsertion.Collars] [FarApart] [Framed] [FinalInsertion.StationLaw] in
lemma target_ok (i j) {x} (hx : x ∈ (station i).U) : (aim i j x).OK :=
  focus_ok i _ hx

lemma peak (i) : Bill (stand i) (fun j x => (aim i j x).r) tall :=
  (focus_bill i).fst.snd.jet_reprice (showRegion i) (by unfold tall cap; positivity)
    (fun j _ hx => (target_ok i j hx).r_bound)

lemma axis (i) : Bill (stand i) (fun j x => (aim i j x).D) doseFee :=
  (focus_bill i).snd.fst.jet_reprice (showRegion i) (Real.exp_pos _).le
    (fun j _ hx => (target_ok i j hx).D_bound.trans (by tfast))

lemma lens (i) : Bill (stand i) (fun j x => (aim i j x).L) doseFee :=
  (focus_bill i).snd.snd.jet_reprice (showRegion i) (Real.exp_pos _).le
    (fun j _ hx => (target_ok i j hx).L_bound.trans (by tfast))

omit [Switch] [Kit] [Releases] [Album] [FarApart] [Terminal] [Planned] [FinalInsertion.StationLaw] in
lemma fine (i) : (Book.box (chart i)).Gives (detail i) :=
  .jet (sub i) Subset.rfl

variable [GridOK] [Lights]

omit [FinalInsertion.StationLaw] in
lemma permission (i j k) : ∀ x ∈ (station i).U, (book i).weak j k x ≠ 0 →
    (stamp i j).Open (scene i) k x :=
  fun x hx hw => (Lights.ready _).open_stamp hx (good i j)
    (eligible i j k (sub i hx) ((triples i k).ok j) ((Planned.ok i).low j k x (sub i hx) hw))

lemma schedule : Notice where
  schedule i := (Planned.issued i).timing.pull (Planned.ok i).date
  timing i _ := (Planned.issued i).mem _
  mask := mask
  range i _ x hx := (Planned.issued i).values _ x (sub i hx)
  collar i j x hx hb := by
    rw [← Framed.collar i]
    exact (Planned.issued i).collar _ x (sub i hx) hb
  slope k i := (post i k).table
  bound k i := (post i k).bound
  exact_ad k i := (post i k).agrees
  swing k i := (post i k).swing
  dose k i := doses i k
  focus i j _ := target_ok i j
  exact_time i _ x hx := (Planned.time i _ x (sub i hx)).symm
  panel := focus_bill
  peak := peak
  axis := axis
  lens := lens
  soft i k := ((Planned.ok i).weak k).restrict
    (.jet (sub i) (steps_subset (by tfast) (by tfast)))
  soft_range i j k x hx := (Planned.ok i).values j k x (sub i hx)
  permission := permission
  freight i := (Planned.ok i).coeff.restrict (fine i)
  pin i := (Planned.ok i).pin.restrict (fine i)
  active i j x hx := (Planned.ok i).aperture j x (sub i hx)

end Account

public theorem commission :
    WStep (HarmonicTransfer.FarApart Planned GridOK FinalInsertion.StationLaw Lights
      Framed)
      (Commissioned : Notice) := by
  filter_upwards
  intros
  exact ⟨Account.papers, Account.schedule⟩

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
