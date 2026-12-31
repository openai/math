module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Fees.Station
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic

/-!
# The Ghost invoice

Install Ghost geometry for P slots.

1. Upgrade the yaw-projector estimate to a station quote.
2. Read the vorticity seed at time 1 and transport along all paths;
   this closes the ordinary price book.
3. Issue the P bearing needed by installers.
4. Movement prices for the tilt step (Invoices).
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Geo.Fees

open Analysis.AsymptoticField MovingDomain Set Filter Function
open PressureFeedback
open DifferentialLayer (Defo)
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology FastMatrix

local notation "Pose" => DifferentialLayer.Defo 𝓡

open Playbill Cadence ReferenceMotion Ports HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder
  (Day Hall Appointment Dates Signal)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)

variable [Scale] [p : Params]

namespace Play
open Geo.Ghost
open GhostID

/-! ### Some elementary price and region bounds -/

abbrev src := LeadingFrame.Source.ghost

omit p in
lemma bill {M : AsymptoticMatrix3} {P d} (hd : 1 ≤ d) (h : ‖bar d M‖ ≤ P) (Y) :
    LeadingFrame.Bill d (LeadingFrame.rise Y d) P P M where
  hor i hi := by
    have hd := zero_lt_one.trans_le hd
    rw [le_div_iff₀' hd, ← norm_rod hd, ← norm_smul, ← plane_col _ _ hi]
    trop [h]
  ver := by
    have y : d ^ 3 ≤ LeadingFrame.rise Y d := le_max_left ..
    refine (bar_mulVec_box (zero_lt_one.trans_le hd) h (x := LeadingFrame.rise Y d) ?_).trans_eq
      (mul_div_assoc ..).symm
    exact ⟨by trop [y, hd], by simp [asymptoticUnitVec]; trop [y, hd]⟩

lemma neighbors {F G : Pose} {d} (hd : 1 ≤ d)
    (h : ‖bar₂ d (G - F)‖ ≤ src.contrast) : LeadingFrame.Neighbors src d F G :=
  ⟨bill hd ((norm_fst_le _).trans h) _, bill hd ((norm_snd_le _).trans h) _⟩

omit p in
lemma bead [Material.Farm] {x} (hx : x ∈ PortEnvironment.Bearing.beard) : x ∈ house \ yard 6.05 := by
  have h : ‖Material.Farm.garden.mark x - fixed (6.22 : ℝ)‖ < 1 := by
    rw [fixed_ofScientific]
    exact hx
  exact yard_diff (by norm_num) (by norm_num) h

lemma tower_late [FarApart] [BufferedCylinder.Day]
    [BufferedCylinder.Dates] [BufferedCylinder.Hall] {t}
    (ht : t ∈ PortEnvironment.Bearing.tower) : t ∈ common t1.m :=
  have e : (0.5 : 𝓡) ∈ hours := hours_ord.out zero_mem_hours one_mem_hours (by norm_num)
  exposure_subset_common le_rfl (ExposureLaw.ord.out
    (ExposureLaw.phi (mem_image_of_mem _ zero_mem_hours))
    (ExposureLaw.phi (mem_image_of_mem _ e)) ht)

-- Group parameters by stage: quotes, paths, pricing.

wvariable FarApart YardLaws Plate.OnScreen LaunchLabels.AddressOK Opened

variable {i : ℕ} {t : 𝓡} {x : AsymptoticVector3}

/-! ### Quote and pose through paths -/

omit [FarApart] [YardLaws] [JoinedLayer.Page] [Plate.OnScreen] [LaunchLabels.AddressOK] in
lemma stage : Scene Playbill.ghost g := ⟨Opened.ghost, .inl rfl⟩

omit [FarApart] [YardLaws] [Signal] [Repinning.Base] [Return.Baseline]
  [CoupledStages.StageGeometry] [GhostID] [Opened] in
lemma vert (hx : x ∈ house) : ‖PolarPhase.Polar.dr x‖ ≤ 1 := by
  rw [PolarPhase.Polar.dr, norm_inj2]
  exact LaunchLabels.AddressOK.narrow (disk hx)

omit [YardLaws] in
lemma quoted : Quote (taken pose (g.Y station)) := by
  obtain ⟨L, q, c⟩ := Opened.priced
  have h t (ht : t ∈ (LaunchDepth.Track.screen t1) station) x (hx : x ∈ house) θ := c t ht x hx θ
  simp only [bar₂_sub] at h
  have size : ∀ t ∈ (LaunchDepth.Track.screen t1) station, ∀ x ∈ house, ∀ θ,
      ‖bar₂ (d₁ station t) (taken pose (g.Y station) (t, x, θ))‖ ≤ PolarPhase.pr 329 := by
    intro t ht x hx θ
    trop [q.size t ht x hx θ, h t ht x hx θ]
  refine ⟨size, ?_, ?_⟩
  · intro t ht x hx x' hx' θ θ' near
    have l := q.variation t ht x hx x' hx' θ θ' near
    rw [bar₂_sub] at l ⊢
    -- Via both ends of the leading pair
    exact um_trans ((h t ht x hx θ).trans (by tfast))
      (um_trans' l ((h t ht x' hx' θ').trans (by tfast)))
  · intro t ht one x hx θ
    have hs := q.size t ht x hx θ
    have e := h t ht x hx θ
    have s := size t ht x hx θ
    simp only [one, bar₂_one] at hs e s
    let M := L (t, x, θ)
    rw [← sub_add_cancel (spin _) (spin M), dotProduct_add]
    trop [q.tilt t ht one x hx θ, vert hx,
      spin_sub (taken pose (g.Y station) (t, x, θ)) M, hs, e, s]

omit [YardLaws] in
lemma station_size (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) station) (hx : x ∈ house) :
    ‖bar₂ (d₁ station t) (reel (g.y ξ station) (t, x))‖ ≤ PolarPhase.pr 329 := by
  have s := quoted.size t ht x hx (pose x + ξ)
  rw [taken_section] at s
  exact s

wvariable GridOK Routes Depth₁ Days WindingPlacement.Ready₁

lemma through_size (hi : i ≤ station) (ξ)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    ‖bar₂ (d₁ i t) (reel (g.y ξ i) (t, x))‖ ≤ PolarPhase.pr 329 := by
  rcases split hi le_rfl ht with h | ⟨hlt, he⟩
  · rw [stage.same h ξ hx, h.depth]
    exact station_size ξ h.at_j hx
  · exact (stage.early_size hlt ht he ξ hx).trans (by tfast)

/-! ### Vorticity and premium geometry -/

wvariable BufferedCylinder.Dates

omit [Routes] [WindingPlacement.Ready₁] [YardLaws] in
lemma seed_est (ξ) (hx : x ∈ house) :
    ‖seed Playbill.ghost g ξ x‖ ≤ PolarPhase.pr 329.2 ∧
    ‖PolarPhase.Polar.dr x ⬝ᵥ seed Playbill.ghost g ξ x‖ ≤ Real.exp (-0.9 * p.B 365) := by
  have ht := at_late le_rfl late_one
  have hd := late_depth le_rfl late_one
  rw [← stage.spin_eq le_rfl ξ ht hx]
  constructor
  · have b := station_size ξ ht hx
    rw [hd, bar₂_one] at b
    trop [b]
  · have b := quoted.tilt 1 ht hd x hx (pose x + ξ)
    rw [taken_section] at b
    exact b

lemma carried (hi : i ≤ station) (ξ)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    ‖vortex (g.y ξ i) (t, x)‖ ≤ PolarPhase.pr 329.5 / d₁ i t := by
  have b : ‖bar (d₁ i t) (MovingDomain.frame (g.y ξ i) (t, x))‖ ≤ PolarPhase.pr 329 :=
    (norm_fst_le _).trans (through_size hi ξ ht hx)
  have e : seed Playbill.ghost g ξ x 2 = 0 := SupplementaryPaths.spin_up _ _
  rw [stage.cauchy hi ξ ht hx, le_div_iff₀' (deep_pos hi _), ← norm_rod (deep_pos hi _),
    ← norm_smul, ← plane _ _ e]
  trop [b, (seed_est ξ hx).1]

omit [Routes] [WindingPlacement.Ready₁] [YardLaws] in
/-- Spin variation at the station. Evaluate at depth one; this works both
on a section and for free angles. -/
lemma spin_gap (ht : t ∈ (LaunchDepth.Track.screen t1) station) (ξ ξ') (hx : x ∈ house)
    {x'} (hx' : x' ∈ house)
    (h : ‖bar₂ (d₁ station 1)
      (reel (g.y ξ station) (1, x) - reel (g.y ξ' station) (1, x'))‖ ≤ (PolarPhase.pr 364.1)⁻¹) :
    ‖spin (reel (g.y ξ station) (t, x)) - spin (reel (g.y ξ' station) (t, x'))‖ ≤
      (PolarPhase.pr 364)⁻¹ := by
  have hu := at_late le_rfl late_one
  rw [(stage.level le_rfl ξ _ hu x hx).2.2 _ ht, (stage.level le_rfl ξ' _ hu x' hx').2.2 _ ht]
  have a := station_size ξ hu hx
  have b := station_size ξ' hu hx'
  rw [late_depth le_rfl late_one, bar₂_one] at h a b
  exact (spin_sub ..).trans (by trop [h, a, b])

wvariable Calendar Theatre Semiplay Repinning.Weather
wvariable Plate.Room Plate.Charges Plate.Clear
variable [RebootTheory]

omit [FarApart] [YardLaws] [JoinedLayer.Page] [Plate.OnScreen] [LaunchLabels.AddressOK]
  [Encore] [Act] [GridOK] [Routes] [Depth₁] [Days] [WindingPlacement.Ready₁] [Dates] [Calendar]
  [Theatre] [Repinning.Weather] [Plate.Room] [Plate.Charges] [Plate.Clear] [RebootTheory] in
lemma view : GhostView g := Semiplay.ghost Opened.ghost

section

omit [Plate.Charges]

lemma rewards (hi : i ≤ station) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (P T w)
    (rates : w ≤ (PolarPhase.pr 431)⁻¹ ∧ PolarPhase.pr 329.9 ≤ T ∧ T ≤ P) :
    Scene.Reward (g.y ξ i) i t P T w :=
  stage.honors view.toView hi ξ (PolarPhase.pr 329.5)
    ⟨by tfast, rates.1, by tfast, (le_trans (by tfast) rates.2.1), rates.2.2,
      (le_trans (by tfast) rates.2.1)⟩
    (fun _ hu _ hx => carried hi ξ hu hx)
    (fun _ hu _ hx => (through_size hi ξ hu hx).trans (by trop [rates])) ht

lemma slice (hi : i ≤ station) (ξ)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) : Slice (g.y ξ i) i t := by
  obtain ⟨_, he, pose⟩ := rewards hi ξ ht (PolarPhase.pr 330)
    (PolarPhase.pr 329.9) space ⟨by tfast, le_rfl, by tfast⟩
  refine ⟨he, pose, ?_, ?_⟩
  · intro x hx
    rw [stage.spin_eq hi ξ ht hx]
    exact (seed_est ξ hx).1.trans (by tfast)
  · intro x hx
    rw [stage.spin_eq hi ξ ht hx]
    exact (seed_est ξ hx).2

lemma priced : Ghost.Price g.Y where
  level hi ξ := stage.level hi ξ
  slice hi ξ _ ht := slice hi ξ ht
  variation t ht x hx x' hx' θ θ' near :=
    ⟨(quoted.variation t ht x hx x' hx' θ θ' near).trans (by tfast),
     spin_gap ht (θ - pose x) (θ' - pose x') hx hx'
       (quoted.variation _ (at_late le_rfl late_one) x hx x' hx' θ θ' near)⟩

end

/-! ### Bearing -/

section
open PortEnvironment
wvariable BufferedCylinder.Appointment

-- For the P installers: a berth, with extra turning estimates
-- near a beard of selected labels.
omit [Routes] [WindingPlacement.Ready₁] [Dates] [Calendar] [RP.BannerID]
  [Semiplay] [Repinning.Weather] [Plate.Room] [Plate.Charges]
  [Plate.Clear] [RebootTheory] [LaunchLabels.AddressOK] in
lemma berth (ξ) : Launch.Strip.Berth (g.y ξ nodeStar) g.x where
  law :=
    (((stage.journey ξ).tour Nstar).grow
      (yard_mono (show (6.05 : ℝ) ≤ 7 by norm_num))
      (YardLaws.margin (show (7 : ℝ) < 8 by norm_num) (by norm_num))).euler
  cage _ h := stage.cage Nstar ξ h.1 h.2
  core h _ hn := yard_mono (show (6.05 : ℝ) ≤ 6.08 by norm_num)
    ((stage.motion Nstar ξ).inside h hn).2
  tangent h :=
    tangent_of_spin ((stage.move Nstar ξ).vol _ h)
      (stage.cauchy Nstar ξ h.1 h.2) (SupplementaryPaths.spin_up _ _)
  close := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ late
    change _ ≤ Real.exp (-p.B 303) / d₁ 0 t
    have j : nodeStar ≤ activateP := Nstar.trans (GridOK.nj.trans
      (GridOK.jp.trans GridOK.p_act)).le
    have c : t ∈ common nodeStar := Days.nest j GridOK.actP.lt.le
      ⟨ht.1, PortEnvironment.suffixBand.mpr (snow_after late)⟩
    rw [Depth₁.line.same (Nat.zero_le _) (onDeck Nstar) c.2, ← (plate_same Nstar c hx).eq_of_nhds]
    exact (distance (stage.near Nstar ξ t ht) hx).1.trans
      (div_le_div_of_nonneg_right (by tfast) (deep_pos Nstar _).le)

omit [Routes] [WindingPlacement.Ready₁] [Calendar] [RP.BannerID] [Semiplay] [Repinning.Weather]
  [Plate.Room] [Plate.Clear] [RebootTheory] [Appointment] [LaunchLabels.AddressOK] in
lemma ferrule (hi : i ≤ station) (ξ) (ht : t ∈ Bearing.tower) (hx : x ∈ house \ yard 6.05) :
    Ferrule 330.1 (g.y ξ i) t x :=
  stage.end_piece (by tfast) hi ξ (tower_late ht) hx

lemma bearing (ξ) : Bearing.P (g.y ξ nodeStar) g.x where
  toBerth := berth ξ
  hero _ ht :=
    (rewards Nstar ξ ht Bearing.priceP (PolarPhase.pr 330) Bearing.widthP
      ⟨by tfast, by tfast, by tfast⟩).2.1
  facing _ ht _ hx :=
    (ferrule Nstar ξ ht (bead hx)).pose.fst.norm.trans (by tfast)
  turn t ht x hx j := by
    have h := bead hx
    have r := regularAt_reel (stage.regAt Nstar ξ (at_late Nstar (tower_late ht)) h.1)
    change ‖dirDerivWithin univ _ (fun p => (reel (g.y ξ nodeStar) p).1) _‖ ≤ _
    rw [r.cdr.dirDerivWithin_fst]
    exact ((ferrule Nstar ξ ht h).first j).fst.norm

theorem premium : Ghost.Premium :=
  ⟨priced, bearing, stage.ferrule (by tfast)⟩

end

/-! ### For the tilt step -/

variable {x' : AsymptoticVector3}

section

omit [Plate.Charges]

lemma shape (hi : i ≤ station) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) :
    LeadingFrame.Shape (d₁ i t) (LeadingFrame.rise src.height (d₁ i t)) src.fee src.fee
      (MovingDomain.frame (g.y ξ i) (t, x)) := by
  have d := stage.det hi ξ ht hx
  have b : ‖bar (d₁ i t) (MovingDomain.frame (g.y ξ i) (t, x))‖ ≤ src.fee :=
    ((slice hi ξ ht).hero.frame x hx).norm.trans (by tfast)
  refine ⟨bill (deep hi _) b _, ?_⟩
  have h := wedge_low (M := bar (d₁ i t) _) ((det_bar ..).trans d)
  rw [wedge_bar (deep_pos hi t)] at h
  change _ ≤ ‖wedge _‖
  trop [deep hi t, b, h]

lemma air (hi : i ≤ station) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ house) {w}
    (hw : ‖w‖ ≤ reach t / PolarPhase.pr 330.2) :
    LeadingFrame.Air (LeadingFrame.ray (Ghost.path i ξ x) t w) src.fee := by
  have width : ‖w‖ < Playbill.ghost.dial.base t :=
    hw.trans_lt (div_lt_div_of_pos_left (reach_pos t) (Theatre.dial _).load_pos (by tfast))
  have ok := view.seat_ok hi
  have file := view.sectionFiled hi ξ
  have m : (t, x) ∈ floor i := ⟨ht, hx⟩
  constructor
  · change MovingDomain.HasLineExtensionBound _ (fun z => MovingDomain.frame (g.y ξ i) (t + z * w, x))
    obtain ⟨C, h⟩ := PortEnvironment.frame_hasLineExtensionBound ok.sheet file
    exact ⟨C, h.time_fare ok (p := (t, x)) (w := w) m (.inl width)⟩
  · change Fare (fun z => strain (g.y ξ i) (t + z * w, x)) _
    exact (hasLineExtensionBound_strain ok.sheet file (stage.move hi ξ).vol).time_narrow ok
      (p := (t, x)) (w := w) m
      (fun _ h => ((slice hi ξ h.1).hero.grad x hx).norm.trans (by tfast))
      (width.trans_le ((Theatre.dial _).base_le_span _))

lemma receipt (hi : i ≤ station) {S} (ok : Ticket i S) (ξ) (hx : x ∈ house) :
    LeadingFrame.Receipt src S (d₁ i) (Ghost.path i ξ x) where
  reg :=
    (regularOn_reel (stage.move hi ξ).reg (op_floor _)).comp (f := fun t => (t, x))
      (by fun_prop) (fun _ ht => ⟨ok.times ht, hx⟩)
  det _ ht := stage.det hi ξ (ok.times ht) hx
  deriv t ht := by
    have r := stage.regAt hi ξ (ok.times ht) hx
    change HasDerivAt _ (MovingDomain.frame (MovingDomain.dot (g.y ξ i)) (t, x)) _
    rw [← MovingDomain.dot_frame r]
    exact r.frame.hasDerivAt_dot
  shape _ ht := shape hi ξ (ok.times ht) hx
  day _ ht _ hw := air hi ξ (ok.times ht) hx (ok.dir _ ht _ hw)

lemma waved (hi : i ≤ station) (ξ) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    (hx : x ∈ house) (hw : x' - x ∈ Geo.box (d₁ i t) (PolarPhase.pr 433)⁻¹) :
    ‖bar₂ (d₁ i t) (Ghost.path i ξ x' t) -
      bar₂ (d₁ i t) (Ghost.path i ξ x t)‖ ≤ (PolarPhase.pr 364.1)⁻¹ :=
  (sway (pose_reg (stage.move hi ξ).reg (op_floor _) _) ht hx (deep_pos hi t)
    (div_nonneg (reach_pos t).le (Real.exp_pos _).le)
    hw (by tfast) (slice hi ξ ht).frame (show 0 < PolarPhase.pr 365 by tfast) (by tfast)).trans
    (by tfast)

theorem paid : Invoices where
  path hi ok ξ _ hx := receipt hi ok ξ hx
  near hi ξ t ht x hx x' _ hw := by
    apply neighbors (deep hi t)
    rw [bar₂_sub]
    exact (waved hi ξ ht hx hw).trans (by tfast)
  spinNear ξ x hx x' hx' hw := by
    have ht := at_late le_rfl late_one
    have b : x - x' ∈ Geo.box (d₁ station 1) (PolarPhase.pr 433)⁻¹ := by
      rw [late_depth le_rfl late_one]
      exact ⟨hw.trans (by tfast), (norm_le_pi_norm _ _).trans (hw.trans (by tfast))⟩
    apply spin_gap ht ξ ξ hx hx'
    rw [bar₂_sub]
    exact waved le_rfl ξ ht hx' b
  yawPath hi ok x hx θ := receipt hi ok (θ - pose x) hx
  yawNear t ht x hx x' hx' θ θ' hw := by
    apply neighbors (deep le_rfl t)
    have h := (priced.variation t ht x hx x' hx' θ θ' hw).1
    rw [bar₂_sub, norm_sub_rev, ← bar₂_sub]
    exact h.trans (by tfast)

end

end Play
end PressureFeedback.Geo.Fees

public section

namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Cadence Ports PressureFeedback ReferenceMotion
open HarmonicTransfer BufferedCylinder
theorem ghost
    [RebootTheory] :
    WStep (FarApart GridOK Routes Calendar Depth₁ Dates Days YardLaws
        Appointment LaunchLabels.AddressOK WindingPlacement.Ready₁
        Plate.OnScreen Plate.Room Plate.Charges Plate.Clear Repinning.Weather
        Playbill.Theatre Playbill.Semiplay Playbill.Opened)
      (Ghost.Premium : Ghost.Invoices) := by
  filter_upwards
  intros
  exact ⟨Fees.Play.premium, Fees.Play.paid⟩

end PressureFeedback.Geo

end

end

end OAI.MathematicalPhysics.NavierStokes
