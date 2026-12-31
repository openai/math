module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Stamp.Timing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Carve
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Rooms
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Preparing and checking the beacons

Paper III §§RP, RQ.
Proof of Lamp prices and mesh costs; the rates are essentially those of
the fast and slow songs, with normalization by an old axis length.
Afterward we check length calibration throughout exposure, for P and Q.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

open ApertureScript

namespace Kindle

open Material Orr

variable [Scale] [p : Params] [FarApart] [Farm]

/-! ## Beacons -/

theorem bright_of_station {r χ} (h : Beacon.Station r χ) : Bright χ where
  region := by
    have : bright χ = χ ⁻¹' {v | Fringe 1 0.25 v} :=
      Set.ext fun _ => Fringe.rev.symm
    rw [this]
    exact (Fringe.openRep_right zero_lt_one _).preimage h.reg.ni
  stable {x y} hx hy := by
    have k : ‖χ y - χ x‖ < 1 := by
      apply lt_of_le_of_lt (h.reg.lip_of_cjet isOpen_univ (fun _ _ => trivial)
        (show 0 < Beacon.patchCost⁻¹ by tfast) (fun _ _ => h.jets _))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy (by tfast)) (by tfast)
    exact Fringe.rev.mp ((Fringe.rev.mpr hx).trans (Fringe.ball' k))
  nz {x} hx e := by rcases hx with hx | hx <;> rw [e] at hx <;> norm_num at hx

theorem land {r χ} {a b t : ℝ} (h : Beacon.Station r χ)
    (hr : fixed t = r) (ha : a < t) (hb : t ≤ b) :
    bright χ ⊆ yard b \ yard a := by
  subst r
  intro x hx
  have hd : ‖Farm.garden.mark x - fixed t‖ < 1 :=
    (h.collar ((bright_of_station h).nz hx)).2.trans_lt (by tfast)
  exact yard_diff ha hb hd

section

omit [Farm]

/-! ## Slope meshes -/

section
omit [Params] [FarApart]

theorem grid {v s α : 𝓡} {J d : ℝ}
    (hv : 1 ≤ v) (hJ : ‖v‖ = J) (hs : 0 < s) (hd : ‖s‖ = d)
    (h : ‖α‖ * (J * d) < 1) : GridCost ⟨cceil v, s, none⟩ α J d := by
  subst J d
  have rounded := norm_cceil_eq (zero_le_one.trans hv) (by
    simpa using norm_mono zero_le_one hv)
  have bound (j : 𝓡) (hj : j ∈ irange (-cceil v) (cceil v)) : ‖j * s‖ ≤ ‖v‖ * ‖s‖ := by
    rw [norm_mul, ← rounded]
    exact mul_le_mul_of_nonneg_right (norm_le_of_abs_le (abs_le.mpr hj.2)) (norm_nonneg _)
  exact ⟨hv.trans (le_cceil v), cceil_mem _, rounded, hs, rfl, bound, fun j hj =>
    (norm_mul ..).trans_lt ((mul_le_mul_of_nonneg_left (bound j hj) (norm_nonneg α)).trans_lt h)⟩

end

theorem gridP : GridCost meshP PolarPhase.P.α (piScale 2.24) (piScale (-0.02)) := by
  refine grid (by tfast) (by tfast) PolarPhase.P.Δ_pos PolarPhase.P.norm_Δ ?_
  rw [norm_alpha]; tfast

theorem gridQ : GridCost meshQ ShearAmplifier.α (ki 0.85) (ki (-0.02)) :=
  grid (by tfast) (by tfast) (by tfast) (by tfast) (by tfast)

end

/-! ## Rate menus -/

omit [FarApart] in
theorem slow {l : 𝓡} {c : ℝ} (h : 1 ≤ ‖l‖) (hc : ‖l‖ ≤ c) :
    Menu (slowBeats l).last (fun a _ => (slowBeats l).rate a) c where
  last := slow_last l
  ni := (ni_slowBeats l).comp NearlyInternalOn.id.fst (fun _ h => h.1)
  reg _ _ := .const _
  fees a ha _ _ := by
    have hh : ‖(slowBeats l).rate a‖ ∈ Icc 1 c :=
      (norm_slowBeats ha).symm ▸ (show ‖l‖ ∈ _ from ⟨h, hc⟩)
    exact ⟨hh, (JetBound.const _).mono hh.2,
      (JetBound.const _).mono ((norm_inv _).trans_le (inv_le_one_of_one_le₀ hh.1))⟩

theorem fast {f : AsymptoticVector3 → 𝓡} (h : LampCost f) {l : 𝓡} {c : ℝ}
    (hl : price 300 ≤ ‖l‖) (hc : ‖l‖ * price 300 ≤ c) :
    Menu 2 (fun a x => (fastBeats (l / f x) lag).rate a) c := by
  let v := (fastBeats l lag).rate
  have hv (a) : ‖v a‖ = ‖l‖ := norm_fastBeats l slowing a
  have eq : (fun a x => (fastBeats (l / f x) lag).rate a) =
      (fun a x => v a * (f x)⁻¹) := by
    funext a x
    simp only [v, fastBeats, div_eq_mul_inv, mul_assoc]
  have hr := h.reg.inv (fun _ hx => (h.pos _ hx).ne')
  rw [eq]
  refine ⟨⟨by norm_num, natCast_mem cInt 2, by tfast⟩, ?_,
    fun _ _ => (RegularOn.const _).mul hr, fun a _ x hx => ?_⟩
  · exact ((ni_fastBeats l lag).comp NearlyInternalOn.id.fst (fun _ h => h.1)).mul
      (hr.ni.comp NearlyInternalOn.id.snd (fun _ h => h.2))
  obtain ⟨j, k⟩ := h.fees x hx
  have b := ((JetBound.const (v a)).mul k).mono ((hv a).symm ▸ hc)
  refine ⟨⟨?_, b.norm⟩, b, ?_⟩
  · rw [norm_mul, norm_inv, hv, ← div_eq_mul_inv]
    exact one_le_div (norm_pos_iff.mpr (h.pos x hx).ne') |>.mpr (j.norm.trans hl)
  · simp only [mul_inv, inv_inv]
    refine ((JetBound.const _).mul j).mono ?_
    rw [norm_inv, hv, ← div_eq_inv_mul]
    exact (div_le_one (lt_of_lt_of_le (by tfast) hl)).mpr hl

theorem ord_menu (i) {c : ℝ} (hc : speeds 1.075 ≤ c) :
    Menu (topQ (ord i)) (rateQ (ord i)) c := by
  unfold rateQ
  simp only [ord, topQ, both, Fin.addCases_left]
  exact slow (by tfast) (le_trans (by tfast) hc)

theorem cyan_menu (i) (h : LampCost (bulbQ (cyan i))) :
    Menu (topQ (cyan i)) (rateQ (cyan i)) (speeds 1.091) := by
  unfold rateQ
  simp only [cyan, topQ, both, Fin.addCases_right]
  exact fast h (by tfast) (by tfast)

/-! ## Rulers and beacon calibration -/

open ReferenceMotion

wvariable Plate.Signals FinalInsertion.StationLaw

theorem light (i) : LampCost (bulbQ i) where
  reg := (Plate.Signals.reg (q_garb i).valid.d_ne).mono yard8_band
  pos x hx := (Plate.Signals.priced (norm_axis i) (by norm_num) x hx).1
  fees x hx := by
    obtain ⟨_, j, k⟩ := Plate.Signals.priced (norm_axis i) (by norm_num) x hx
    have hb : broad ⊆ Moments.steps lightToll⁻¹ := fun x hx =>
      le_trans (show ‖x‖ ≤ (LeadingFrame.price 300)⁻¹ from hx) (by tfast)
    exact ⟨(j.mono_set hb).mono (by tfast), (k.mono_set hb).mono (by tfast)⟩

/-! ## Assembly -/

theorem lamp [Badge] [Badged] : Lamp where
  gloss := bright_of_station
  landI := land (t := 6.22) Badged.stationP
    (by norm_num [fixed_div, fixed_ofNat]) (by norm_num) (by norm_num)
  cyan := land (t := 6.43) Badged.stationQ
    (by norm_num [fixed_div, fixed_ofNat]) (by norm_num) (by norm_num)
  bulbQ := light
  menuI i := by
    have h : LampCost (fun _ => bulbI) :=
      ⟨.const _, fun _ _ => by tfast, fun _ _ =>
        ⟨(JetBound.const _).mono (by tfast), (JetBound.const _).mono (by tfast)⟩⟩
    exact fast h (by tfast) (by tfast)
  menuO _ := slow (by tfast) (by tfast)
  menuQ := @Fin.addCases 3 3 (fun i => Menu (topQ i) (rateQ i) (speeds 1.091))
    (fun i => ord_menu i (by tfast)) (fun i => cyan_menu i (light _))
  menuOrd i := ord_menu i (by tfast)
  gridP := gridP
  gridQ := gridQ
  epsP := ⟨by tfast, by tfast⟩
  epsQ := ⟨by tfast, by tfast⟩

end Kindle
end

/-!
## Lengths through exposure

For the normalization of beacon strengths when checking
the shear criterion after a leading stroke.

* Reference: accuracy on the beacon through exposure (A19).
* EP, RP: axis at index 0 of the polar family, length already
  used in A19. At RP we need the persistence at beacons outside
  the Ghost activity yard, on the Ghost motion going into P.
* K: new axes, also normalized **on A19**, before any oscillations.
  Need persistence across the entire clearance procedure, again on
  a beacon outside the activity. The axis is horizontal, which is
  crucial on comparing across re-chartings.
-/

section
open MovingDomain ApertureScript Stamp PortEnvironment Cadence

variable [Scale] [p : Params]

/-- Physical length of the d-axis. -/
def length (f : GramTriple) (F : AsymptoticMatrix3) := (f.push F).D

/-- Calibration of a seat through exposure. -/
def Glow (s : Orr.Seat) (len : 𝓡) : Prop :=
  ∀ t ∈ Ports.exposure, ‖(s.shape t).D / len - 1‖ < 1

/-- Exposure length calibration, with a bonus d-axis length bound
for the Duo run (needed on some deeper windows). -/
class MeasureP [Material.Farm] [Badge] [BufferedCylinder.Day] [BufferedCylinder.Hall]
    [CoupledStages.Calendar] [RP.Calendar] : Prop where
  e : ∀ x ∈ landI, Glow (seatI (CoupledStages.desk .duo) x) bulbI
  price : ∀ x ∈ landI, ∀ t ∈ (CoupledStages.desk .duo).U,
    ‖((seatI (CoupledStages.desk .duo) x).shape t).D‖ ≤ price 296 / d₁ nodeN t
  p : ∀ x ∈ landI, Glow (seatI RP.desk x) bulbI

/-- Exposure length calibration, K. -/
class MeasureQ [Material.Farm] [Badge] [BufferedCylinder.Day] [Act] [LaunchLabels.Address]
    [FinalInsertion.InsertionBounds] : Prop where
  q (i) : ∀ x ∈ landQ (cyan i), Glow (seatQ (cyan i) x) (bulbQ (cyan i) x)

namespace Glow

omit p in
lemma transfer {b a l : 𝓡} (h : ‖a / l - 1‖ < 1) (e : ‖b - a‖ * ‖l⁻¹‖ < 1) :
    ‖b / l - 1‖ < 1 := by
  refine um_trans_lt ?_ h
  rwa [← sub_div, div_eq_mul_inv, norm_mul]

open ReferenceMotion (Plate Days)

lemma string (x : AsymptoticVector3) (P : ReferenceMotion.Playhead) (t : 𝓡) :
    length (frameI x) (P.F (t,x)) = P.D (t,x) := by
  rw [length, GramTriple.D, GramTriple.push_d, Carve.axis_I]
  rfl

variable [FarApart]

/-- Any comparison to the reference through just horizontal columns. -/
lemma horizontal {F G : AsymptoticMatrix3} {l : 𝓡} {f : GramTriple} {b}
    (h : Tilt f b (price 300))
    (he : ‖length f F / l - 1‖ < 1)
    (hl : ‖l⁻¹‖ ≤ price 300)
    (hd : ∀ i, i ≠ 2 → ‖(G - F) *ᵥ asymptoticUnitVec i‖ ≤ (price 302)⁻¹) :
    ‖length f G / l - 1‖ < 1 := by
  apply transfer he
  have e := Bound.horizontal hd h.d ((norm_snd_le f).trans h.size)
  rw [Matrix.sub_mulVec] at e
  exact (Bound.prod ((norm_clen_sub_le ..).trans e) hl).trans_lt (by tfast)

/-- The late ferrules give more. -/
lemma via {Y i t x} [Plate] (h : Geo.Ferrule i Y t x)
    (j) : ‖(MovingDomain.frame Y (t,x) - (Plate.play 0).F
      (t,x)) *ᵥ asymptoticUnitVec j‖ ≤ (price 302)⁻¹ := by
  have b := (norm_fst_le _).trans h.pose.norm
  refine (norm_mulVec_le ..).trans ?_
  rw [norm_asymptoticUnitVec, mul_one]
  exact b.trans (by tfast)

/-! ### P -/

section
omit [FarApart]

wvariable Lamp

lemma shore {x} (hx : x ∈ landI) : x ∈ yard 8 \ yard 6.05 :=
  have h := Lamp.landI hx
  ⟨yard_mono (by norm_num) h.1, fun e => h.2 (yard_mono (by norm_num) e)⟩

end

wvariable Lamp Plate.Signals Badged

omit [FarApart] in
lemma referenceI {x t i} (hi : i ≤ t1.m) (ht : t ∈ Ports.exposure) (hx : x ∈ landI) :
    ‖length (frameI x) ((Plate.play i).F (t,x)) / bulbI - 1‖ < 1 := by
  have st := Badged.stationP
  rw [string]
  exact (Plate.Signals.ratio st hi t ht x
    ((Lamp.gloss st).nz hx)).1.trans_lt (by tfast)

section

wvariable GridOK Plate.Charges CoupledStages.Assigned
  RP.Assigned Geo.Ghost.Premium CoupledStages.HasStageBounds
variable [PolarPhase.Kit]

lemma measureP : MeasureP := by
  have hi := GridOK.n.lt.le
  constructor
  · intro x hx t ht
    rw [CoupledStages.Assigned.assignment]
    exact referenceI hi ht hx
  · intro x hx t
    rw [CoupledStages.Assigned.assignment]
    intro ht
    change ‖length _ ((Plate.play nodeN).F (t,x))‖ ≤ _
    rw [string]
    exact (Plate.Charges.length hi (by norm_num) t ht x (shore hx).1).length.1.norm
  · intro x hx t ht
    rw [RP.Assigned.assignment]
    have ferr := Geo.Ghost.Premium.ferrule GridOK.star_n.le 0 t ht x (shore hx)
    have lot := Carve.epRoom.polar _ (CoupledStages.HasStageBounds.W.symm ▸ (shore hx).1)
    exact horizontal lot.focus.toTilt (referenceI (Nat.zero_le _) ht hx)
      (by tfast) (fun j _ => via ferr j)

end

/-! ### K -/

wvariable FinalInsertion.StationLaw

lemma referenceQ {x t} (i) (ht : t ∈ Ports.exposure) (hx : x ∈ bright chiQ) :
    ‖length (frameQ i) ((Plate.play 0).F (t,x)) / bulbQ i x - 1‖ < 1 := by
  have st := Badged.stationQ
  have glow := Plate.Signals.ratio st (Nat.zero_le _) t ht x
    ((Lamp.gloss st).nz hx)
  exact (glow.2 (frameQ i).d (q_garb i).valid.d_ne).trans_lt (by tfast)

wvariable Plate.Static TimeStamps Depth₁ Atlas.Poster Atlas.Publish Geo.Final.Premium

lemma measureQ : MeasureQ := by
  constructor
  intro i x hx t ht
  rw [landQ, both_cyan] at hx
  obtain ⟨hs, hχ⟩ := hx
  have band : x ∈ yard 8 := yard_mono (by norm_num) hs.1
  have quiet : x ∉ yard 6.28 := fun h => (Lamp.cyan hχ).2 (yard_mono (by norm_num) h)
  change ‖length _ (MovingDomain.frame FinalInsertion.InsertionBounds.base.Y (t,x)) / _ - 1‖ < 1
  rw [Atlas.Publish.y]
  have late : Atlas.Evening t := by
    refine ⟨Plate.Static.on_air ht, ?_⟩
    rw [ReferenceMotion.shallow (Nat.zero_le _) (Plate.Static.exposed le_rfl ht).2]; tfast
  have h : (t,x) ∈ Launch.K.domain := by
    rw [Launch.domain, ite_eq_left rfl]
    exact ⟨((TimeStamps.k (c := cargoP 0)).exposed ht).1, band,
      .inr (WindingPlacement.core_active (FinalInsertion.StationLaw.inner _ hs.2))⟩
  have stamp := Atlas.Poster.compare late h
  refine horizontal (((q_garb _).more (by tfast)).toTilt) (referenceQ _ ht hχ)
    (((Lamp.bulbQ _).fees x band).2.norm) ?_
  intro j hj
  have ferr : Geo.Ferrule 354 Atlas.old t x :=
    Geo.Final.Premium.ferrule (Nat.zero_le _) (PolarPhase.pAngles 0) t ht x ⟨band, quiet⟩
  rw [← sub_add_sub_cancel _ (MovingDomain.frame Atlas.old (t,x)), Matrix.add_mulVec]
  have test := stamp.axes (asymptoticUnitVec j)
    (by simp [asymptoticUnitVec, Ne.symm hj]) (norm_asymptoticUnitVec j).le
  exact um_add (test.norm.trans (by tfast)) (via ferr j)

end Glow

wvariable TimeStamps

lemma Glow.calendar {s l} (h : Glow s l) : Almanac.Calibrated s l :=
  fun _ ht => h _ (TimeStamps.watched ht)

end
end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
