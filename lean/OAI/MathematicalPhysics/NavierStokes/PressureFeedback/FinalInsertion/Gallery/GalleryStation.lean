module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Charged
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Exposure
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Views
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Wander
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.AlgebraForRankOneShears
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set Cadence
open Real (exp)
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 20000

open Nominal
open VR (bill scope)

namespace Prism

open MovingDomain
-- Shared instance lists for the proofs of each group of claims.

/-!
## Meter at station

The forecast strain price uses dipped depth and relative frame;
read back the actual pose via Sketch. Price the station movement
per seat and the claims of Clear not involving drift. Also read the
real-site shear forecast on slits.
-/

section

variable [Scale] [p : Params]

/-! ### Depth -/

section
wvariable HarmonicTransfer.FarApart GridOK Calendar Routes
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂ Atlas.DipOrder

abbrev base := d₂ true nodeV
abbrev dipped := d₂ false nodeV

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder] in
lemma depth (t) : base t ∈ Icc 1 (bill 811.1) :=
  ⟨Atlas.one_depth Atlas.nodeV_le t,
    (Atlas.depth_max Atlas.nodeV_le t).trans (Atlas.vega_hi.trans (by tfast))⟩

abbrev early := Leader.turn + 3 * cpowN (-p.S 208)

omit [HarmonicTransfer.BufferedCylinder.Dates] in
lemma deep {t} (ht : t ≤ early) :
    exp (4 * p.B 700) ≤ dipped t := by
  refine Leader.Forecast.deep ht ?_
  rw [early, add_sub_cancel_left, norm_mul]
  trop []

end

/-! ### Meter frame -/

omit p in
lemma strain_mul {p : DifferentialLayer.Defo 𝓡} (d : p.1.det = 1) :
    Leader.strain p * p.1 = p.2 := by
  exact Matrix.nonsing_inv_mul_cancel_right _ _ (by simp [d])

wvariable HarmonicTransfer.FarApart
wvariable VorticityClearance.Across Atlas.Premium Footage
  Leader.Charged Relay.Helm.Compared Location Zoned

abbrev room := scope span arena
abbrev spot (x : Pt) := (x.1, x.2.1)

abbrev wet (x : Pt) := Geo.reel (picture.station x.2.2) (spot x)
abbrev dry (x : Pt) := Geo.reel VorticityClearance.Rough.y (spot x)

open scoped Classical in
/-- Forecast frame throughout (relative); only need to query hands on angle. -/
def hand (x : Pt) : DifferentialLayer.Defo 𝓡 :=
  if x.2.1 ∈ angle then Leader.finale (photo x) else ((dry x).1, 0)

abbrev rate (x : Pt) := Leader.strain (dry x)

variable {x : Pt} (hx : x ∈ room)
include hx

omit [HarmonicTransfer.FarApart] [VorticityPreparation.LaunchDepth.Cabinet]
  [LaunchLabels.Address] [Repinning.Base] [VorticityClearance.Cleared] [VorticityClearance.Rough]
  [VorticityClearance.Across] [WindingPlacement.Interlude] [ReferenceMotion.Plate] [Atlas.Charts]
  [Atlas.Premium] [Room] [Stage] [Gates] [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] [Marker] [Radio] [Writer]
  [Chosen] [Curtain] [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] in
lemma spot_in : spot x ∈ Atlas.full nodeV := ⟨hx.1, hx.2.1⟩

omit [HarmonicTransfer.FarApart] [VorticityPreparation.LaunchDepth.Cabinet]
  [LaunchLabels.Address] [Repinning.Base] [VorticityClearance.Cleared] [VorticityClearance.Across]
  [WindingPlacement.Interlude] [ReferenceMotion.Plate] [Atlas.Charts] [Atlas.Premium] [Gates]
  [Handoff] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Marker] [Curtain] [Leader.Charged] [Location] [Zoned] in
lemma close : ‖picture.station x.2.2 (spot x) -
    VorticityClearance.Rough.y (spot x)‖ ≤ exp (-p.B 824) :=
  (Relay.Helm.Compared.sketch.near _ _ (spot_in hx)).1

omit [HarmonicTransfer.FarApart] [VorticityClearance.Cleared] [VorticityClearance.Rough]
  [VorticityClearance.Across] [WindingPlacement.Interlude] [Atlas.Charts] [Atlas.Premium] [Marker]
  [Radio] [Writer] [Chosen] [Curtain] [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] in
lemma wet_det : (wet x).1.det = 1 :=
  (Footage.shows.run _).euler.move.vol _ (spot_in hx)

omit [HarmonicTransfer.FarApart] [WindingPlacement.Interlude] [ReferenceMotion.Plate] [Atlas.Charts]
  [Atlas.Premium] [Room] [Stage] [Gates] [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] [Marker] [Radio] [Writer]
  [Chosen] [Curtain] [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] in
lemma dry_det : (dry x).1.det = 1 :=
  VorticityClearance.Across.run.euler.move.vol _ (spot_in hx)

omit [HarmonicTransfer.FarApart] [VorticityPreparation.LaunchDepth.Cabinet]
  [Repinning.Base] [VorticityClearance.Across] [Room] [Stage] [Gates] [Handoff]
  [Nominal] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Marker] [Radio] [Writer] [Chosen] [Curtain]
  [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] in
lemma size : Atlas.Size (dry x).1 (base x.1) :=
  Atlas.Premium.rough.glass.size _ (spot_in hx)

omit [HarmonicTransfer.FarApart] [VorticityPreparation.LaunchDepth.Cabinet]
  [Repinning.Base] [VorticityClearance.Across] [Room] [Stage] [Gates] [Handoff]
  [Nominal] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Marker] [Radio] [Writer] [Chosen] [Curtain]
  [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] in
lemma low : ‖rate x‖ ≤ bill 356 :=
  ((Atlas.Premium.rough.dawn.through _ hx.1).grad _ (spot_in hx)).norm

omit [HarmonicTransfer.FarApart] [ReferenceMotion.Plate] [Atlas.Charts] [Atlas.Premium] [Gates]
  [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Relay.Helm.Compared] [Location] [Zoned] in
lemma hand_det : (hand x).1.det = 1 := by
  unfold hand
  split
  · exact Leader.Charged.vol _ ‹_› _ _ hx.1
  · exact dry_det hx

omit [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across] [Gates]
  [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Relay.Helm.Compared] [Location] [Zoned] in
lemma hand_size : ‖(hand x).1‖ ≤ bill 811.8 := by
  unfold hand
  split
  · exact Leader.Charged.coarse _ ‹_› _ _ hx.1
  · exact (size hx).coarse.trans (by tfast)

omit [HarmonicTransfer.FarApart] [ReferenceMotion.Plate] [Atlas.Charts]
  [Atlas.Premium] [Gates] [Handoff] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] in
lemma readout :
    ‖wet x - released (spot x) (hand x)‖ ≤ exp (-p.B 817) := by
  have k : Sketch Leader.finale := Relay.Helm.Compared.sketch
  have e : picture.frame (photo x) = wet x :=
    congrArg (fun β => Geo.reel (picture.station β) (spot x))
      (add_sub_cancel_left (Stage.reed.phase x.2.1) x.2.2)
  rw [← e]
  by_cases h : x.2.1 ∈ Room.world.W
  · have f : hand x = Leader.finale (photo x) := by
      unfold hand
      split
      · rfl
      · exact (Leader.Charged.blank _ ⟨h, ‹_›⟩ _ _ hx.1).symm
    have u : x.1 ∈ Room.world.U := Location.U.symm ▸ hx.1
    rw [f]
    exact k.on _ ⟨u, h, trivial⟩
  have a : x.2.1 ∉ angle := fun m => h (Leader.Forecast.angle_in m)
  have q : released (spot x) (hand x) = dry x := by
    rw [hand, ite_eq_right a]
    refine Prod.ext rfl ?_
    exact (zero_add (rate x * (dry x).1)).trans (strain_mul (dry_det hx))
  rw [q]
  exact k.off _ (photo_mem hx) h

omit [HarmonicTransfer.FarApart] [ReferenceMotion.Plate] [Atlas.Charts]
  [Atlas.Premium] [Gates] [Handoff] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] in
lemma sharp : ‖(wet x).1 - (hand x).1‖ ≤ exp (-p.B 817) :=
  (norm_fst_le ..).trans (readout hx)

omit [Gates] [Handoff] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] in
lemma wet_size : ‖(wet x).1‖ ≤ bill 811.8 := by trop [sharp hx, hand_size hx]

abbrev releasedRate (x : Pt) := Leader.strain (hand x) + rate x

wvariable GridOK Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂ Atlas.DipOrder

omit [HarmonicTransfer.FarApart] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
  [VorticityClearance.Cleared] [VorticityClearance.Across] [ReferenceMotion.Plate]
  [Atlas.Charts] [Atlas.Premium] [Gates] [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] [Relay.Helm.Compared] [Location]
  [Zoned] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder] in
lemma hand_price :
    ‖Leader.strain (hand x)‖ ≤ Leader.strainFee x.1 := by
  unfold hand
  split
  · exact Leader.Charged.price _ ‹_› _ _ hx.1
  · simp only [Leader.strain, zero_mul, norm_zero]
    trop [Atlas.one_dipped Atlas.nodeV_le x.1]

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder]
  [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across] [Gates]
  [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Relay.Helm.Compared] [Location] [Zoned] in
lemma release : ‖releasedRate x‖ ≤ exp (1.099 * p.B 700) := by
  unfold releasedRate
  trop [low hx, hand_price hx, Atlas.one_dipped Atlas.nodeV_le x.1]

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder] in
lemma near_rate :
    ‖Leader.strain (wet x) - releasedRate x‖ ≤ exp (-p.B 816) := by
  have a : ‖(wet x).2 - releasedRate x * (hand x).1‖ ≤ exp (-p.B 817) := by
    rw [releasedRate, add_mul, strain_mul (hand_det hx)]
    exact (norm_snd_le ..).trans (readout hx)
  refine (Light.transfer _ _ (wet x).1 (hand x).1 (by simp [wet_det hx])).trans ?_
  rw [strain_mul (wet_det hx)]
  trop [a, sharp hx, release hx, Geo.inv_sq_le (wet_det hx) (wet_size hx)]

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder] in
lemma speed :
    ‖Leader.strain (wet x)‖ ≤ exp (1.099 * p.B 700) := by
  trop [near_rate hx, release hx]

omit [HarmonicTransfer.BufferedCylinder.Dates] in
lemma curl (h : x.1 ≤ early) :
    ‖axial (Leader.strain (wet x))‖ ≤ HarmonicTransfer.Guard.micro 310 := by
  have a : ‖axial (rate x)‖ ≤ HarmonicTransfer.Guard.micro 310 :=
    (Atlas.Premium.rough.legacy.vortex _ (spot_in hx)).trans
      (show bill 355 / base x.1 ≤ _ by trop [deep h, Depth₂.base_dist nodeV x.1])
  have b : ‖Leader.strain (wet x) - rate x‖ ≤ HarmonicTransfer.Guard.micro 310 := by
    refine um_trans ((near_rate hx).trans (by tfast)) ?_
    have e : releasedRate x - rate x = Leader.strain (hand x) := add_sub_cancel_right ..
    rw [e]
    trop [hand_price hx, deep h]
  exact um_stay a ((Light.axial_diff ..).trans b)

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder] in
lemma off_model :
    ‖Leader.strain (wet x) - Leader.strain (hand x)‖ ≤ bill 356 := by
  refine um_trans ((near_rate hx).trans (by tfast)) ?_
  have e : releasedRate x - Leader.strain (hand x) = rate x := add_sub_cancel_left ..
  rw [e]
  exact low hx

omit hx

omit [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder] in
/-- On a selected slit, normalized station strain approximates a single shear. -/
lemma slit (β : Ang) {I C} (h : Leader.Slit I C)
    (y : AsymptoticVector3) (hy : y ∈ arena) :
    ∃ M, RankOneShear.Shear M ∧ ∀ t ∈ I ∩ Leader.WL,
      ‖C • Leader.strain (wet (t, y, β)) - M‖ ≤ HarmonicTransfer.Guard.micro 630 := by
  obtain ⟨M, m, f⟩ : ∃ M, RankOneShear.Shear M ∧ ∀ t ∈ I ∩ Leader.WL,
      ‖C • Leader.strain (hand (t, y, β)) - M‖ ≤ (bill 630)⁻¹ := by
    by_cases a : y ∈ angle
    · simp_rw [hand, ite_eq_left a]
      exact Leader.Charged.slit _ a (Stage.reed.phase y + β) I C h
    · refine ⟨0, .zero, fun _ _ => ?_⟩
      rw [hand, ite_eq_right a]
      simp [Leader.strain, (Real.exp_pos _).le, bill]
  refine ⟨M, m, fun t ht => ?_⟩
  have r : (t, y, β) ∈ room := ⟨Leader.Forecast.late_window ht.2, hy, trivial⟩
  refine um_trans ?_ ((f t ht).trans (by tfast))
  rw [← smul_sub]
  exact (norm_smul_le_of_le h.small (off_model r)).trans (by tfast)

abbrev panorama (g : Pt → AsymptoticVector3) := take picture.Y g

include hx

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder] in
lemma rate_card (g) : Rate (panorama g) x (base x.1) where
  speed := (speed hx).trans (by tfast)
  Y := ((Footage.shows.run _).size _ (spot_in hx)).trans (by tfast)
  dot := by
    change ‖MovingDomain.dot (picture.station x.2.2) (spot x)‖ ≤ _
    have b := ((Atlas.Premium.rough.dawn.through _ hx.1).velocity _ (spot_in hx)).norm
    change ‖MovingDomain.dot VorticityClearance.Rough.y (spot x)‖ ≤ _ at b
    trop [b, (Relay.Helm.Compared.sketch.near x.2.2 _ (spot_in hx)).2]
  angle β := by
    have k : (x.1, x.2.1, β) ∈ room := ⟨hx.1, hx.2.1, trivial⟩
    have d := depth x.1
    refine (um_trans' (close k) (close (x := x) hx)).trans ?_
    trop [d.1, d.2]
  tag := by
    have d := depth x.1
    refine ⟨d.1, wet_det hx, ?_⟩
    exact (norm_matMul_le_of_le (wet_size hx) (Geo.norm_scale_le d.1)).trans (by trop [d.1, d.2])

end

/-!
## Glass at station

Throughout, position fees via dry glass. Away from angle, drift and
shear test via glass as well: hand is dry frame and sharp alignment
preserves movement. Relative test on angle will use this same
transfer from hand, commuting the alignment with multiplication
on the right.
-/

section

variable [Scale]

/-! ### Alignment -/

open ShearAmplifier.Sharp (Firm)

/-- Transport relative movement through an alignment, allowing common postfactors. -/
lemma relay {F G F' G' U U' : AsymptoticMatrix3} {r : ℝ}
    (a : Firm F G r) (b : Firm F' G' r) (d : IsUnit U.det)
    (h : ‖(F' * U' - F * U) * (F * U)⁻¹‖ ≤ r) :
    ‖(G' * U' - G * U) * (G * U)⁻¹‖ ≤ r := by
  have m {A B : AsymptoticMatrix3} (i : ‖A - 1‖ ≤ r) (j : ‖B - 1‖ ≤ r) :
      ‖A * B - 1‖ ≤ r := by
    refine um_trans ?_ j
    rw [← sub_one_mul]
    exact (norm_matMul_le ..).trans (by trop [i, j, a.small])
  -- In ratio form, compose the two changes of frame on
  -- either side of the given movement, cancelling F⁻¹F
  -- and (F')⁻¹ F'.
  rw [sub_mul, Matrix.mul_nonsing_inv _ (by simpa [Matrix.det_mul, a.f] using d)] at h
  rw [sub_mul, Matrix.mul_nonsing_inv _ (by simpa [Matrix.det_mul, a.g] using d)]
  simpa only [Matrix.mul_inv_rev, mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left F _ (by simp [a.f]),
    Matrix.nonsing_inv_mul_cancel_left F' _ (by simp [b.f])] using
    m b.fee (m h a.symm.fee)

/-! ### Station movement -/

variable [p : Params]

wvariable HarmonicTransfer.FarApart GridOK Depth₂
wvariable VorticityClearance.Across Atlas.Premium Footage
  Leader.Charged Relay.Helm.Compared Location Zoned
wvariable Drawn

open VR (FlashMove)
abbrev depthV := R₂ nodeV
abbrev cut := (bill 799.8)⁻¹

omit [GridOK] [Depth₂] [Tracery] [Drawn] in
lemma aligned {x} (hx : x ∈ room) {r} (lo : cut ≤ r) (hi : r ≤ 1) :
    Firm (hand x).1 (wet x).1 r := by
  refine ⟨hand_det hx, wet_det hx, hi, ?_⟩
  rw [← Matrix.mul_nonsing_inv (hand x).1 (by simp [hand_det hx]), ← sub_mul]
  exact (norm_matMul_le_of_le (sharp hx) (Geo.inv_sq_le (hand_det hx) (hand_size hx))).trans
    (le_trans (by tfast) lo)

omit [GridOK] [Depth₂] [Tracery] [Drawn] in
lemma off {x} (hx : x ∈ room) (n : x.2.1 ∉ angle) :
    Firm (dry x).1 (wet x).1 cut := by
  have a := aligned hx le_rfl (by tfast)
  rw [hand, ite_eq_right n] at a
  exact a

section
variable {x v : Pt} (hx : x ∈ room) (m : FlashMove depthV v)
include hx m

omit [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Cleared]
  [VorticityClearance.Rough] [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Charts]
  [Atlas.Premium] [Room] [Stage] [Gates] [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] [Radio] [Writer]
  [Chosen] [Curtain] [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] in
lemma arrives : x + v ∈ room :=
  ⟨by simpa [m.1] using hx.1, Light.flash_in le_rfl hx.2.1 m, trivial⟩

omit hx [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Cleared]
  [VorticityClearance.Rough] [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Charts]
  [Atlas.Premium] [Room] [Stage] [Gates] [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] [Radio] [Writer] [Chosen]
  [Curtain] [Leader.Charged] [Relay.Helm.Compared] [Location] [Tracery] [Drawn] in
lemma in_angle : (x + v).2.1 ∈ angle ↔ x.2.1 ∈ angle := by
  have a : ‖(x + v).2.1 - x.2.1‖ ≤ exp (-p.B 281) := by
    rw [Prod.snd_add, Prod.fst_add, add_sub_cancel_left]
    exact (Light.flash_size le_rfl m).trans (by tfast)
  have b : ‖(x + v).2.1 2 - x.2.1 2‖ ≤ exp (-p.B 810.4) := by
    rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_sub_cancel_left]
    exact m.2.2.trans (by trop [GridOK.v.lo])
  exact ⟨fun h => Zoned.angle.nearby h
    (um_symm a) (um_symm b),
    fun h => Zoned.angle.nearby h a b⟩

omit [Depth₂] [Tracery] [Drawn] [VorticityPreparation.LaunchDepth.Cabinet]
  [Repinning.Base] [VorticityClearance.Across] [Room] [Stage] [Gates] [Handoff]
  [Nominal] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Marker] [Radio] [Writer] [Chosen] [Curtain]
  [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] in
lemma fee : Atlas.Fee VorticityClearance.Rough.y x.1 x.2.1 v.2.1 :=
  Atlas.Premium.rough.glass.fee (spot_in hx)
    ⟨m.2.1.trans (by tfast), m.2.2.trans
      (show _ ≤ (depthV ^ (3.3 : ℝ))⁻¹ by trop [GridOK.v.lo])⟩

omit hx [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK] [WindingPlacement.Interlude]
  [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Repinning.Base] [VorticityClearance.Cleared] [VorticityClearance.Rough]
  [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Charts] [Atlas.Premium]
  [Room] [Stage] [Gates] [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] [Marker] [Radio] [Writer] [Chosen]
  [Curtain] [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] [Tracery] [Drawn] in
lemma travels : spot (x + v) = (x.1, x.2.1 + v.2.1) :=
  Prod.ext (by simp [m.1]) rfl

omit [Room] [Stage] [Gates] [Handoff] [Nominal] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] [Radio] [Writer]
  [Chosen] [Curtain] [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] in
lemma aligned_dry : Firm (dry x).1 (dry (x + v)).1 cut := by
  refine ⟨dry_det hx, dry_det (arrives hx m), by tfast, ?_⟩
  rw [dry, travels m]
  exact (fee hx m).relative.trans (by tfast)

abbrev delta (x v) := ‖VorticityClearance.Rough.y
    (spot (x + v)) - VorticityClearance.Rough.y (spot x)‖

omit hx m [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [Act] [GridOK] [WindingPlacement.Interlude]
  [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Repinning.Base] [VorticityClearance.Cleared]
  [VorticityClearance.Rough] [VorticityClearance.Across] [ReferenceMotion.Plate]
  [Atlas.Charts] [Atlas.Premium] [Room] [Gates] [Handoff] [HarmonicTransfer.Return.Baseline]
  [StableCascade.ReturnCalibration.Coupon] [Surveys] [Footage] [Marker] [Radio] [Writer] [Chosen]
  [Curtain] [Leader.Charged] [Relay.Helm.Compared] [Location] [Zoned] [Tracery] [Drawn] in
lemma seat (x) (g) : (panorama g).Y x = Nominal.picture.station x.2.2 (spot x) := rfl

omit [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Cleared]
  [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Charts] [Atlas.Premium] [Gates]
  [Handoff] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Curtain] [Leader.Charged] [Location] [Zoned] in
lemma shift (g) :
    ‖(panorama g).Y (x + v) - (panorama g).Y x‖ ≤ max (exp (-p.B 824)) (delta x v) := by
  rw [seat, seat]
  exact um_trans' (um_trans (le_max_of_le_left (close (arrives hx m)))
    (le_max_right _ (delta x v))) (le_max_of_le_left (close hx))

omit [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across]
  [Gates] [Handoff] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Curtain] [Leader.Charged] [Location] [Zoned] in
lemma small (g) :
    ‖(panorama g).Y (x + v) - (panorama g).Y x‖ ≤ (bill 705.1)⁻¹ := by
  refine (shift hx m g).trans (max_le (by tfast) ?_)
  rw [delta, travels m]
  exact (fee hx m).displacement.trans (by tfast)

lemma recoil (n : x.2.1 ∉ angle) (g) :
    ‖(panorama g).Y (x + v) - (panorama g).Y x‖ * ‖((panorama g).F x)⁻¹‖ ≤ cut := by
  have a : delta x v * ‖(dry x).1⁻¹‖ ≤ cut := by
    rw [delta, travels m]
    exact (fee hx m).recoil.trans (by tfast)
  have b := Geo.inv_sq_le (dry_det hx) (size hx).coarse
  have c : ‖(wet x).1⁻¹‖ ≤ ‖(dry x).1⁻¹‖ := by
    rw [← Matrix.norm_transpose, ← Matrix.norm_transpose (dry x).1⁻¹]
    exact norm_matrix_le_iff_asymptoticUnitVec.mpr fun j =>
      ((off hx n).co _).trans_le (norm_matrix_le_iff_asymptoticUnitVec.mp le_rfl j)
  exact (mul_le_mul (shift hx m g) c (norm_nonneg _)
    (by trop [])).trans (by trop [a, b])

end

lemma drift {x} (hx : x ∈ room) (n : x.2.1 ∉ angle) (g) :
    Drift (panorama g) x depthV where
  relative {v} m := by
    have h := (off hx n).symm.trans ((aligned_dry hx m).trans
      (off (arrives hx m) (mt (in_angle m).mp n)))
    rw [sub_mul, Matrix.mul_nonsing_inv _ (by change IsUnit (wet x).1.det; simp [h.f])]
    exact h.fee
  step m := small hx m g
  cost m := recoil hx m n g

wvariable Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Depth₁ Atlas.DipOrder

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Atlas.DipOrder] in
lemma discount {x} (hx : x ∈ room) (p : x.2.1 ∉ WindingPlacement.active) (g) :
    Discount (panorama g) x (base x.1) depthV := by
  have n : x.2.1 ∉ angle := fun a => p (Zoned.lanes_active (Zoned.inset a)).2
  have h := off hx n
  have d := (depth x.1).1
  have b : ‖(wet x).1‖ ≤ ‖(dry x).1‖ := norm_matrix_le_iff_asymptoticUnitVec.mpr fun j =>
    (h.column _).trans_le (norm_matrix_le_iff_asymptoticUnitVec.mp le_rfl j)
  refine ⟨Tag.of_cols d (wet_det hx)
    (b.trans ((size hx).strain_width.trans (by trop [d])))
    (fun j u => (h.column _).trans_le (((size hx).horizontal j u).trans (by trop [d]))),
    ?_, drift hx n g⟩
  intro j u
  change ‖(wet x).1 *ᵥ _‖ * ‖VR.axialRow (wet x).1⁻¹‖ ≤ _
  rw [show VR.axialRow _ =
    ((wet x).1⁻¹)ᵀ *ᵥ asymptoticUnitVec 2 by rw [mulVec_asymptoticUnitVec]; rfl,
    h.co, h.column]
  exact (size hx).shear j u

end

/-!
## Taking station color

Through a tapered version of the curtain, read in offsets. On
angle use the phase rule, so the Moves test applies across all
changes. Off angle use blank, even through the changes.
-/

variable [Scale] [p : Params]

wvariable HarmonicTransfer.FarApart GridOK Routes

/-! ### Fade by the gate -/

abbrev peel := t2.gate nodeV
abbrev gap := t2.gate (nodeV + 1) - peel

/-- Fade in the static shift by the first gate. -/
abbrev fade := cramp peel gap

omit [HarmonicTransfer.FarApart] [Routes] in
lemma gap_pos : 0 < gap :=
  sub_pos.mpr (GridOK.timed₂.laws.gate_lt (Nat.lt_succ_self _) GridOK.v.lt)

omit [Routes] in
lemma margin : Cadence.collar ≤ ‖gap‖ := by
  rw [gap, peel, GridOK.timed₂.laws.norm_gate (Nat.lt_succ_self _) GridOK.v.lt,
    GridOK.timed₂.speed, Cadence.collar]
  tfast

omit [Routes] in
lemma clear {t} (h : ‖t - peel‖ < Cadence.collar) : fade t = 0 := by
  rw [← norm_eq_zero, fade, cramp, norm_cstep_eq (y := 0)]
  · simp
  · rw [sub_zero, norm_div]
    trop [h, margin]

omit [HarmonicTransfer.FarApart] [GridOK] [Routes] in
lemma fade_value (t) : fade t ∈ Icc (0 : 𝓡) 1 := ⟨cstep_nonneg _, cstep_le_one _⟩

omit [HarmonicTransfer.FarApart] [GridOK] [Routes] in
lemma cheap (t) : ‖fade t‖ ≤ 1 := col_unit_le (fade_value t)

omit [HarmonicTransfer.FarApart] in
lemma taper {t} (h : t ∈ Leader.slab) : Leader.Taper (fade t) t := by
  rcases le_total t (t2.gate (nodeV + 1)) with e | e
  · refine .inr ⟨?_, fade_value t⟩
    rw [Routes.routes₂.pair GridOK.v.lt]
    exact ⟨h.2, subset_thicken (Real.exp_pos _) e⟩
  · exact .inl (cramp.right gap_pos (by simpa only [gap, add_sub_cancel] using e))

omit [Routes] in
lemma fade_jet {b : ℝ} (h : exp (-b) ≤ Cadence.collar) (x : Pt) (z) :
    JetBound (Leader.dirs b z) (fun x => fade x.1) x 1 :=
  (cramp.jetNorm (h.trans margin)).comp_fst (fun _ hx => hx.1)

/-! ### Signal -/

wvariable Hangs LaunchLabels.Address

/-- Dyed shift in angle convention. -/
def tint (x : Pt) := fade x.1 • Curtain.u x

omit [HarmonicTransfer.FarApart] [GridOK] [Routes] in
lemma blank {x} (hx : x ∈ room) (n : x.2.1 ∉ angle) : tint x = 0 := by
  have h : Curtain.u x = 0 := by
    by_contra k
    have y := Hangs.support _ hx k
    exact n ⟨y.1, .inl y.2⟩
  rw [tint, h, smul_zero]

omit [Routes] in
lemma feed (op : IsOpen room) : Feed span arena (bill 875) tint where
  vertical := ⟨Real.exp_pos _, le_rfl⟩
  op := op
  reg := ((cramp.reg _ _).after RegularOn.id.fst).smul Hangs.shift.reg
  period _ hx i := by
    rw [tint, Hangs.shift.period _ hx i, Prod.fst_add, add_zero]
    rfl
  quiet t ht x hx θ η :=
    (blank ⟨ht, hx.1, trivial⟩ hx.2).trans (blank ⟨ht, hx.1, trivial⟩ hx.2).symm
  jet := by
    obtain ⟨b, A, j⟩ := Hangs.shift.rates
    refine ⟨max b (p.S 210), 1 * A, fun x hx =>
      (fade_jet (Real.exp_le_exp.mpr (neg_le_neg (le_max_right ..))) x _).smul
        ((j x hx).mono_set fun y hy =>
          ⟨hy.1.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left ..))), hy.2⟩)⟩

wvariable Zoned Drawn Nominal

abbrev dyed := panorama tint

omit [Zoned] [Tracery] [Drawn] [HarmonicTransfer.FarApart] [GridOK] [Routes] in
lemma still {x} (hx : x ∈ room) (n : x.2.1 ∉ angle) : dyed.u x = 0 :=
  blank (photo_mem hx) n

omit [HarmonicTransfer.FarApart] [GridOK] [Routes] in
lemma invisible {x} (hx : x ∈ room) (n : x.2.1 ∉ angle) : dyed.H x = 1 := by
  apply h_zero
  filter_upwards [Drawn.patch.isOpen.mem_nhds hx.2.1,
    (margin_closed Zoned.angle).isOpen_compl.mem_nhds n] with y hy k
  exact still ⟨hx.1, hy, trivial⟩ k

omit [HarmonicTransfer.FarApart] [GridOK] [Routes] [HarmonicTransfer.Material.Farm]
  [Marker] [Hangs] [LaunchLabels.Address] [Zoned] [Tracery] [Drawn] in
lemma hue (x) :
    dyed.H x =
      Leader.H Stage.reed Curtain.u (fade x.1) x.1 x.2.1 (photo x).2.2 := by
  let f (y) :=
    Curtain.u (x.1, y, (photo x).2.2 + Stage.reed.phase y - Stage.reed.phase x.2.1)
  have e : (fun y => dyed.u (x.1, y, x.2.2)) = fade x.1 • f := by
    funext y
    change fade x.1 • Curtain.u (x.1, y, Stage.reed.phase y + x.2.2) = _
    rw [Pi.smul_apply, show Stage.reed.phase y + x.2.2 =
      Stage.reed.phase x.2.1 + x.2.2 + Stage.reed.phase y - Stage.reed.phase x.2.1 by abel]
    rfl
  rw [VR.Footage.H, VR.labJac, e]
  congr 1
  exact jacobianWithin_smul_left ..

open Tracery

variable {x : Pt} (hx : x ∈ room)
include hx

omit [LaunchLabels.Address] [Zoned] [Tracery] [Drawn] [HarmonicTransfer.FarApart] in
lemma bounds :
    ‖dyed.H x‖ ≤ bill 814 ∧ ‖(dyed.H x).det - 1‖ ≤ (bill 702)⁻¹ := by
  rw [hue]
  exact Hangs.shift.H_fee hx.2.1 _ _ _ hx.1 (taper hx.1)

omit [LaunchLabels.Address] [Zoned] [Tracery] [Drawn] in
lemma unit : IsUnit (dyed.H x)⁻¹.det := by
  have a : (dyed.H x).det ≠ 0 := norm_pos_iff.mp (by trop [(bounds hx).2])
  simpa

/-! ### Changes on angle -/

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Hall]
  [Encore] [GridOK] [Routes] [Stage] [Curtain] [Hangs] [Zoned] [Nominal] hx in
lemma hood (a : x.2.1 ∈ angle) :
    screen.C x.2.1 < -0.7 ∧ screen.W (x.2.1 2) ≤ 0.4 :=
  let u := Drawn.patch.screen.a ((Drawn.angle a).le.trans (by norm_num))
  ⟨u.1.trans_lt (by norm_num), u.2.trans (by norm_num)⟩

wvariable WindingPlacement.ArcOK Issued LongitudeLaw Depth₂

omit hx [HarmonicTransfer.FarApart] [GridOK] [Routes] [HarmonicTransfer.Material.Farm]
  [Stage] [Marker] [Curtain] [Hangs] [LaunchLabels.Address] [Zoned] [Drawn] [Nominal]
  [WindingPlacement.ArcOK] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw] in
lemma flash {v} (h : VR.Footage.Change screen x.2.1 v) : VR.FlashMove depthV v :=
  as_flash (Depth₂.gear.one_le _) h

section
variable (a : x.2.1 ∈ angle) {v : Pt} (h : VR.Footage.Change screen x.2.1 v)
include a h

omit [Routes] [Curtain] [Hangs] [Nominal] hx in
lemma change : Leader.Change x.2.1 (x + v).2.1 (photo x).2.2 (photo (x + v)).2.2 where
  vert := by simp [h.vert]
  width := by
    rw [Prod.snd_add, Prod.fst_add, add_sub_cancel_left]
    exact Light.flash_size le_rfl (flash h)
  angles i n := by
    have e : (photo (x + v)).2.2 = (v.2.2 + screen.phase x.2.1 v.2.1) + (photo x).2.2 := by
      simp only [photo, watch, id_eq, Prod.snd_add, Prod.fst_add,
        horizontal (Zoned.inset a) v.2.1 h.vert]
      abel
    rw [e, Pi.add_apply, add_sub_cancel_right]
    exact h.angle (hood a).2 i n

omit [Routes] in
lemma pay (m : x + v ∈ room) (i) :
    ‖screen.phase x.2.1 (dyed.u (x + v) - dyed.u x) i‖ ≤ (bill 702 * VR.sticker i)⁻¹ := by
  have p := Hangs.shift.pay hx.2.1 m.2.1 (change a h) x.1 hx.1 i
  have u (z : Pt) (e : z.1 = x.1) :
      dyed.u z = fade x.1 • Curtain.u (x.1, z.2.1, (photo z).2.2) := by rw [← e]; rfl
  rw [VR.Screen.phase, Drawn.freq, ← (lanes_axis (Zoned.inset a)).self_of_nhds,
    u (x + v) (by simp [h.time]), u x rfl, ← smul_sub, map_smul, dotProduct_smul, mul_smul_comm,
    norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cheap _)).trans p
end

wvariable VorticityClearance.Across Atlas.Premium
wvariable Footage Leader.Charged Relay.Helm.Compared Location

abbrev handG (x) := (hand x).1 * (dyed.H x)⁻¹

omit hx [WindingPlacement.ArcOK] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw]
  [WindingPlacement.Interlude] [Depth₂] [Repinning.Base] [VorticityClearance.Cleared]
  [VorticityClearance.Across] [ReferenceMotion.Plate] [Atlas.Charts] [Atlas.Premium] [Gates]
  [Handoff] [HarmonicTransfer.Return.Baseline] [StableCascade.ReturnCalibration.Coupon]
  [Surveys] [Footage] [Leader.Charged] [Relay.Helm.Compared] [Location]
  [HarmonicTransfer.FarApart] [GridOK] [Routes] [Hangs] [Zoned] [Tracery] [Drawn] in
lemma handG_eq (a : x.2.1 ∈ angle) {t} (e : x.1 = t) :
    handG x = (Leader.finale (t, x.2.1, (photo x).2.2)).1 *
      (Leader.H Stage.reed Curtain.u (fade t) t x.2.1 (photo x).2.2)⁻¹ := by
  rw [handG, hand, ite_eq_left a, hue, ← e]
  rfl

lemma relative (a : x.2.1 ∈ angle) {v} (h : VR.Footage.Change screen x.2.1 v) :
    ‖(dyed.G (x + v) - dyed.G x) * (dyed.G x)⁻¹‖ ≤ (bill 702)⁻¹ := by
  have l : cut ≤ (bill 702)⁻¹ := by tfast
  have u : (bill 702)⁻¹ ≤ 1 := by tfast
  have k := (in_angle (flash h)).mpr a
  apply relay (aligned hx l u) (aligned (arrives hx (flash h)) l u) (unit hx)
  change ‖(handG (x + v) - handG x) * (handG x)⁻¹‖ ≤ _
  rw [handG_eq a rfl, handG_eq k (t := x.1) (by simp [h.time])]
  exact Leader.Charged.moves.rel a k (change a h) _ _ hx.1 (taper hx.1)

lemma movement : dyed.Movement screen x := by
  by_cases a : x.2.1 ∈ angle
  · refine {
      live := fun _ => Drawn.angle a
      horiz := ?_
      no_probe := ?_
      u := ?_
      H := (bounds hx).1
      determinant := (bounds hx).2
      pay := fun h _ => pay hx a h (arrives hx (flash h))
      relative := relative hx a
      small := fun h => small hx (flash h) tint
      outer := fun _ h => ((hood a).1.not_ge h).elim
    }
    · change fade x.1 • Curtain.u (photo x) 2 = 0
      rw [Hangs.shift.flat _ (photo_mem hx), smul_zero]
    · intro z
      change fade x.1 • Curtain.u (photo (VR.cycle x z)) = _
      rw [photo_cycle, Hangs.shift.probe _ (photo_mem hx)]
      rfl
    · exact um_smul_left (cheap _) (Hangs.shift.tiny _ (photo_mem hx))
  · refine (drift hx a tint).movement (Depth₂.gear.one_le _) (still hx a)
      (fun _ => still ⟨hx.1, hx.2.1, trivial⟩ a) (invisible hx a) ?_
    intro v h
    have k := arrives hx (flash h)
    have n := mt (in_angle (flash h)).mp a
    exact ⟨still k n, invisible k n⟩

end Prism

/-! ## Readout -/

open NonlinearStack Tracery
open Prism

public theorem clear : WStep (HarmonicTransfer.FarApart GridOK Calendar
    Depth₁ Depth₂ Routes HarmonicTransfer.BufferedCylinder.Dates
    WindingPlacement.ArcOK Master.Law Location Zoned Drawn Issued LongitudeLaw
    Footage Recorded QMandate PortMandate Hangs
    Leader.Charged Atlas.DipOrder VorticityClearance.Across Atlas.Premium Relay.Helm.Compared)
    (Filtered Clear Cage.Sites Candid : Quiescent) := by
  filter_upwards
  intros
  let : Filtered := ⟨watch tint⟩
  let : Cage.Sites := ⟨picture.station 0⟩
  refine ⟨inferInstance, ⟨?_, ?_, ?_, ?_⟩, inferInstance, ⟨rfl⟩,
    ⟨fun _ _ h => slit 0 h⟩⟩
  · have s := Footage.shows
    have y := stationFeed (s.run 0).time.isOpen s.nice (QuietStation.still s)
    exact view GridOK.fv.le le_rfl y (feed y.op)
      (fun t ht β _ h _ k => (s.run β).euler.move.inj t ⟨ht, h⟩ ⟨ht, k⟩)
      Recorded.station (fun _ h => rate_card h tint)
      (fun _ h n => Prism.discount h n tint) (fun _ h => movement h)
  · intro t ht x _ β
    change fade t • Curtain.u (photo (t, x, β)) = _
    rw [Prism.clear ht, zero_smul]
  · exact fun β q h => speed (x := (q.1, q.2, β)) ⟨h.1, h.2, trivial⟩
  · exact fun β q h => Prism.curl (x := (q.1, q.2, β)) ⟨h.1, h.2, trivial⟩

end PressureFeedback.FinalInsertion.Gallery

end

end OAI.MathematicalPhysics.NavierStokes
