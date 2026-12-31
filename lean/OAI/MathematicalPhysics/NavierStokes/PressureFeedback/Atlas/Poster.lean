module

public import OAI.Analysis.AsymptoticField.Offset
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.RideDay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Linger
import Mathlib.LinearAlgebra.Matrix.DotProduct


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField MovingDomain PressureFeedback PortEnvironment Set Ports
open VorticityClearance SupplementaryPaths
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

set_option autoImplicit false
variable [Scale]

variable [p : Params]

open Geo Matrix
variable {t : 𝓡} {x y : AsymptoticVector3}

section
/-!
## The evening proxy
-/

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall

section
wvariable HarmonicTransfer.Material.Farm

lemma frame_inv_jet {Y} (r : MovingDomain.Move rearLot Y) {P b} (ht : t ∈ J) (hx : x ∈ room)
    (h : JetBound P (MovingDomain.frame Y) (t, x) b) :
    JetBound P (fun p => (MovingDomain.frame Y p)⁻¹) (t, x) (b ^ 2) := by
  refine h.adjugate.congr ?_
  filter_upwards [r.nhds (mk_mem_prod ht hx)] with p hp
  rw [inv_def, r.vol _ hp, Ring.inverse_one, one_smul]

lemma normal_reg {Y} (r : MovingDomain.Move rearLot Y) : RegularOn (normal Y) rearLot :=
  r.reg_inv.transpose.mulVec (.const _)

end

namespace Evening
variable (ht : Evening t)
include ht

lemma low : depthProfile t ≤ big 526 := ht.2

abbrev sheet (t : 𝓡) := cone (depthProfile t) (Final.time t) Final.space

wvariable HarmonicTransfer.FarApart Depth₁

lemma wider {w : 𝓡} (hw : ‖w‖ ≤ big 530) {v : Point} (hv : v ∈ stamp t) :
    w • v ∈ sheet t := by
  have m : ‖v.1‖ ≤ reach t * station := hv.1
  have n : ‖v.2‖ ≤ station := by rw [norm_asymptoticVector3]; exact max_le hv.2.1 hv.2.2
  exact ⟨by rw [Prod.smul_fst]; trop [hw, m, reach_pos t],
    by rw [Prod.smul_snd]; trop [hw, n],
    by rw [Prod.smul_snd, Pi.smul_apply]; trop [hw, hv.2.2, ht.low, depthProfile_pos t]⟩

lemma narrow : stamp t ⊆ sheet t := by
  intro v hv
  simpa using ht.wider (w := 1) (by rw [norm_one]; tfast) hv

wvariable CoupledStages.StageGeometry Final.Premium

variable (σ : Angle) (hx : x ∈ Atlas.room)
include hx

lemma frame_jet : JetBound (sheet t) (MovingDomain.frame (prev σ)) (t, x) (big 527) := by
  have j := (prev_slice σ ht.1).hero.frame _ hx
  refine ((j.matMul (.const (Geo.scale (depthProfile t))⁻¹)).mono ?_).congr
    (by simp [fb, bar_unscale])
  rw [scale_inv_diag]
  trop [ht.low, depthProfile_floor t, norm_rod (depthProfile_pos t)]

wvariable GridOK Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Accepted

/-- Relative bill on the narrow sheet, so we can divide too. -/
lemma normal_jet : JetBound (stamp t) (normal (prev σ)) (t, x) ‖normal (prev σ) (t, x)‖ :=
  have broad : JetBound (sheet t) (normal (prev σ)) (t, x) (big 528) :=
    ((frame_inv_jet (prev_move σ) ht.1 hx (ht.frame_jet σ hx)).transpose.mulVec
      (.const _)).mono (by trop [])
  have n := norm_rod (by tfast : 0 < big 530)
  have j := broad.toOffset.shrink (rod_ne _) ht.narrow (fun _ hv => ht.wider n.le hv)
  (j.mono (by trop [n, depthProfile_floor t, ht.low, (prev_leaf σ ht.1 hx).normal_size])).cjet le_rfl

/-- Motion to use as proxy: the incumbent at this same offset
and label. -/
lemma proxy : Guide (prev σ) (t, x) := by
  have h := (prev_slice σ ht.1).hero
  have f := (ht.frame_jet σ hx).mono_set ht.narrow
  have a := (h.grad _ hx).mono_set ht.narrow
  have n := ht.normal_jet σ hx
  have l := prev_leaf σ ht.1 hx
  have ne := norm_pos_iff.mp l.weight_pos
  refine ⟨⟨f.mono (by tfast), ?_⟩, ⟨a.mono (by tfast),
    ((h.dotGrad _ hx).mono_set ht.narrow).mono (by tfast)⟩,
    ((n.dot n).inv ne (by trop [])).mono (by trop [l.normal_size, depthProfile_floor t, ht.low]),
    l.vol, l.rate, l.transport, l.read.quiet.trace, l.read.quiet.symm, Leaf.ortho⟩
  refine ((a.matMul f).mono (by tfast)).congr ?_
  have r := prev_move σ
  filter_upwards [r.nhds (mk_mem_prod ht.1 hx)] with p hp using r.dot_frame hp

end Evening

end

section
/-!
## Pointwise comparison on Rear

Horizontal columns and curl suffice, also against shifted labels.
`Hop.idle` compares old to old; `Ride.letter` compares old to new
(applying the factor `rhythm` to the rank-one term).
See `Overlay` in Reading for recovering velocity gradient.
-/

abbrev hopFee := boost (-0.0084)
abbrev stroll := boost (-0.0085)

wvariable HarmonicTransfer.FarApart Depth₁

lemma Evening.hop (ht : Evening t) (sm : ‖y - x‖ ≤ stroll) :
    Hop t x y hopFee :=
  ⟨by tfast, by tfast, sm.trans (by tfast),
    (norm_le_pi_norm _ _).trans (sm.trans (by trop [depthProfile_floor t, ht.low]))⟩

wvariable GridOK Calendar Routes HarmonicTransfer.BufferedCylinder.Dates
  Depth₂ YardLaws Final.Premium Accepted

lemma Hop.idle (h : Hop t x y hopFee) (σ)
    (ht : t ∈ J) (hx : x ∈ room) (hy : y ∈ room) :
    Overlay (prev σ) (prev σ) t x y (imprint σ x) (imprint σ y) 1 :=
  ⟨prev_leaf _ ht hx, prev_leaf _ ht hy, (h.read σ ht hx).1.weaken (depthProfile_pos t) (by tfast),
    by rw [one_smul]; exact (h.stamp_cost σ hx hy).trans (by tfast), norm_one.le⟩

wvariable Bonded Clearances Warped Manifest Repinning.Weather LaunchLabels.AddressOK Across
wvariable NearlyInternal.ColKernelTheory SpanTheory

namespace Ride
variable (r : Ride)

lemma letter (ht : t ∈ J) (hx : x ∈ room) (hy : y ∈ room) (h : Hop t x y hopFee) :
    Overlay (prev r.σ) r.y t x y (imprint r.σ x) (r.b y) (rhythm y) := by
  refine ⟨prev_leaf _ ht hx, r.aft_leaf ht hy, ?_, ?_, norm_rhythm y⟩
  · have old := (h.idle r.σ ht hx hy).hem
    have both := old.attach (canon_hem _ ht hy) (depthProfile_pos t) le_rfl (by tfast)
    exact both.attach (r.aft_hem ht hy) (depthProfile_pos t) le_rfl (by tfast)
  · rw [← sub_add_sub_cancel _ (rhythm y • imprint r.σ y), ← smul_sub]
    change ‖brand r.σ y - _ + _‖ ≤ _
    trop [brand_cost r.σ y, norm_rhythm y, h.stamp_cost r.σ hx hy]

/-- In particular, the template applies at the same label. -/
lemma in_place (ht : t ∈ J) (hx : x ∈ room) :
    Overlay (prev r.σ) r.y t x x (imprint r.σ x) (r.b x) (rhythm x) :=
  r.letter ht hx hx (hop_flat (by tfast) (by tfast) (by rw [sub_self, norm_zero]; tfast) rfl)

end Ride
end

section
/-!
## In-place stamp
-/

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall
  Act HarmonicTransfer.Material.Farm LaunchLabels.Address Motif in
lemma rhythm_space : RegularOn (fun p => rhythm p.2) rearLot :=
  VorticityClearance.rhythm_regular.comp RegularOn.id.snd (mapsTo_univ ..)

abbrev inkpad (t : 𝓡) := postmark t smoothZ

wvariable HarmonicTransfer.FarApart

lemma pad (t) : inkpad t ⊆ stamp t :=
  fun _ h => ⟨h.1, WindingPlacement.window_mono le_rfl (by tfast) h.2⟩

wvariable GridOK LaunchLabels.Address Motif in
lemma rhythm_space_jet (t x) : JetBound (inkpad t) (fun p => rhythm p.2) (t, x) 1 :=
  (VorticityClearance.rhythm_jet (P := WindingPlacement.window station smoothZ)
    (fun _ h => h.2.trans (by tfast)) _).comp_snd fun _ h => h.2

wvariable Calendar Depth₁ YardLaws in
/-- Interpolate from crude rates and good pointwise estimates. -/
lemma print_price {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {f : Point → E} (reg : RegularOn f rearLot)
    (ht : Evening t) (hx : x ∈ room)
    (cost : ∀ s y, Evening s → y ∈ room →
      JetBound (inkpad s) f (s, y) (boost 90) ∧ ‖f (s, y)‖ ≤ card) :
    JetBound (inkpad t) f (t, x) card := by
  have pos : 0 < reach t * station := by trop [reach_pos t]
  have night {s} (hs : s ∈ Metric.ball t (reach t * station)) : Evening s ∧ tick t s := by
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have h := breadth_tick ht.1.1 (hs.le.trans (by trop [reach_pos t]))
    have j := h.J_screen ht.1
    have e := Depth₁.line.nearby (Nat.zero_le _) h.1
    exact ⟨⟨j, e.trans_le ht.2⟩, h⟩
  unfold inkpad postmark
  refine reg.interp (B := boost 90) rear_open.isOpen (fun _ h => ⟨(night h.1).1.1, h.2⟩)
    ((JetThick.ball t (reach t * station)).prod (room_thick (by tfast) (by tfast))).step
    ?_ (fun _ h => (cost _ _ (night h.1).1 h.2).2)
    _ ⟨Metric.mem_ball_self pos, hx⟩
  intro p h
  rw [← reach_eq (night h.1).2.2]
  exact (cost _ _ (night h.1).1 h.2).1

wvariable GridOK Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Depth₁ Final.Premium Accepted

lemma wave_reg (σ) : RegularOn (wave (prev σ)) rearLot := by
  have n := normal_reg (prev_move σ)
  have a : RegularOn (strain (prev σ)) rearLot := (prev_move σ).reg_strainY
  have w := (n.dot n).inv
    (fun _ h => norm_pos_iff.mp (prev_leaf σ h.1 h.2).weight_pos)
  exact (w.smul ((a.transpose.sub a).neg.mulVec n)).vecMulVec n

wvariable Depth₂ YardLaws Bonded Clearances Warped
  Manifest Repinning.Weather LaunchLabels.AddressOK Across
wvariable NearlyInternal.ColKernelTheory SpanTheory

/-- Compare through evening, in place:
normals, horizontal columns, velocity gradient against proxy template.
For crude rates, we can afford even the vertical column via
`Written` (using canonical motion; not on rough, where we
would have a rotor). -/
lemma Ride.stamp (r : Ride) (hr : r ≠ .rough) (ht : Evening t) (hx : x ∈ room) :
    Stamp r.y (prev r.σ) (t, x) := by
  have f {s y} (k : Evening s) (hy : y ∈ room) :
      JetBound (inkpad s) (Geo.reel r.y) (s, y) (boost 8) := by
    have j := (canon_written r.σ k.1 hy).congr (r.fare_eq hr ⟨k.1, hy⟩)
    have sub : inkpad s ⊆ grid s station smoothZ :=
      fun _ hv => ⟨le_trans hv.1 (show reach s * station ≤ breadth s by trop [reach_pos s]), hv.2⟩
    refine JetBound.mono_set ?_ sub
    exact ((j.mono (by tfast) (by tfast)).look (by tfast) (by tfast) le_rfl).mono (by tfast)
  refine ⟨?_, ?_, ?_⟩
  · refine print_price ((normal_reg r.aft).sub (normal_reg (prev_move _))) ht hx ?_
    intro s y k hy
    have i := frame_inv_jet r.aft k.1 hy (f k hy).fst
    have n := (k.normal_jet r.σ hy).mono_set (pad s)
    have c := r.in_place k.1 hy
    exact ⟨((i.transpose.mulVec (.const _)).sub n).mono
      (by trop [depthProfile_floor s, c.old.normal_size]),
      c.normals.trans (by trop [depthProfile_floor s])⟩
  · intro v hv n
    refine print_price ((r.aft.reg_frame.sub (prev_move _).reg_frame).mulVec (.const _)) ht hx ?_
    intro s y k hy
    have g := (k.proxy r.σ hy).sample.bill.mono_set (pad s)
    refine ⟨(((f k hy).fst.sub g).mulVec (.const _)).mono (by trop [n]), ?_⟩
    rw [← level_projection hv, mulVec_mulVec]
    trop [(r.in_place k.1 hy).heads, n, depthProfile_floor s]
  · have old : RegularOn (strain (prev r.σ)) rearLot := (prev_move r.σ).reg_strainY
    have new : RegularOn (strain r.y) rearLot := r.aft.reg_strainY
    have g := wave_reg r.σ
    refine print_price (new.sub ((old.sub g).add (rhythm_space.smul g))) ht hx ?_
    intro s y k hy
    have i := frame_inv_jet r.aft k.1 hy (f k hy).fst
    have j := k.proxy r.σ hy
    have c := r.in_place k.1 hy
    have n := (k.normal_jet r.σ hy).mono
      (show _ ≤ big 538 by trop [c.old.normal_size, depthProfile_floor s])
    have b := j.strain.bill
    have w := (j.weight.smul ((b.transpose.sub b).neg.mulVec n)).vecMulVec n
    exact ⟨(((f k hy).snd.matMul i).sub (((b.sub w).mono_set (pad s)).add
      ((rhythm_space_jet s y).smul (w.mono_set (pad s))))).mono (by tfast),
      c.strains.trans (by tfast)⟩

end

section
/-!
## In dock labels

Horizontality means the normal transforms simply by composition
(and fixed relabeling gives this for velocity gradient too).
Thus the template again applies, via the pointwise
comparison at shifted labels.
-/

wvariable HarmonicTransfer.FarApart YardLaws

lemma Slide.pass {M} (h : Slide M) (hx : x ∈ room) {z} (pz : 0 ≤ z) (vz : z ≤ smoke) :
    PositiveOrderJetBound (WindingPlacement.window fineX z) M x
      (WindingPlacement.window fineX z) := by
  suffices c : PositiveOrderJetBound (WindingPlacement.window fineX z)
    (M - id) x (WindingPlacement.window fineX z) from
    (c.add (.id (WindingPlacement.window_zero (by tfast) pz) Subset.rfl)
      (fun _ hx _ hy => WindingPlacement.window_add hx hy)).congr (by simp)
  refine (((h.write hx vz).mono (by tfast : _ ≤ fineX)).map.clm
    (pair3.toContinuousLinearMap.comp (hor.prod 0)) ?_).congr ?_
  · intro v hv
    change mk3 (hor v) 0 ∈ _
    exact ⟨by rw [hor_mk3]; exact (norm_hor_le v).trans hv, norm_zero.trans_le pz⟩
  · filter_upwards [room_open.isOpen.mem_nhds hx] with y hy
    change M y - y = mk3 (hor (M y - y)) 0
    exact ext_hor (hor_mk3 ..).symm (by change _ = 0; rw [Pi.sub_apply, h.flat _ hy, sub_self])

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall
  CoupledStages.StageGeometry Playbill.FinalID Cleared

lemma Dock.travel {σ} (f : Dock σ) : MovingDomain.Travel rearLot (fun p => f.M p.2) where
  op := rear_open
  reg := f.here.reg.comp RegularOn.id.snd fun _ h => h.2
  inj _ _ hx _ hy := f.fly.inv.1.injOn hx.2 hy.2
  det _ h := norm_pos_iff.mp (zero_lt_one.trans_eq (f.here.unit h.2).symm)

wvariable GridOK Bonded Manifest

namespace Ride
variable (r : Ride) (f : Dock r.σ)

/-- Working formula for the late reanchoring. -/
def flyer : Pose := VV.relabel f.M r.y

lemma travel : MovingDomain.Travel rearLot (r.flyer f) :=
  r.aft.toTravel.comp f.travel fun _ h => ⟨h.1, f.here.maps h.2⟩

lemma flyer_frame (ht : t ∈ J) (hx : x ∈ room) :
    MovingDomain.frame (r.flyer f) (t, x) = MovingDomain.frame r.y (t, f.M x) * jac f.M x :=
  MovingDomain.frame_comp (r.aft.regAt (mk_mem_prod ht (f.here.maps hx)))
    (f.travel.regAt (mk_mem_prod ht hx))

lemma flyer_normal (ht : t ∈ J) (hx : x ∈ room) :
    normal (r.flyer f) (t, x) = normal r.y (t, f.M x) := by
  have h := ((r.travel f).det _ (mk_mem_prod ht hx)).isUnit
  have g := (r.aft.det _ (mk_mem_prod ht (f.here.maps hx))).isUnit
  refine dotProduct_eq _ _ fun v => ?_
  rw [← mulVec_inv _ h v, normal_pair h, r.flyer_frame f ht hx,
    ← mulVec_mulVec, normal_pair g, f.here.z hx]

lemma flyer_strain (ht : t ∈ J) (hx : x ∈ room) :
    strain (r.flyer f) (t, x) = strain r.y (t, f.M x) := by
  have a := r.aft.regAt (mk_mem_prod ht (f.here.maps hx))
  have z := mk_mem_prod ht hx
  exact (MovingDomain.jacY_congr (Y := r.flyer f) .rfl
    (retag_rate a (f.here.reg.regAt (room_open.isOpen.mem_nhds hx)))).trans
      (MovingDomain.jacY_comp (f.travel.regAt z) (f.travel.det _ z) a (a.cd _))

wvariable Calendar HarmonicTransfer.BufferedCylinder.Dates Depth₁ Accepted Warped Across

wvariable WindingPlacement.ArcOK in
lemma flyer_active (ht : t ∈ J)
    (hx : x ∈ room ∩ WindingPlacement.active) :
    Written (r.flyer f) (t, x) fineX smoothZ := by
  have hy := f.here.maps hx.1
  have a : f.M x ∈ WindingPlacement.active := by
    simpa [WindingPlacement.active, WindingPlacement.lanes,
      WindingPlacement.lane, f.here.flat _ hx.1] using hx.2
  exact (((canon_written r.σ ht hy).mono le_rfl (by tfast)).congr
    (r.same_front ht ⟨hy, a⟩)).relabel
      (f.here.pass hx.1 (by tfast) (by tfast))

wvariable Depth₂

wvariable LaunchLabels.AddressOK in
lemma flyer_bill (ht : t ∈ J) (hx : x ∈ room) :
    Written (r.flyer f) (t, x) fineX paperZ :=
  have pz : 0 ≤ paperZ := by trop [vega_lo]
  (r.aft_written ht (f.here.maps hx)).relabel
    (f.here.pass hx pz (by trop [vega_lo]))

wvariable Routes Final.Premium Clearances Repinning.Weather NearlyInternal.ColKernelTheory SpanTheory

lemma flyer_close (ht : t ∈ J) (hx : x ∈ room) :
    ‖r.flyer f (t, x) - prev r.σ (t, x)‖ ≤ boost (-0.0087) := by
  have h : Hop t x (f.M x) Wake.fee :=
    hop_flat (by tfast) (by tfast) (f.here.step hx) (f.here.flat _ hx)
  rw [← sub_add_sub_cancel _ (prev r.σ (t, f.M x))]
  change ‖r.y (t, f.M x) - _ + _‖ ≤ _
  trop [h.position r.σ ht hx, r.aft_close ht (f.here.maps hx), depthProfile_floor t]

wvariable LaunchLabels.AddressOK

lemma flyer_letter (ht : Evening t) (hx : x ∈ room) (hy : y ∈ room)
    (sm : ‖y - x‖ ≤ stroll) :
    Overlay (prev r.σ) r.y t x (f.M y) (imprint r.σ x) (r.b (f.M y)) (rhythm y) := by
  have hop := ht.hop (x := x) (y := f.M y)
    (by rw [← sub_add_sub_cancel _ y]; trop [sm, f.here.step hy])
  rw [show rhythm y = rhythm (f.M y) by unfold rhythm; rw [f.here.flat _ hy]]
  exact r.letter ht.1 hx (f.here.maps hy) hop

lemma flyer_compare (ht : Evening t) (hx : x ∈ room) :
    Compare (r.flyer f) (prev r.σ) (t, x) := by
  have c := r.flyer_letter f ht hx hx (by rw [sub_self, norm_zero]; tfast)
  refine ⟨(r.flyer_close f ht.1 hx).trans (by tfast), ?_, ?_, ?_⟩
  · intro j hj
    let F := MovingDomain.frame r.y (t, f.M x)
    have z : ‖F * H‖ ≤ _ := c.new.loom.size
    rw [flyer_frame r f ht.1 hx]
    refine norm_columns_H.mp ?_ j hj
    rw [← sub_add_sub_cancel _ F, add_mul]
    trop [c.heads, z, depthProfile_floor t, f.here.heads hx F]
  · rw [vacuum, wave, swing, skew, r.flyer_normal f ht.1 hx, r.flyer_strain f ht.1 hx]
    exact c.vacuums.trans (by tfast)
  · rw [skew, r.flyer_strain f ht.1 hx]
    exact c.skews.trans (by trop [depthProfile_floor t])

lemma flyer_size (ht : t ∈ J) (hx : x ∈ room) :
    Cheap (depthProfile t) (MovingDomain.frame (r.flyer f) (t, x)) := by
  rw [r.flyer_frame f ht hx]
  exact r.aft_port f ht hx

end Ride

end

/-!
## Position pairs

Transfer by the old propagator. The forcing difference has small
horizontal derivatives but a vertical one with an oscillatory
piece. We subtract its inexpensive primitive *before* estimating
the label difference. We can then estimate even for pairs
closer than the oscillation scale, allowing an absolute error
near that scale (`duo` applies a floor).

First on non-rough motions, where we can start the estimate
with full frame comparison at dusk. Then the rough motion,
thanks to the floor, needs just a position comparison.
-/

abbrev duo (x y : AsymptoticVector3) := ‖y - x‖ ⊔ boost (-0.998)

open IsUltrametricDist

abbrev lag (Y : Pose) (x y : AsymptoticVector3) (t) := Y (t, y) - Y (t, x)

wvariable HarmonicTransfer.BufferedCylinder.Day
  HarmonicTransfer.BufferedCylinder.Hall HarmonicTransfer.Material.Farm in
lemma lag_reg {Y} (r : RegularOn Y rearLot) (hx : x ∈ room) (hy : y ∈ room) :
    RegularOn (lag Y x y) J :=
  have h {z} (hz : z ∈ room) : RegularOn (fun s => Y (s, z)) J :=
    r.comp (RegularOn.id.prod (.const z)) fun _ hs => ⟨hs, hz⟩
  (h hy).sub (h hx)

wvariable HarmonicTransfer.FarApart YardLaws
  HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall

/-- For a pair within the stroll cost, estimate the discrepancy between
the actual position difference's rate and its expected rate under
linear strain. We allow an oscillatory wave in the gradient error,
provided it admits a cheap label primitive. -/
lemma increment {Y : Pose} {A : AsymptoticMatrix3} {a : AsymptoticVector3}
    (r : MovingDomain.Travel rearLot Y)
    (ht : t ∈ J) (hx : x ∈ room) (hy : y ∈ room) (sm : ‖y - x‖ ≤ stroll)
    (ha : ‖a‖ ≤ big 527)
    (k g : AsymptoticVector3 → 𝓡) (rg : Regular g) (ng : ∀ z, ‖g z‖ ≤ boost (-1))
    (dg : ∀ z v, dirDerivWithin univ v g z = k z * v 2)
    (field : ∀ z ∈ room, ‖z - x‖ ≤ stroll →
      ‖MovingDomain.frame Y (t, z)‖ ≤ big 527 ∧
      ‖strain Y (t, z) - A - k z • vecMulVec a (normal Y (t, z))‖ ≤ card) :
    ‖dirDerivWithin univ 1 (lag Y x y) t - A *ᵥ lag Y x y t‖ ≤ boost (-0.001) * duo x y := by
  let w p := MovingDomain.dot Y p - A *ᵥ Y p - g p.2 • a
  have regW : RegularOn w rearLot :=
    (r.reg_dot.sub ((RegularOn.const _).mulVec r.reg)).sub
      ((rg.comp RegularOn.id.snd (mapsTo_univ ..)).smul (.const _))
  -- After the primitive is subtracted, differentiate:
  -- the gradient error from `field`, times the frame.
  have fee : ‖w (t, y) - w (t, x)‖ ≤ boost (-0.001) * ‖y - x‖ := by
    refine rear_segment regW ht hx (sm.trans (by tfast)) (fun z hz close => ?_)
    let d : Point := (0, y - x)
    obtain ⟨f, e⟩ := field z hz (close.trans sm)
    have i := r.regAt (mk_mem_prod ht hz)
    have j : RegularAt (MovingDomain.dot Y) (t, z) := i.cd _
    have m : HasRegularDerivAlongAt (t, z) d (fun p => g p.2) (k z * (y - x) 2) := by
      rw [← dg]
      exact ((rg.regAt Filter.univ_mem).cdat _).comp HasRegularDerivAlongAt.id.snd
    let M := k z • vecMulVec a (normal Y (t, z))
    have v : M *ᵥ (MovingDomain.frame Y (t, z) *ᵥ (y - x)) = (k z * (y - x) 2) • a := by
      unfold M
      rw [smul_mulVec, GramTriple.outer_mulVec, normal_pair
        (r.det _ (mk_mem_prod ht hz)).isUnit, smul_smul]
    rw [((j.cdat d).sub ((HasRegularDerivAlongAt.const A).mulVec (i.cdat d))).sub
      (m.smul (.const a)) |>.eqn,
      zero_mulVec, zero_add, smul_zero, add_zero, ← v]
    rw [← MovingDomain.frame_mulVec j, ← MovingDomain.frame_mulVec i, ← MovingDomain.dot_frame i,
      r.dot_frame (mk_mem_prod ht hz),
      ← mulVec_mulVec, ← sub_mulVec, ← sub_mulVec]
    change ‖(strain Y (t, z) - A - M) *ᵥ _‖ ≤ _
    trop [e, f]
  -- Restore the primitive; pay at absolute scale.
  have cd {z} (hz : z ∈ room) : HasRegularDerivAlongAt t 1
    (fun s => Y (s, z)) (MovingDomain.dot Y (t, z)) :=
    ((r.regAt (mk_mem_prod ht hz)).cdat _).comp (f := fun s => (s, z))
      (HasRegularDerivAlongAt.id.prod (.const z))
  unfold lag
  rw [((cd hy).sub (cd hx)).eqn]
  unfold w at fee
  rw [sub_sub_sub_comm, sub_sub_sub_comm (MovingDomain.dot Y _), ← mulVec_sub] at fee
  trop [ha, fee, ng x, ng y]

wvariable GridOK Accepted Bonded Manifest

namespace Ride

variable (r : Ride) (f : Dock r.σ)

/-- Change of placement, in dock labels. -/
abbrev change : Pose := fun p => r.flyer f p - prev r.σ p

lemma change_reg : RegularOn (r.change f) rearLot :=
  (r.travel f).reg.sub (prev_move _).reg

wvariable Calendar Routes HarmonicTransfer.BufferedCylinder.Dates
  Depth₁ Depth₂ Final.Premium Clearances Warped
wvariable Repinning.Weather LaunchLabels.AddressOK Across NearlyInternal.ColKernelTheory SpanTheory

/-- Dusk, full frame error; vertical via stage warp.
This uses coincidence with the canonical motion. -/
lemma tuning (hr : r ≠ rough) (hx : x ∈ room) :
    ‖MovingDomain.frame (r.change f) (dusk, x)‖ ≤ card := by
  have n : (dusk, x) ∈ rearLot := ⟨dusk_J, hx⟩
  unfold change
  rw [MovingDomain.frame_sub ((r.travel f).regAt n) ((prev_move r.σ).regAt n)]
  refine norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => ?_
  have d : Evening dusk := ⟨dusk_J, dusk_depth.trans_le (by tfast)⟩
  by_cases h : j ≠ 2
  · exact (r.flyer_compare f d hx).horizontal j h
  have m := f.here.maps hx
  rw [not_ne_iff.mp h, sub_mulVec, r.flyer_frame f dusk_J hx, ← mulVec_mulVec,
    MovingDomain.frame_congr (r.fare_eq hr ⟨dusk_J, m⟩)]
  have s : ‖f.B x - x‖ ≤ stroll :=
    (f.fly.before.jet _ hx).norm.trans (by trop [dusk_depth])
  have w := f.warp hx hx (d.hop s)
  change ‖_ *ᵥ edge (jac f.M x) - edge (MovingDomain.frame (prev r.σ) (dusk, x))‖ ≤ _
  rw [← sub_add_sub_cancel _ (f.b x • edge (MovingDomain.frame (prev r.σ) (dusk, x))), ← sub_one_smul]
  trop [w, prev_edge r.σ dusk_J hx, f.here.density hx, dusk_depth]

/-- Evolution error of a pair difference relative to the linear
incumbent equation at x. `increment` for each motion: oscillatory
template, with zero factor-minus-one in the old case. -/
lemma residue (ht : Evening t) (hx : x ∈ room) (hy : y ∈ room) (sm : ‖y - x‖ ≤ stroll) :
    ‖dirDerivWithin univ 1 (lag (r.change f) x y) t - strain (prev r.σ)
      (t, x) *ᵥ lag (r.change f) x y t‖ ≤
      boost (-0.001) * duo x y := by
  have i := r.travel f
  have j := (prev_move r.σ).toTravel
  have n := open_J.isOpen.mem_nhds ht.1
  have h : lag (r.change f) x y = fun s => lag (r.flyer f) x y s - lag (prev r.σ) x y s :=
    funext fun _ => sub_sub_sub_comm ..
  rw [h, ((lag_reg i.reg hx hy).regAt n).cdr.dirDerivWithin_sub ((lag_reg j.reg hx hy).regAt n).cdr,
    mulVec_sub, sub_sub_sub_comm]
  have a : ‖swing (prev r.σ) (t, x)‖ ≤ big 527 :=
    (prev_leaf r.σ ht.1 hx).swing_size.trans (by trop [ht.low, depthProfile_pos t])
  rw [sub_eq_add_neg]
  refine (norm_add_le_max ..).trans (max_le ?_ ((norm_neg _).trans_le ?_))
  · refine increment i ht.1 hx hy sm a
      (fun z => rhythm z - 1) linger linger_regular ?_ dirDerivWithin_linger ?_
    · intro z
      exact (linger_jet z).norm.trans (by tfast)
    intro z hz small
    constructor
    · have b := (r.flyer_size f ht.1 hz).1
      rw [norm_bar (depthProfile_pos t)] at b
      rw [norm_split]
      trop [b, depthProfile_floor t, ht.low]
    · rw [r.flyer_strain f ht.1 hz, r.flyer_normal f ht.1 hz]
      exact (r.flyer_letter f ht hx hz small).beat
  · refine increment j ht.1 hx hy sm a (fun _ => 1 - 1) (fun _ => 0) (.const _)
      (fun _ => by tfast) (by simp [dirDerivWithin_const]) ?_
    intro z hz small
    exact ⟨(ht.frame_jet r.σ hz).norm,
      ((ht.hop small).idle r.σ ht.1 hx hz).beat⟩

/-- So even on pairs, the change in position is inexpensive,
up to the `duo` floor. -/
lemma duet (hr : r ≠ rough) (ht : Evening t) (hx : x ∈ room) (hy : y ∈ room) :
    ‖r.change f (t, y) - r.change f (t, x)‖ ≤ pairCard * duo x y := by
  rcases le_total stroll ‖y - x‖ with big' | sm
  · unfold change
    trop [r.flyer_close f ht.1 hx, r.flyer_close f ht.1 hy, big']
  have anchor : ‖r.change f (dusk, y) - r.change f (dusk, x)‖ ≤ card * ‖y - x‖ := by
    refine rear_segment (r.change_reg f) dusk_J hx (sm.trans (by tfast))
      fun z hz _ => ?_
    rw [← MovingDomain.frame_mulVec ((r.change_reg f).regAt (rear_open.isOpen.mem_nhds
      (mk_mem_prod dusk_J hz)))]
    trop [r.tuning f hr hz]
  have c := prev_trail r.σ hx
  have depth : depthProfile dusk ≤ depthProfile t := dusk_depth.trans_le (depthProfile_floor t)
  refine c.transfer dusk_J ht.1 (lag_reg (r.change_reg f) hx hy) ?_ ?_
  · trop [anchor, c.backward ht.1 dusk_J depth, ht.low, dusk_depth, depthProfile_pos t]
  intro s hs
  have h := ord_J.uIcc_subset dusk_J ht.1 hs
  rw [uIcc_comm] at hs
  have lo := (depthProfile_between depth hs).1
  trop [r.residue f ⟨h, lo.trans ht.low⟩ hx hy sm, c.backward ht.1 h lo,
    depthProfile_floor s, ht.low, depthProfile_pos t]

wvariable WindingPlacement.ArcOK

/-- The same dock-label comparison and pair estimate work as-is
on rough. For pairs, can use a raw ride and pay for the
last rotor via the floor. -/
lemma pairing : Pairing (r.flyer f) (prev r.σ) where
  size := r.flyer_size f
  bill := r.flyer_bill f
  active := r.flyer_active f
  compare ht := r.flyer_compare f ht
  closePair {t y x} ht hy hx := by
    let s := raw r.σ
    have fee := s.duet f (by nofun) ht hx hy
    have offset {z} (hz : z ∈ room) :
        ‖r.change f (t, z) - s.change f (t, z)‖ ≤ boost (-1.098) / depthProfile t := by
      change ‖r.y (t, f.M z) - (prev r.σ) (t, z) - (s.y (t, f.M z) - (prev r.σ) (t, z))‖ ≤ _
      have m := f.here.maps hz
      rw [sub_sub_sub_cancel_right,
        (s.fare_eq (by nofun) ⟨ht.1, m⟩).self_of_nhds]
      exact (r.aft_slip ht.1 m).1
    change ‖r.change f (t, y) - r.change f (t, x)‖ ≤ _
    rw [← sub_add_sub_cancel _ (s.change f (t, x)),
      ← sub_add_sub_cancel _ (s.change f (t, y)) (s.change f (t, x))]
    have e := offset hx
    rw [norm_sub_rev] at e
    trop [fee, e, offset hy, depthProfile_floor t]

end Ride
end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
