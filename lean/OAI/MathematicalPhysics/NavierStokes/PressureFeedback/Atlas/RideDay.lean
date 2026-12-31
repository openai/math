module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Dock
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.RotorAndLegEstimates

/-!
# Issuing offers on every slice

We have two fronts: the wholly local prices on each leg outside J,
and the canonical rear comparison, now extended to include the
terminal passive reel. We issue the local offers, including late
anchoring where promised; the remaining legacy and angular
comparison claims below help complete `File`.
-/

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

/-! ## Particular prices in the active lanes, early -/

open Geo

wvariable GridOK

section
open Sloop

wvariable Manifest WindingPlacement.ArcOK Across Bonded

namespace RideSpur

variable {r : Ride} {t : 𝓡} {k : ℕ} (f : RideSpur r t k) {x : AsymptoticVector3}
include f

lemma saved {b} (hx : x ∈ room ∩ WindingPlacement.lanes b) :
    ‖bar (d₂ b r.i t) (MovingDomain.frame r.y (t, x))‖ ≤ low ∧
    ‖(bar (d₂ b r.i t) (MovingDomain.frame r.y (t, x)))⁻¹‖ ≤ low := by
  have a : x ∈ front := by
    cases b
    · exact ⟨hx.1, .inl hx.2⟩
    · exact ⟨hx.1, .inr hx.2⟩
  rw [MovingDomain.frame_congr (f.reads a)]
  exact ⟨(f.active _ hx).frame.norm, (f.active _ hx).inv⟩

wvariable HarmonicTransfer.FarApart Calendar Routes Depth₂

wvariable Depth₁ in
/-- Pinned down from Sloop wear; early can even price vertical
columns (plain and dotted) at dipped-depth squared. -/
lemma face_low (hx : x ∈ red) : Face (dipped r.i t) deepPrice (Geo.reel r.y (t, x)) := by
  refine face_of_bar (zero_lt_one.trans_le (one_dipped r.bounded _))
    (r.vol (r.admitRed f.clock hx)) ((f.saved hx).1.trans (by tfast)) ?_
  rw [Geo.reel_congr (f.reads ⟨hx.1, .inl hx.2⟩)]
  let Y := row r.σ k
  let D := dipped r.i t
  have p := f.active r.σ hx
  change ‖fb (dirDerivWithin univ (1, 0) Y) D (t, x)‖ ≤ _
  rw [← dirDerivWithin_fb (show RegularAt Y _ from p.jet.reg)]
  have n := norm_rod (show 0 < timePrice⁻¹ by tfast)
  have w : rod timePrice⁻¹ • ((1, 0) : Point) ∈ levels secX (secZ k) := by
    rw [Prod.smul_mk, smul_zero]
    exact ⟨by simpa using n.le, WindingPlacement.window_zero (by tfast) (by trop [f.widths.1])⟩
  exact (p.frame.dirDerivWithin_of_smul_mem (rod_ne _) w).norm.trans (by rw [n]; tfast)

wvariable Final.Premium Accepted Warped in
lemma curl (hx : (t, x) ∈ r.dom) :
    ‖MovingDomain.curlY r.y (MovingDomain.dot r.y) (t, x)‖ ≤ big 355 / depth r.i t := by
  rw [Manifest.cauchy _ _ hx]
  by_cases e : r.b x = 0
  · rw [e, Matrix.mulVec_zero, norm_zero]
    trop [one_depth r.bounded t]
  have h := (f.saved ⟨r.space hx, Manifest.wick _ _ e⟩).1
  change ‖bar (depth r.i t) _‖ ≤ _ at h
  rw [norm_bar (zero_lt_one.trans_le (one_depth r.bounded t))] at h
  apply (norm_vec_split ..).trans
  rw [show r.b x 2 = 0 from spin_up _ _]
  trop [h, one_depth r.bounded t, brand_size r.σ (r.space hx)]

end RideSpur

wvariable HarmonicTransfer.FarApart Calendar Routes Depth₁ Depth₂ in
lemma sidereal_early [RP.BannerID] {t}
    (ht : t ∈ (LaunchDepth.Track.screen t2) nodeV) (early : t ∉ J) :
    Sidereal t := by
  intro x hx y hy m σ τ _
  obtain ⟨k, f⟩ := leg (r := .raw σ) ht early
  have g : RideSpur (.raw τ) t k := ⟨ht, f.spur⟩
  have eq {σ} (f : RideSpur (.raw σ) t k) {x} (hx : x ∈ red) :
      Geo.reel (rawPose σ) (t, x) = Geo.reel (row σ k) (t, x) :=
    Geo.reel_congr (f.reads ⟨hx.1, .inl hx.2⟩)
  rw [eq f hx, eq g hy]
  have stable := (f.wear σ τ).shift hx
  rw [f.spur.depth] at stable
  have fits : y - x ∈ WindingPlacement.window touchX⁻¹ (secZ k)⁻¹ :=
    ⟨(norm_hor_le _).trans (m.1.le.trans (by tfast)),
      le_trans (by trop [m.2, vega_lo, (Ride.raw σ).heights t]) f.widths.2.1⟩
  have h := stable y hy fits
  apply blade_of_bar (zero_lt_one.trans_le (one_dipped nodeV_le t))
  · rw [Prod.fst_sub, bar, sub_mul, norm_sub_rev]
    exact h.1.trans (by tfast)
  · rw [Prod.snd_sub, bar, sub_mul, norm_sub_rev]
    exact h.2.trans (by tfast)

end

/-!
## Every ride in the rear

The rough ride adds a residual after passive joining. Here the
offsets are particularly cheap in position. A vertical derivative
of that offset need not stay small, but is affordable even after
paying movement with our late chart.
-/

open Matrix
open scoped Topology

variable {t : 𝓡} {x : AsymptoticVector3}

wvariable HarmonicTransfer.Material.Farm LaunchLabels.Address in
lemma Ride.rough_lot : rearLot ⊆ Ride.rough.dom :=
  prod_mono (J_screen nodeV_le) Subset.rfl

wvariable YardLaws

wvariable HarmonicTransfer.FarApart Depth₁ in
/-- Horizontal part of a small writing error. -/
lemma slip_hor {Y : Pose} (r : RegularOn Y rearLot) (ht : t ∈ J) (hx : x ∈ room)
    {b : ℝ}
    (jets : ∀ y ∈ room, JetBound (grid t fineX paperZ) Y (t, y) b)
    (low : ∀ y ∈ room, ‖Y (t, y)‖ ≤ boost (-1.098) / depthProfile t) :
    ‖MovingDomain.frame Y (t, x) * H‖ ≤ boost (-1.097) / depthProfile t := by
  have pz : 0 ≤ paperZ := by trop [vega_lo]
  have j := ((r.freeze t).mono (show room ⊆ _ from fun _ hy => ⟨ht, hy⟩)).interp
    room_open.isOpen Subset.rfl
    (room_thick le_rfl (show paperZ < _ by trop [vega_lo])).step
    (fun y hy => grid_freeze (jets y hy)) low x hx
  refine norm_columns_H.mpr fun i hi => ?_
  rw [MovingDomain.frame, jacobianWithin_mulVec]
  have pos : 0 < fineX := by tfast
  exact (j.dirDerivWithin_of_smul_mem (rod_ne _) (side_test pos pz hi)).norm.trans
    (by trop [norm_rod pos, depthProfile_pos t])

wvariable Manifest

namespace Ride
variable (r : Ride)

wvariable Bonded in
/-- On Rear we can always work with the whole ride (even
where K would use a smaller domain). -/
lemma aft : MovingDomain.Move rearLot r.y := by
  by_cases e : r = rough
  · subst r; exact rough.move.mono rear_open rough_lot
  · exact (canon_move _).congr (fun _ h => (r.fare_eq e h).self_of_nhds)

wvariable Across

wvariable WindingPlacement.ArcOK in
lemma same_front (ht : t ∈ J) (hx : x ∈ front) :
    r.y =ᶠ[𝓝 (t, x)] canon r.σ :=
  (r.suffix_eq ⟨ht, hx.1⟩).trans ((terminal r).held _ _ hx)

wvariable HarmonicTransfer.FarApart Calendar HarmonicTransfer.BufferedCylinder.Dates Depth₁ Warped

wvariable WindingPlacement.ArcOK Final.Premium in
lemma aft_arc (ht : t ∈ J) (hx : x ∈ front) {w} (hw : w ∈ strip_width t) :
    Cover (depthProfile t) bladePrice (LeadingFrame.ray (path r.y x) t w) := by
  have e : EqOn (LeadingFrame.ray (path r.y x) t w)
    (LeadingFrame.ray (path (canon r.σ) x) t w) MovingDomain.slit := by
    intro z hz
    have k : tick t (t + z * w) :=
      strip_tick ht.1 hw (by rw [add_sub_cancel_left]; trop [MovingDomain.norm_le_of_slit hz])
    exact Geo.reel_congr (r.same_front (k.J_screen ht) hx)
  have w := canon_cover r.σ ht hx.1 hw
  exact ⟨w.frame.congr (fun _ hz => congrArg Prod.fst (e hz)),
    w.speed.congr (fun _ hz => congrArg Prod.snd (e hz)),
    w.rate.congr (fun _ hz => congrArg (fun p => p.2 * H) (e hz))⟩

wvariable Depth₂ Bonded Accepted

wvariable LaunchLabels.AddressOK in
lemma aft_written (ht : t ∈ J) (hx : x ∈ room) :
    Written r.y (t, x) fineX paperZ :=
  have pz : 0 ≤ paperZ := by trop [vega_lo]
  have g := terminal r
  ((canon_written _ ht (g.place.2 hx)).relabel
    (g.maps hx (by tfast) le_rfl pz le_rfl (by trop [vega_lo])
      (by trop [Depth₂.endR]))).congr (r.suffix_eq ⟨ht, hx⟩)

wvariable WindingPlacement.ArcOK in
lemma aft_large (ht : t ∈ J) (hx : x ∈ room) (p : x ∈ WindingPlacement.active ∨ r ≠ .rough ∧ t ∈ J) :
    Written r.y (t, x) fineX (r.height t) := by
  refine ((canon_written r.σ ht hx).mono le_rfl (by trop [r.heights t])).congr ?_
  rcases p with h | h
  · exact r.same_front ht ⟨hx, h⟩
  · exact r.fare_eq h.1 ⟨ht, hx⟩

end Ride

wvariable HarmonicTransfer.FarApart Calendar Routes
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂ Bonded
wvariable Final.Premium Accepted Clearances Warped
  Repinning.Weather NearlyInternal.ColKernelTheory SpanTheory

abbrev lengthFee := boost 0.872

lemma canon_split (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ‖MovingDomain.frame (canon σ) (t, x) * H‖ ≤ big 350 / depthProfile t ∧
    ‖MovingDomain.frame (canon σ) (t, x) * V‖ ≤ lengthFee / depthProfile t :=
  ⟨(canon_leaf σ ht hx).head,
    (canon_face σ ht hx).vert.trans (by trop [depthProfile_floor t, d₁_max t])⟩

variable {σ : Angle}

lemma Dock.shear_cost (f : Dock σ) (hx : x ∈ room) :
    ‖jac f.M x‖ ≤ boost 0.74 :=
  (f.here.near (fun _ => f.column)).shear _ hx

namespace Ride
variable (r : Ride)

wvariable Across

/-- Passive residual cost in position/velocity.
The rotor displacement acts through the canonical frame. -/
lemma aft_slip (ht : t ∈ J) (hx : x ∈ room) :
    ‖r.y (t, x) - canon r.σ (t, x)‖ ≤ boost (-1.098) / depthProfile t ∧
    ‖MovingDomain.dot r.y (t, x) - MovingDomain.dot (canon r.σ)
      (t, x)‖ ≤ boost (-1.098) / depthProfile t := by
  have g := (terminal r).place
  have e := r.suffix_eq (show (t, x) ∈ rearLot from ⟨ht, hx⟩)
  rw [e.self_of_nhds, MovingDomain.dot_congr e,
    (retag_rate (canon_leaf _ ht (g.2 hx)).reg (g.1.regAt hx)).self_of_nhds, VV.relabel]
  obtain ⟨a, b⟩ := reel_move r hx
  let Q := r.q t2.m
  have sz : ‖Q x - x‖ ≤ boost (-1.099) := by rw [norm_asymptoticVector3]; trop [a, b]
  have sm := sz.trans (show _ ≤ (big 290)⁻¹ by tfast)
  have fee {z} (hz : z ∈ room) :
      ‖MovingDomain.frame (canon r.σ) (t, z) *ᵥ (Q x - x)‖ ≤ boost (-1.0985) / depthProfile t :=
    (norm_vec_split ..).trans (by trop [sz, b, depthProfile_pos t, canon_split r.σ ht hz])
  have k := (canon_move r.σ).reg
  constructor
  · exact rear_segment k ht hx sm fun z hz _ => by
      rw [← MovingDomain.frame_mulVec (canon_leaf r.σ ht hz).reg]
      exact (fee hz).trans (by trop [depthProfile_pos t])
  · exact rear_segment (k.timeDot rear_open.isOpen) ht hx sm fun z hz _ => by
      have l := canon_leaf r.σ ht hz
      rw [← MovingDomain.frame_mulVec (l.reg.cd _), ← l.mate, ← mulVec_mulVec]
      trop [depthProfile_pos t, l.strain_size, fee hz]

lemma aft_close (ht : t ∈ J) (hx : x ∈ room) :
    ‖r.y (t, x) - prev r.σ (t, x)‖ ≤ Wake.fee / depthProfile t ∧
    ‖MovingDomain.dot r.y (t, x) - MovingDomain.dot (prev r.σ)
      (t, x)‖ ≤ Wake.fee / depthProfile t := by
  have a := r.aft_slip ht hx
  constructor
  · rw [← sub_add_sub_cancel _ (canon r.σ (t, x))]
    trop [a, depthProfile_pos t, canon_position r.σ ht hx]
  · rw [← sub_add_sub_cancel _ (MovingDomain.dot (canon r.σ) (t, x))]
    trop [a, depthProfile_pos t, canon_speed r.σ ht hx]

lemma aft_legacy (ht : t ∈ J) (hx : x ∈ room) :
    ‖r.y (t, x) - ReferenceMotion.Plate.y 0 (t, x)‖ ≤ (big 305.1)⁻¹ / depth r.i t ∧
    ‖MovingDomain.dot r.y (t, x) - MovingDomain.dot (ReferenceMotion.Plate.y 0) (t, x)‖ ≤
      (big 305.1)⁻¹ / depth r.i t := by
  rw [depth_J r.bounded ht,
    ← sub_add_sub_cancel (r.y _) (prev r.σ (t, x)),
    ← sub_add_sub_cancel (MovingDomain.dot r.y _) (MovingDomain.dot (prev r.σ) (t, x))]
  constructor <;> trop [r.aft_close ht hx, (prev_slice r.σ ht).shadow _ hx, depthProfile_pos t]

wvariable LaunchLabels.AddressOK

/-- By interpolation `aft_slip` gives control of horizontal columns
at almost the same cost. -/
lemma aft_hem (ht : t ∈ J) (hx : x ∈ room) :
    Hem (depthProfile t) (boost (-1.097)) (Geo.reel (canon r.σ) (t, x)) (Geo.reel r.y (t, x)) := by
  have c y (hy : y ∈ room) : Written (canon r.σ) (t, y) fineX paperZ :=
    (canon_written _ ht hy).mono le_rfl (by trop [vega_lo])
  have k := rear_open.isOpen
  have ry := r.aft.reg
  have rc := (canon_move r.σ).reg
  have n := k.mem_nhds (show (t, x) ∈ rearLot from ⟨ht, hx⟩)
  constructor <;> simp only [Geo.reel, Prod.fst_sub, Prod.snd_sub]
  · rw [← MovingDomain.frame_sub (ry.regAt n) (rc.regAt n)]
    exact slip_hor (ry.sub rc) ht hx
      (fun y hy => (r.aft_written ht hy).position.sub (c y hy).position)
      (fun _ hy => (r.aft_slip ht hy).1)
  · rw [← MovingDomain.frame_sub ((ry.timeDot k).regAt n) ((rc.timeDot k).regAt n)]
    exact slip_hor ((ry.timeDot k).sub (rc.timeDot k)) ht hx
      (fun y hy => (r.aft_written ht hy).velocity.sub (c y hy).velocity)
      (fun _ hy => (r.aft_slip ht hy).2)

lemma aft_leaf (ht : t ∈ J) (hx : x ∈ room) :
    Leaf r.y (r.b x) (t, x) := by
  have l := canon_leaf r.σ ht hx
  have hz : (t, x) ∈ rearLot := ⟨ht, hx⟩
  have data : (strain r.y (t, x)).trace = 0 ∧
      MovingDomain.curlY r.y (MovingDomain.dot r.y)
        (t, x) = MovingDomain.frame r.y (t, x) *ᵥ r.b x := by
    by_cases h : r = rough
    · have m : (t, x) ∈ r.dom := h.symm ▸ rough_lot hz
      exact ⟨r.trace m, Manifest.cauchy _ _ m⟩
    · have e := r.fare_eq h hz
      rw [show strain r.y (t, x) = strain (canon r.σ) (t, x) from MovingDomain.strainY_congr e,
        MovingDomain.curlY_congr e (MovingDomain.eventually_dot e), MovingDomain.frame_congr e]
      exact ⟨l.trace, l.curl⟩
  exact ⟨r.aft.regAt hz, r.aft.vol _ hz, data.1, data.2, l.level, l.size,
    l.loom.sew (depthProfile_pos _) (by tfast) (r.aft_hem ht hx) (by tfast)⟩

/-- Vertical column. Booking both vertical derivative
of the rotor and moving the canonical frame by the passive
residual — for this move in particular we use the vertical
width `smoke`. -/
lemma aft_vert (ht : t ∈ J) (hx : x ∈ room) :
    ‖(MovingDomain.frame r.y (t, x) - MovingDomain.frame (canon r.σ) (t, x)) *
      V‖ ≤ big 499.3 / depthProfile t := by
  let Q := r.q t2.m
  let f y := MovingDomain.frame (canon r.σ) (t, y)
  have reg := (canon_move r.σ).reg
  have change : ‖f (Q x) * V - f x * V‖ ≤ 1 / depthProfile t := by
    have g : RegularOn f room :=
      ((reg.frame rear_open.isOpen).freeze t).mono (fun _ hy => ⟨ht, hy⟩)
    have width := window_segment (g.matMul (.const V)) room_open.isOpen
      (fun y hy => (grid_freeze (grid_frame (canon_written r.σ ht hy).position
        (show 0 < smoke by tfast) (by tfast) le_rfl)).matMul (.const V))
      (fun u hu z hz =>
        have h := (remit_window (WindingPlacement.window_unit hu hz.le) (by tfast) (by tfast)).room hx
        ⟨h, (canon_split _ ht h).2⟩)
      (show 0 < boost (-0.99) by tfast) (by tfast)
      (WindingPlacement.window_mono (by tfast) (by tfast) (reel_move r hx))
    exact width.trans (by trop [depthProfile_pos t])
  have g := terminal r
  have hy := g.place.2 hx
  have a : ‖(f (Q x) * jac Q x - f (Q x)) * V‖ ≤ big 499.3 / depthProfile t := by
    rw [norm_column_V, sub_mulVec, ← mulVec_mulVec, ← mulVec_sub]
    unfold f
    apply (norm_vec_split ..).trans
    trop [g.vertical hx le_rfl (.inr rfl), depthProfile_pos t, canon_split r.σ ht hy, Depth₂.endR]
  rw [MovingDomain.frame_congr (r.suffix_eq ⟨ht, hx⟩),
    retag_frame (canon_leaf _ ht hy).reg (g.place.1.regAt hx), sub_mul]
  rw [sub_mul] at a
  rw [← sub_add_sub_cancel _ (f (Q x) * V)]
  trop [depthProfile_pos t, a, change]

/-- After rechart: forward frame in depth units (so
also inverse by minors). On the vertical column, the big
static shear can now multiply the change in horizontal columns;
we kept that change small. -/
lemma aft_port (f : Dock r.σ) (ht : t ∈ J) (hx : x ∈ room) :
    Cheap (depthProfile t) (MovingDomain.frame r.y (t, f.M x) * jac f.M x) := by
  have hy := f.here.maps hx
  have l := r.aft_leaf ht hy
  have low : ‖bar (depthProfile t) (MovingDomain.frame r.y (t, f.M x) * jac f.M x)‖ ≤ big 499.4 := by
    rw [norm_bar (depthProfile_pos t)]
    apply max_le
    · have b := (f.here.flat_price hx (MovingDomain.frame r.y (t, f.M x))).trans l.head
      trop [b, depthProfile_pos t]
    have c := f.land hx ht
    rw [norm_bar (depthProfile_pos t), norm_column_V, ← mulVec_mulVec] at c
    let z := edge (jac f.M x)
    have diff :
        ‖MovingDomain.frame r.y (t, f.M x) *ᵥ z - MovingDomain.frame (canon r.σ)
          (t, f.M x) *ᵥ z‖ ≤ big 499.3 / depthProfile t := by
      rw [← sub_mulVec]
      apply (norm_vec_split ..).trans
      have b : ‖(MovingDomain.frame r.y (t, f.M x) -
        MovingDomain.frame (canon r.σ) (t, f.M x)) * H‖ ≤ _ :=
        (r.aft_hem ht hy).size
      have k : z 2 = 1 := by unfold z; rw [edge, f.here.z hx]; exact Pi.single_eq_same ..
      rw [k]
      trop [r.aft_vert ht hy, depthProfile_pos t, b, f.column hx]
    rw [norm_column_V, ← mulVec_mulVec]
    trop [c, depthProfile_floor t, diff]
  refine ⟨low.trans (by tfast), (norm_inverse ?_).trans (by trop [low])⟩
  rw [det_bar, det_mul, l.vol, one_mul]
  exact f.here.unit hx

/-!
## Offers in the rear
-/

abbrev mainFee := boost 0.875

lemma aft_anchor (f : Dock r.σ) (ht : t ∈ J) (hx : x ∈ room) :
    Cheap (depthProfile t) (anchored r.y f.N (t, x)) := by
  obtain ⟨y, hy, rfl⟩ := f.surj hx
  rw [f.anchor_eq hy]
  exact r.aft_port f ht hy

/-- Before rechart: a price including one static shear
suffices for the full inverse. -/
lemma aft_inverse (ht : t ∈ J) (hx : x ∈ room) :
    ‖(MovingDomain.frame r.y (t, x))⁻¹‖ ≤ mainFee * depthProfile t := by
  obtain ⟨f⟩ := dock_exists r.σ
  obtain ⟨y, hy, rfl⟩ := f.surj hx
  let F := MovingDomain.frame r.y (t, f.M y)
  have eq : jac f.M y * Geo.scale (depthProfile t) *
    (bar (depthProfile t) (F * jac f.M y))⁻¹ = F⁻¹ := by
    rw [bar, mul_assoc F, Matrix.mul_inv_rev, ← mul_assoc, mul_nonsing_inv, one_mul]
    rw [det_mul, det_scale, mul_one]
    exact isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [f.here.unit hy]; norm_num))
  change ‖F⁻¹‖ ≤ _
  rw [← eq]
  trop [(r.aft_port f ht hy).2, f.shear_cost hy,
    depthProfile_floor t, norm_scale_le (depthProfile_floor t)]

lemma aft_long (ht : t ∈ J) (hx : x ∈ room) :
    ‖MovingDomain.frame r.y (t, x) * V‖ ≤ mainFee * depthProfile t ^ 2 := by
  have h := r.aft_vert ht hx
  rw [sub_mul] at h
  trop [h, depthProfile_floor t, (canon_split r.σ ht hx).2]

wvariable WindingPlacement.ArcOK

/-- Panel prices for movement. Charge that shear only once
per product in the split fee. -/
lemma aft_panel (ht : t ∈ J) : Panel r t r.y where
  reads _ _ := .rfl
  place := by
    simpa [rearLot, MovingDomain.fibre_prod_of_mem ht] using r.aft.place t
  offers x hx := by
    have lo : scan ≤ fineX := by tfast
    rw [sight]
    split
    · exact (r.aft_written ht hx).mono lo le_rfl
    · exact (r.aft_large ht hx (.inr ⟨by assumption, ht⟩)).mono lo le_rfl
  pays x hx := by
    rw [depth_J r.bounded ht]
    have side : ‖MovingDomain.frame r.y (t, x) * H‖ ≤
      big 350 / depthProfile t := (r.aft_leaf ht hx).head
    have reach := r.aft_long ht hx
    have inv := r.aft_inverse ht hx
    have v : ‖V * (MovingDomain.frame r.y (t, x))⁻¹‖ ≤ big 356 / depthProfile t ^ 2 := by
      rw [← Matrix.norm_transpose, transpose_mul, diag_T, norm_column_V]
      exact (r.aft_leaf ht hx).normal_size.1.trans (by trop [depthProfile_floor t])
    constructor <;> trop [side, reach, inv, v, depthProfile_floor t]

wvariable DipOrder in
lemma aft_offer [Charts] (ht : t ∈ J) (f : Dock r.σ) (e : r.chart = f.N) :
    Offer r t := by
  have d₀ : depth r.i t = depthProfile t := depth_J r.bounded ht
  have dip := (dipped_J r.bounded ht).trans d₀
  have face_eq {x} (hx : x ∈ red) := Geo.reel_congr (r.same_front ht ⟨hx.1, .inl hx.2⟩)
  refine ⟨⟨_, r.aft_panel ht⟩, fun _ hx => r.aft_large ht (r.space hx), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [dip, face_eq hx]
    exact canon_face r.σ ht hx.1
  · intro b x hx
    rw [dip, face_eq hx]
    exact canon_low r.σ ht hx.1 ((le_trans (by tfast) b).trans_eq d₀)
  · intro _ x hx w hw
    rw [dip]
    exact r.aft_arc ht ⟨hx.1, .inl hx.2⟩ hw
  · intro h
    have a : depth r.i dipEnd ≤ depth r.i t := Depth₂.anti r.i h
    rw [depth_split r.bounded, d₀] at a
    exact False.elim (a.not_gt ((d₁_max t).trans_lt (by tfast)))
  · intro x hx _
    rw [d₀, e]
    exact r.aft_anchor f ht (r.space hx)

end Ride

wvariable Playbill.Premiered Playbill.Semiplay in
lemma sidereal_aft (ht : t ∈ J) : Sidereal t := by
  intro x hx y hy move σ τ turn
  have eq (σ) {x} (hx : x ∈ room) : Geo.reel (rawPose σ) (t, x) = Geo.reel (canon σ) (t, x) :=
    Geo.reel_congr ((Ride.raw σ).fare_eq (by nofun) ⟨ht, hx⟩)
  rw [dipped_J nodeV_le ht, depth_J nodeV_le ht, eq _ hx.1, eq _ hy.1]
  exact canon_step ht hx.1 hy.1 move turn

/-!
## Spur offers
-/

lemma Dock.transition (g : Dock σ) (hx : x ∈ room) {d : ℝ}
    (hd : boost 0.29 ≤ d) : ‖mid d (jac g.M x)‖ ≤ 1 := by
  refine norm_mid (by trop [hd]) (fun i hi => ⟨?_, ?_⟩) ⟨?_, ?_⟩
  · exact norm_columns_H.mp (g.here.bill hx) i hi
  · rw [g.here.z hx]
    simp only [asymptoticUnitVec, Pi.single_eq_of_ne (Ne.symm hi), norm_zero]
    trop [hd]
  · trop [g.shear_cost hx, hd]
  · rw [g.here.z hx]; simp [asymptoticUnitVec]

wvariable WindingPlacement.ArcOK Across

namespace RideSpur

variable {r : Ride} {k : ℕ} (f : RideSpur r t k)
include f

/-- Can afford late rechart even on an early leg, when lane depth
is high enough for the shear. -/
lemma later (g : Dock r.σ) {b} (hx : x ∈ room ∩ WindingPlacement.lanes b)
    (hd : boost 0.29 ≤ d₂ b r.i t) :
    Cheap (d₂ b r.i t) (anchored r.y g.N (t, x)) := by
  obtain ⟨y, hy, rfl⟩ := g.surj hx.1
  have m := g.transition hy hd
  have i : ‖(mid _ _)⁻¹‖ ≤ 1 :=
    (norm_inverse (by rw [det_mid]; exact g.here.unit hy)).trans
      ((pow_le_pow_left₀ (norm_nonneg _) m 2).trans (by norm_num))
  rw [g.anchor_eq hy, Cheap, bar_mul, Matrix.mul_inv_rev]
  constructor <;> trop [f.saved hx, m, i]

wvariable LaunchLabels.AddressOK in
lemma offers [Charts] (g : Dock r.σ) (e : r.chart = g.N) : Offer r t where
  panel := ⟨_, f.panel⟩
  large _ hx := f.writing (r.space hx)
  redFace _ hx := (f.face_low hx).weaken (zero_lt_one.trans_le (one_dipped r.bounded _))
    (by tfast)
  low _ _ := f.face_low
  arc h := (h f.deep_here).elim
  prior _ _ hx := ⟨(f.saved hx).1.trans (by tfast), (f.saved hx).2.trans (by tfast)⟩
  anchor x h e₀ := by
    rw [e]
    rcases e₀ with j | b | ⟨ge, a⟩
    · exact (f.spur.before j).elim
    · exact f.later g ⟨r.space h, b⟩ f.base.1
    · have u : d₂ false r.i t = depth r.i t := Depth₂.away r.i t (fun ht => ht.2.not_ge ge)
      exact u ▸ f.later g ⟨r.space h, a⟩ ((f.base.1).trans_eq u.symm)

end RideSpur

wvariable LaunchLabels.AddressOK in
lemma Ride.legacy (r : Ride) : Atlas.Legacy r.dom r.i r.y where
  vortex := by
    rintro ⟨t, x⟩ hx
    by_cases e : t ∈ J
    · change _ ≤ _ / depth _ t
      rw [depth_J r.bounded e]
      exact (r.aft_leaf e (r.space hx)).curl_price
    obtain ⟨_, f⟩ := leg (r.time hx) e
    exact f.curl hx
  close := fun _ hx e => (r.aft_legacy e (r.space hx)).1
  closeDot := fun _ hx e => (r.aft_legacy e (r.space hx)).2

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
