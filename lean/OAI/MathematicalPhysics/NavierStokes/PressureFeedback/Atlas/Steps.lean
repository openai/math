module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Grounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Express
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Poster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Rail
import OAI.Analysis.AsymptoticField.Ratio


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField MovingDomain PressureFeedback PortEnvironment Set Ports
open VorticityClearance SupplementaryPaths
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

set_option autoImplicit false

section
variable [Scale] [p : Params]

section

/-! ## Paying for submotion

Instead of splitting into blocks, pay for depth variation,
using the late chart to tame B, splitting at dip end in A.
See III §RH.l1, especially the start of its earlier-times
argument. Increasing weights fit particularly well with
downstream propagator estimates.
-/

open FinalInsertion.Haul

/-- Cost of chasing a frame through the change of depth units.
It is symmetric; suffices in both time directions. -/
abbrev chase (a b : ℝ) := max ((a / b) ^ 2) ((b / a) ^ 2)

lemma cheap_rel {a b} {A B : AsymptoticMatrix3}
    (ap : 1 ≤ a) (bp : 1 ≤ b) (ha : Cheap a A) (hb : Cheap b B) :
    ‖B * A⁻¹‖ ≤ big 500 ^ 2 * chase a b :=
  (cross_ratio (d := b) (e := a) (by trop [bp]) (by trop [ap]) B A).trans
    (by trop [ha.2, hb.1, ap, bp])

section
wvariable GridOK Depth₂

variable {i : ℕ} (hi : i ∈ Icc nodeV t2.m)
include hi

wvariable HarmonicTransfer.FarApart in
lemma price (t) : weight i t ∈ Icc 1 sketch := by
  have D t := And.intro (one_depth hi.2 t) (depth_vega hi.2 hi.1 t)
  have d t := And.intro (one_dipped hi.2 t) ((dipped_le _ _).trans (D t).2)
  have a : 1 ≤ preTurn i t ∧ preTurn i t ≤ vega := d _
  have b : 1 ≤ midTurn i t ∧ midTurn i t ≤ vega := d _
  rw [weight]
  constructor
  · trop [a, b, D t]
  · trop [a, b, D t, vega_hi]

abbrev ratio (i : ℕ) (s t : 𝓡) := weight i (max s t) / weight i (min s t)

wvariable DipOrder in
/-- This weight pays for depths throughout and dipped depths up
through dip end (after which they agree with depth anyway). -/
lemma paying (s t) :
    1 ≤ ratio i s t ∧
    chase (depth i s) (depth i t) ≤ ratio i s t ∧
    (s ≤ dipEnd → t ≤ dipEnd → chase (dipped i s) (dipped i t) ≤ ratio i s t) := by
  wlog h : s ≤ t generalizing s t
  · rw [ratio, max_comm, min_comm]
    obtain ⟨o, b, a⟩ := this t s (le_of_not_ge h)
    exact ⟨o, (max_comm ..).trans_le b, fun e f => (max_comm ..).trans_le (a f e)⟩
  -- Three monotone factors. Through dip end the dipped depth is
  -- itself proportional to preTurn × midTurn.
  have D := And.intro (Depth₂.anti i h) (one_depth hi.2 t)
  have p : preTurn i t ≤ preTurn i s ∧ 1 ≤ preTurn i t :=
    ⟨Depth₂.down _ (min_le_right ..) (min_le_right ..) (min_le_min h le_rfl),
      one_dipped hi.2 _⟩
  have mid t : max dipTurn (min t dipEnd) ∈ Icc dipTurn dipEnd :=
    ⟨le_max_left .., max_le DipOrder.stop.le (min_le_right ..)⟩
  have m : midTurn i s ≤ midTurn i t ∧ 1 ≤ midTurn i s :=
    ⟨Depth₂.up hi.2 (mid s) (mid t) (max_le_max le_rfl (min_le_min h le_rfl)),
      one_dipped hi.2 _⟩
  have factor t (e : t ≤ dipEnd) :
      dipped i t * dipped i dipTurn = preTurn i t * midTurn i t := by
    rw [preTurn, midTurn, min_eq_left e]
    rcases le_total t dipTurn with l | l
    · rw [min_eq_left l, max_eq_left l]
    · rw [min_eq_right l, max_eq_right l, mul_comm]
  rw [ratio, max_eq_right h, min_eq_left h, weight, weight]
  refine ⟨by trop [D, p, m, vega_lo], by trop [D, p, m, vega_lo], fun e f => ?_⟩
  trop [D, p, m, vega_lo, factor s e, factor t f, one_dipped hi.2 dipTurn]

end

namespace Ride

variable (r : Ride) {x : AsymptoticVector3} {s t : 𝓡}

wvariable GridOK in
lemma good : r.i ∈ Icc nodeV t2.m := ⟨r.launched, r.bounded⟩

wvariable File

lemma anchor_ok (h : (t, x) ∈ r.dom) :
    LateAnchor t x → Cheap (depth r.i t) (anchored r.y r.chart (t, x)) :=
  (File.offers r _ (r.time h)).anchor _ h

wvariable HarmonicTransfer.FarApart GridOK Depth₂

/-- Compare frames whenever the late chart works for both, at one
price in depth ratio. -/
lemma anchored_arc (hx : x ∈ room ∩ WindingPlacement.active) (hs : s ∈ r.clock) (ht : t ∈ r.clock)
    (a : LateAnchor s x) (b : LateAnchor t x) :
    ‖FinalInsertion.Haul.arc (roll r.y x) s t‖ ≤ big 500 ^ 2 * chase (depth r.i s) (depth r.i t) := by
  have unit : IsUnit (jac r.chart x).det := by
    have g : Near r.chart := (File.canvas _).toNear
    exact isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by trop [g.density x hx.1]))
  rw [FinalInsertion.Haul.arc, ← ratio_cancel_inv _ _ unit]
  exact cheap_rel (one_depth r.bounded _) (one_depth r.bounded _)
    (r.anchor_ok (r.admit hs hx) a) (r.anchor_ok (r.admit ht hx) b)

wvariable DipOrder Manifest

/-- Before dip end in A we have direct frame estimates with dipped
depth. Else we use the preceding estimate with undipped depth. This
may involve a split at dip end. -/
lemma rate (hx : x ∈ room ∩ WindingPlacement.active) :
    Afford r.clock (weight r.i) (big 501) (roll r.y x) := by
  have piece s t (hs : s ∈ r.clock) (ht : t ∈ r.clock)
      (e : s ≤ dipEnd ∧ t ≤ dipEnd ∨ dipEnd ≤ s ∧ dipEnd ≤ t) :
      ‖FinalInsertion.Haul.arc (roll r.y x) s t‖ ≤ big 500 ^ 2 * ratio r.i s t := by
    have p := paying r.good s t
    have both a b := (r.anchored_arc hx hs ht a b).trans
      (mul_le_mul_of_nonneg_left p.2.1 (sq_nonneg _))
    rcases hx.2 with red | blue
    · rcases e with u | v
      · exact (cheap_rel (one_dipped r.bounded _) (one_dipped r.bounded _)
          ((File.offers r _ hs).prior u.1 _ ⟨hx.1, red⟩)
          ((File.offers r _ ht).prior u.2 _ ⟨hx.1, red⟩)).trans
            (mul_le_mul_of_nonneg_left (p.2.2 u.1 u.2) (sq_nonneg _))
      · exact both (.inr (.inr ⟨v.1, red⟩)) (.inr (.inr ⟨v.2, red⟩))
    · exact both (.inr (.inl blue)) (.inr (.inl blue))
  -- The relative frames multiply; so do the weight ratios.
  intro s hs t ht
  obtain ⟨u, h, a, b⟩ := split dipEnd s t
  have m := (LaunchDepth.Track.ord_screen t2 _).uIcc_subset hs ht h
  have unit : IsUnit (roll r.y x u).det := by rw [roll, r.vol (r.admit m hx)]; exact isUnit_one
  have e : FinalInsertion.Haul.arc (roll r.y x) u t * FinalInsertion.Haul.arc (roll r.y x) s u =
      FinalInsertion.Haul.arc (roll r.y x) s t := by
    unfold FinalInsertion.Haul.arc
    rw [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ unit]
  rw [← e, ← ratio_chain _ h (zero_lt_one.trans_le (price r.good u).1).ne']
  trop [piece s u hs m a, piece u t m ht b, (paying r.good s u).1, (paying r.good u t).1]
where
  split (m s t : 𝓡) : ∃ u ∈ uIcc s t,
      (s ≤ m ∧ u ≤ m ∨ m ≤ s ∧ m ≤ u) ∧ (u ≤ m ∧ t ≤ m ∨ m ≤ u ∧ m ≤ t) := by
    rcases le_total s m with a | a <;> rcases le_total t m with b | b
    · exact ⟨s, left_mem_uIcc, .inl ⟨a, a⟩, .inl ⟨a, b⟩⟩
    · exact ⟨m, mem_uIcc.mpr (.inl ⟨a, b⟩), .inl ⟨a, le_rfl⟩, .inr ⟨le_rfl, b⟩⟩
    · exact ⟨m, mem_uIcc.mpr (.inr ⟨b, a⟩), .inr ⟨a, le_rfl⟩, .inl ⟨le_rfl, b⟩⟩
    · exact ⟨s, left_mem_uIcc, .inr ⟨a, a⟩, .inr ⟨a, b⟩⟩

wvariable Depth₁ in
lemma moor : Moor r.dom r.i r.y r.chart where
  toCanvas := File.canvas _
  anchor q := r.anchor_ok (t := q.1) (x := q.2)
  rate _ := r.rate
  blueRate _ hx s hs t ht := by
    apply (r.anchored_arc ⟨hx.1, .inr hx.2⟩ hs ht (.inr (.inl hx.2))
      (.inr (.inl hx.2))).trans
    have p := one_depth r.bounded s
    have q := one_depth r.bounded t
    rcases le_total s t with l | l
    · rw [max_eq_right l, min_eq_left l]; trop [p, q, Depth₂.anti r.i l]
    · rw [max_eq_left l, min_eq_right l]; trop [p, q, Depth₂.anti r.i l]
  lateRate _ hx s hs t ht := by
    have a := tail_B r.bounded hs.1.1 hs.2
    have b := tail_B r.bounded ht.1.1 ht.2
    exact (r.anchored_arc hx hs.1 ht.1 (.inl a.1) (.inl b.1)).trans (by
      trop [one_depth r.bounded s, one_depth r.bounded t, a.2, b.2])
  price := price r.good
  mono s t l := by
    have := (paying r.good s t).1
    rw [ratio, max_eq_right l, min_eq_left l] at this
    exact (one_le_div (zero_lt_one.trans_le (price r.good s).1)).mp this

end Ride

end

/-!
## Issuing ride manifests

Translate from the tracks: find the spur (an early leg)
and read our rides locally, rear or early, via whole-room
motions — see `Manifest`.
-/

namespace Book

wvariable Depth₂ Itinerary in
lemma seek {i t} (hi : i ≤ t2.m) (ht : t ∈ (LaunchDepth.Track.screen t2) i)
    (he : t ∉ J) : ∃ k, Spur i k t := by
  obtain ⟨⟨k, a, b⟩, w⟩ := mem_iUnion.mp
    (Lap.cover hi (((Itinerary.cover hi).subset ht).resolve_right he))
  change t ∈ VorticityClearance.lap i k at w
  refine ⟨k, he, a, b, w, Lap.row b w, fun l => ?_, fun hk => ?_⟩
  · rcases a.eq_or_lt with rfl | ak
    · rfl
    exact ((Depth₂.line l).same a b (passage.patch_suffix ak w.1)).symm
  · exact (passage.leg hk).subset (Roll.patch_piece w.1)

wvariable GridOK Across

lemma enters {x} (hx : x ∈ room) : (Rough.rotor t2.m).send x ∈ room :=
  ((Across.bearing nodeV_le le_rfl).stays Across.range).mapsTo hx

wvariable Clearances

lemma rear (r : Ride) :
    EqOn r.y (VV.relabel (r.q t2.m) (canon r.σ)) rearLot := by
  cases r with
  | raw | park => exact Clearances.late _ _
  | rough =>
    intro z hz
    have t : z.1 ∈ passage.patch nodeV t2.m :=
      Roll.mem_patch (passage.station.symm.subset (J_screen le_rfl hz.1)) (neck_J hz.1)
    exact (Across.station ⟨t, hz.2⟩).trans (Clearances.late _ _ ⟨hz.1, enters hz.2⟩)

open scoped Topology

wvariable YardLaws Itinerary Booth

lemma read {r : Ride} {t k} (h : Spur r.i k t) (x) (hx : (t, x) ∈ r.dom) :
    r.y =ᶠ[𝓝 (t, x)] VV.relabel (r.q k) (row r.σ k) := by
  have m := r.space hx
  have u := Lap.op r.i k
  have n := (u.prod room_open).isOpen.mem_nhds
    (show (t, x) ∈ VorticityClearance.lap r.i k ×ˢ room from ⟨h.patch, m⟩)
  cases r with
  | park a =>
    obtain rfl : k = t2.m := h.leg.antisymm h.seek
    filter_upwards [n] with p hp
    exact Clearances.parking _ ⟨Lap.row le_rfl hp.1, hp.2⟩
  | raw a =>
    have f : x ∈ front := ⟨m, hx.2.2.resolve_left (fun e =>
      h.before (Itinerary.full_back ⟨hx.1.1, e⟩))⟩
    exact (Clearances.patch a h.seek h.leg).eventuallyEq_of_mem
      ((u.prod Booth.front_open).isOpen.mem_nhds ⟨h.patch, f⟩)
  | rough =>
    filter_upwards [n] with p hp
    rcases h.leg.lt_or_eq with hk | rfl
    · exact Across.leg h.seek hk ⟨hp.1.1, hp.2⟩
    exact (Across.station ⟨hp.1.1, hp.2⟩).trans
      (Clearances.parking _ ⟨Lap.row le_rfl hp.1, enters hp.2⟩)

wvariable Depth₂ Vanguard Bonded in
lemma lend : Manifest where
  euler
    | .park a => (Clearances.parkTour a).euler
    | .raw a => Vanguard.law a
    | .rough => Across.run.euler
  cage
    | .park a => (Clearances.parkTour a).size
    | .raw a => Vanguard.size a
    | .rough => Across.run.size
  cauchy
    | .park a => (Clearances.parkTour a).cauchy (LaunchDepth.Track.ord_screen t2 _)
    | .raw a => Vanguard.cauchy a
    | .rough => Across.run.cauchy (LaunchDepth.Track.ord_screen t2 _)
  wick σ _ b := Sloop.spark_lanes ((Bonded.valid σ).seal.curl b)
  seek := seek
  rear := rear
  read := read

end Book

section

/-!
## Temporal reboot
-/

open Repinning
wvariable HarmonicTransfer.FarApart GridOK

namespace Dawn

wvariable Calendar HarmonicTransfer.BufferedCylinder.Dates in
lemma span (t) : breadth t ≤ Launch.Strip.dial.span t := by
  apply le_trans _ (Launch.Strip.dial_ok.base_le_span _)
  simp [Dial.base, Launch.dial, Launch.shade, Launch.light]
  trop [reach_pos t]

wvariable Depth₂ Manifest Itinerary ReferenceMotion.Plate.Clear

variable (r : Ride) (leg : Atlas.Legacy r.dom r.i r.y)
include leg

lemma safe {q} (h : q ∈ r.dom) : Safe q.1 (r.y q) := by
  by_cases ht : q.1 ∈ J
  · have a := ReferenceMotion.Plate.Clear.label (Nat.zero_le _) _ ht _
      (yard8_band (r.space h))
    exact a.near ((leg.close q h ht).trans (by trop [one_depth r.bounded q.1]))
  · have b := Manifest.cage r q h
    exact Itinerary.safe r.bounded _
      (((Itinerary.cover r.bounded).subset (r.time h)).resolve_right ht) _ b

wvariable Calendar HarmonicTransfer.BufferedCylinder.Dates
  Routes Depth₁ Repinning.Weather Bonded Geo.RebootTheory in
/-- Relight on the fiber of each time, using its weather
on a short time band and the Legacy vortex price. In the
second invocation, `deep` gives us both the larger width
of the prefix weather and a low vorticity bill. -/
lemma awake : Dawn r.dom r.i r.y where
  through t ht := by
    have lap {s} (h : s ∈ Metric.ball t (breadth t)) :=
      breadth_tick ht.1 (mem_ball_iff_norm.mp h).le
    refine Geo.relight (Manifest.euler r) (fair r).toTemperate (big 355)
      (breadth_pos _) (by tfast) ((breadth_bound ht.1).trans (by tfast))
      (by tfast) (by tfast) (by tfast)
      (fun _ h => r.same_fibre ht (lap h)
        (((mem_ball_iff_norm.mp h).trans_le (breadth_bound ht.1)).trans (by tfast))) ?_
    intro q h a
    refine ⟨(lap a).breadth_eq.symm.trans_le (span _), fun z hz => ⟨?_, (r.time h).2⟩,
      rfl, (Manifest.cage r _ h).trans (by tfast),
      (leg.vortex _ h).trans (by trop [one_depth r.bounded q.1])⟩
    exact ((safe r leg h).near (hz.le.trans (by tfast))).in_region (r.time h).1
  low t ht d := by
    have lap {s} (h : s ∈ Metric.ball t (small 208)⁻¹) :=
      deep_tick r.bounded ht.1 d (mem_ball_iff_norm.mp h).le
    refine Geo.relight (Manifest.euler r) (mild r) clear
      (inv_pos.mpr (Real.exp_pos _)) (by tfast) (by tfast)
      (by tfast) le_rfl (by tfast)
      (fun _ h => r.same_fibre ht (lap h) (mem_ball_iff_norm.mp h)) ?_
    intro q h a
    have e : deep r.i q.1 := by
      rw [deep, (lap a).depth_eq r.bounded]
      exact d
    have m := Manifest.cage r _ h
    have c := r.time h
    have py := deep_prefix r.bounded c.1 e
    refine ⟨by tfast, fun z hz => ⟨⟨c.1, ?_, fun ge => ((prefix_one py).not_ge ge).elim⟩,
      c.2, py⟩, rfl, m.trans (by tfast), (leg.vortex _ h).trans (by trop [e])⟩
    change ‖z‖ ≤ 1
    trop [m, hz]

end Dawn

end

/-!
## Cashier
-/

wvariable HarmonicTransfer.FarApart GridOK Calendar
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂ DipOrder YardLaws
  Manifest WindingPlacement.ArcOK File Geo.CollarTheory

namespace Ride

lemma packet (r : Ride) : Packet r.dom r.i r.y r.chart r.b where
  legacy := File.legacy r
  dawn := File.dawn r
  glass := r.glazed
  flag := r.flag
  moor := r.moor
  spin _ := r.spin
  cauchy := Manifest.cauchy r
  level _ _ := spin_up _ _

wvariable LightUp Itinerary in
lemma premiums : Premium where
  raw σ := (Ride.raw σ).packet
  short := (park 0).packet
  rough := Ride.rough.packet
  roomy σ q hx ht := by
    let r := Ride.raw σ
    rw [← r.roof_height q.1 (after_t2 r.bounded (neck_J ht))]
    exact r.large hx (.inr ⟨by nofun, ht⟩)
  sunny := sunny_raw
  wide := Atlas.wide
  ink _ hx ha := ((park 0).large hx (.inl ha)).mono le_rfl (by rw [park_height]; tfast)
  strong := strong_short

end Ride

end

/-- Our main step. Buy the geometric packages for cleared motions. -/
theorem opening [NearlyInternal.ColKernelTheory] [Geo.SpanTheory]
    [Geo.RebootTheory] [Geo.CollarTheory] : WStep
    (HarmonicTransfer.FarApart GridOK Calendar Routes
      HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂ DipOrder YardLaws
      Playbill.Premiered Playbill.Semiplay Geo.Final.Premium Accepted Bonded Clearances
      Warped Repinning.Weather WindingPlacement.ArcOK
        LaunchLabels.AddressOK Across Vanguard Itinerary Booth
      ReferenceMotion.Plate.Clear LightUp)
    (Charts Poster Safety Lateral : Premium) := by
  filter_upwards
  intros
  have := Book.lend
  let d : ∀ σ, Dock σ := fun σ => Classical.choice (dock_exists σ)
  let : Charts := ⟨fun σ => (d σ).N⟩
  have : File := {
    canvas := fun σ => (d σ).canvas
    offers := by
      intro r t ht
      by_cases j : t ∈ J
      · exact r.aft_offer j (d _) rfl
      obtain ⟨k, f⟩ := leg ht j
      exact f.offers (d _) rfl
    sidereal := by
      intro t ht
      by_cases j : t ∈ J
      · exact sidereal_aft j
      · exact sidereal_early ht j
    legacy := Ride.legacy
    dawn := fun r => Dawn.awake r r.legacy
  }
  refine ⟨‹Charts›, ?_, ⟨Dawn.safe .rough (File.legacy _)⟩, parallaxis, Ride.premiums⟩
  -- Poster.
  refine ⟨(prev_move 0).reg, fun ht hx => ht.proxy 0 hx,
    fun ht h => (Ride.raw 0).stamp (by nofun) ht ((Ride.raw 0).space h), ?_⟩
  change Pairing (late _ (d 0).N) _
  unfold late
  rw [(d 0).inverse]
  exact Ride.rough.pairing (d 0)

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
