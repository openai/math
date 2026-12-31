module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Reading
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
public import OAI.Analysis.AsymptoticField.MotionOperators


open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters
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

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [IsUltrametricDist E]

/-- Gauss principle for product prices. We have the same bound
when testing the two factors at *different* points of the disc
(here just need second point at center).
Indeed if one factor gets large it is also large at a subsequence
of unit nodes (after rescaling), so the other one is small there
and thus small throughout. -/
lemma mixed {f g : 𝓡 → E} (hf : Disc f) (hg : Disc g)
    {c : ℝ} (price : ∀ z, ‖z‖ < 1 → ‖f z‖ * ‖g z‖ ≤ c) {x} (hx : ‖x‖ < 1) :
    ‖f x‖ * ‖g 0‖ ≤ c := by
  by_contra! h
  have hc : 0 ≤ c := (by positivity : 0 ≤ ‖f x‖ * ‖g x‖).trans (price x hx)
  obtain ⟨r, lo, hi⟩ := exists_between (show c / ‖g 0‖ < ‖f x‖ by trop [hc, h])
  obtain ⟨u, n⟩ := InfResidue.nodes (K := 𝓡)
  have k : {i | r < ‖f (x * u i)‖}.Infinite := by
    intro a
    let p := Set.Infinite.natEmbedding _ a.infinite_compl
    have b := (hf x hx).norm_le (n.comp (Subtype.val_injective.comp p.injective))
      (fun i => le_of_not_gt (p i).property) norm_one.le
    exact hi.not_ge (by simpa using b)
  let p := Set.Infinite.natEmbedding _ k
  have b : ‖g (x * 0)‖ ≤ c / r := by
    refine (hg x hx).norm_le (n.comp (Subtype.val_injective.comp p.injective)) (fun i => ?_)
      (by simp)
    change ‖g (x * u (p i))‖ ≤ _
    trop [lo, h, hc, show r < ‖f (x * u (p i))‖ from (p i).property,
      price _ (BDisc.norm_rescale hx (n.norm_le (p i)))]
  rw [mul_zero] at b
  trop [h, lo, hc, b]

end

variable [p : Params]

variable {t : 𝓡} {x y v : AsymptoticVector3}

wvariable File in
/-- The active position widths. -/
lemma Ride.large (r : Ride) (hx : (t, x) ∈ r.dom)
    (hw : x ∈ WindingPlacement.active ∨ r ≠ .rough ∧ t ∈ J) :
    Written r.y (t, x) fineX (r.height t) :=
  (File.offers r t (r.time hx)).large x hx hw

section

/-!
## Heterogeneous working prices
-/

wvariable HarmonicTransfer.FarApart GridOK Depth₂
variable {r : Ride}

abbrev brake := boost (-0.887)
abbrev toll := boost (-0.978)

/-- The shift allowance used by a panel. -/
structure Fitting (r : Ride) (t : 𝓡) (v : AsymptoticVector3) : Prop where
  small : ‖v‖ ≤ toll
  z : ‖v 2‖ ≤ min (brake * r.sight t) (boost (-2) / (depth r.i t) ^ 3)

lemma Fitting.glass (hv : v ∈ glass) : Fitting r t v := by
  have hd := depth_vega r.bounded r.launched t
  have e : glassZ = (vega ^ (3.3 : ℝ))⁻¹ := rfl
  refine ⟨?_, ?_⟩
  · rw [norm_asymptoticVector3]
    trop [e, vega_lo, hv.1, hv.2]
  · apply le_min <;> trop [e, vega_lo, hv.2, hd, one_depth r.bounded t, r.heights t]

lemma Fitting.remit (hv : Fitting r t v) : Remit v := by
  have k := (le_min_iff.mp hv.z).1
  constructor <;> trop [hv.small, k, r.view t]

/-!
## Glass payments
-/

wvariable HarmonicTransfer.Material.Farm LaunchLabels.Address Cleared Rough
variable {Z : Pose}

lemma Panel.size (p : Panel r t Z) (hx : x ∈ room) :
    Size (MovingDomain.frame Z (t, x)) (depth r.i t) := by
  have f := p.pays _ hx
  have hl := one_depth r.bounded t
  constructor
  · rw [norm_split]
    trop [f.side, f.reach, hl, depth_vega r.bounded r.launched t, vega_lo, vega_hi]
  · exact norm_columns_H.mp (f.side.trans (by trop [hl]))
  · intro j hj
    rw [← norm_column_V, ← Matrix.norm_transpose, Matrix.transpose_mul,
      diag_T, Matrix.transpose_transpose]
    have k : ‖MovingDomain.frame Z (t, x) *ᵥ asymptoticUnitVec j‖ ≤
      ‖MovingDomain.frame Z (t, x) * H‖ :=
      norm_columns_H.mp le_rfl j hj
    trop [k, f.shear]
  · rw [norm_split]
    trop [f.side, f.reach, hl]

wvariable YardLaws

/-- With fitting the panel pays the Fee, even at points in the room
outside the ride proper. -/
lemma Panel.fee (p : Panel r t Z) (hx : x ∈ room) (hv : Fitting r t v) : Fee Z t x v := by
  -- The frame is analytic on a larger disc.
  have e : v ∈ WindingPlacement.window (brake * scan) (brake * r.sight t) :=
    ⟨(norm_hor_le v).trans (hv.small.trans (by tfast)), (le_min_iff.mp hv.z).1⟩
  obtain ⟨s, u, wu, sn, su⟩ := window_expand (by tfast) e
  have here z (hz : ‖z‖ < 1) :=
    (remit_window (WindingPlacement.window_unit wu hz.le) (by tfast) (r.view t).2).room hx
  let F (z : 𝓡) := MovingDomain.frame Z (t, x + z • u)
  have vol z (hz : ‖z‖ < 1) : (F z).det = 1 := p.place.vol _ (here z hz)
  have zero : ‖(0 : 𝓡)‖ < 1 := by simp
  have f : Disc F :=
    (BDisc.of_cjet_line room_open.isOpen (p.place.reg.jacobianWithin_univ room_open.isOpen)
      (fun y hy => grid_freeze (grid_frame (p.offers _ hy).position
        (r.view t).1 ((r.view t).2.le.trans (by tfast)) le_rfl)) wu here).disc
  have g := f.matInv_of_norm_le fun z hz => by rw [vol z hz, vol 0 zero]
  let G := (F 0)⁻¹
  have f0 : F 0 = MovingDomain.frame Z (t, x) := by simp [F]
  have side z (hz : ‖z‖ < 1) : ‖F z * H‖ * ‖G‖ ≤ chits :=
    mixed (f.matMul (.const H)) g (fun _ h => (p.pays _ (here _ h)).side_pair) hz

  -- The price extends across the disc, still against G.
  have pair : BDisc (fun z => F z * G) chits := by
    refine (f.matMul (.const G)).bdisc fun z hz => (norm_mul_split ..).trans (max_le ?_ ?_)
    · trop [side z hz]
    · exact mixed (f.matMul (.const V)) ((Disc.const V).matMul g)
        (fun _ h => (p.pays _ (here _ h)).reach_pair) hz

  -- Now the position price, also against G.
  have det : G.det = 1 := by rw [Matrix.det_nonsing_inv, vol 0 zero, Ring.inverse_one]
  have gi : 1 ≤ ‖G‖ := by trop [congrArg norm det]
  have slip : ‖Z (t, x + v) - Z (t, x)‖ ≤ boost (-0.01) / ‖G‖ := by
    refine segment p.place.reg room_open.isOpen ?_
    intro z hz
    have k : ‖z * s‖ < 1 := by trop [hz, sn]
    rw [← su, smul_smul, su] -- change endpoint
    refine ⟨here _ k, ?_⟩
    rw [← jacobianWithin_mulVec]
    refine (norm_vec_split (F _) v).trans (max_le ?_ ?_)
    · trop [side _ k, gi, hv.small]
    · have reach : ‖F (z * s) * V‖ ≤ _ := (p.pays _ (here _ k)).reach
      have cost : ‖G‖ ≤ _ := (p.pays _ (here _ zero)).inverse
      trop [one_depth r.bounded t, gi, reach, cost, (le_min_iff.mp hv.z).2]
  constructor
  · have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
    have a := pair.norm_sub_le (show ‖s‖ < 1 by trop [sn]) zero
    have eq : F 0 * G = 1 := mul_inv_of_det_one (vol 0 zero)
    have e : F s = MovingDomain.frame Z (t, x + v) := by rw [← su]
    rw [eq, e, sub_zero, sn] at a
    rw [← f0]
    exact a.trans (by tfast)
  · trop [slip, gi]
  · rw [← f0]
    trop [slip, gi]

wvariable Geo.CollarTheory in
/-- The room buffer and the frame-relative bounds pay for pairs. -/
lemma Panel.joint (p : Panel r t Z) (hx : x ∈ room) (hy : y ∈ room)
    (hv : Fitting r t v) : Joint Z t x y v := by
  let f (x : AsymptoticVector3) := MovingDomain.freeze Z t (x + v)
  have reg : RegularOn f room :=
    p.place.reg.comp (RegularOn.id.add (.const v)) (fun _ h => hv.remit.room h)
  have pairs : Geo.PairBound room (MovingDomain.freeze Z t) (f - MovingDomain.freeze Z t) 1 := by
    refine Geo.CollarTheory.cutoff (r := (big 281)⁻¹) (A := 1)
      (by tfast) zero_le_one (by simp) p.place.toIsChange ?_
      (reg.sub p.place.reg) ?_ ?_
    · intro a ha b hb
      rw [Matrix.one_mulVec] at hb
      exact YardLaws.stable ha (hb.le.trans (by tfast))
    · intro a ha
      have nh := room_open.isOpen.mem_nhds ha
      rw [jacobianWithin_sub (reg.diff.differentiableAt nh) (p.place.reg.diff.differentiableAt nh),
        jacobianWithin_comp_add_right, sub_mul, mul_inv_of_det_one (p.place.vol a ha)]
      exact (p.fee ha hv).relative.trans (by tfast)
    · intro a ha
      rw [one_mul]
      exact (p.fee ha hv).recoil.trans (by tfast)
  have k := pairs x hx y hy
  rw [one_mul] at k
  unfold Joint
  rw [sub_sub_sub_comm]
  exact k

wvariable File WindingPlacement.ArcOK

lemma Ride.fee (r : Ride) (hx : (t, x) ∈ r.dom)
    (hv : Fitting r t v) : Fee r.y t x v := by
  obtain ⟨Z, p⟩ := (File.offers r t (r.time hx)).panel
  have e := p.reads _ hx
  have f := p.reads _ (hv.remit.shift hx)
  have paid := p.fee (r.space hx) hv
  constructor
  · rw [MovingDomain.frame_congr e, MovingDomain.frame_congr f]; exact paid.relative
  · rw [e.self_of_nhds, f.self_of_nhds]; exact paid.displacement
  · rw [MovingDomain.frame_congr e, e.self_of_nhds, f.self_of_nhds]; exact paid.recoil

wvariable Geo.CollarTheory

lemma Ride.joint (r : Ride) (hx : (t, x) ∈ r.dom) (hy : (t, y) ∈ r.dom)
    (hv : Fitting r t v) : Joint r.y t x y v := by
  obtain ⟨Z, p⟩ := (File.offers r t (r.time hx)).panel
  unfold Joint
  rw [(p.reads _ hx).self_of_nhds, (p.reads _ hy).self_of_nhds,
    (p.reads _ (hv.remit.shift hx)).self_of_nhds, (p.reads _ (hv.remit.shift hy)).self_of_nhds]
  exact p.joint (r.space hx) (r.space hy) hv

lemma Ride.glazed (r : Ride) : Glass r.dom r.i r.y where
  size := by
    rintro ⟨t, x⟩ hx
    obtain ⟨Z, p⟩ := (File.offers r t (r.time hx)).panel
    rw [MovingDomain.frame_congr (p.reads _ hx)]
    exact p.size (r.space hx)
  paper := by
    rintro ⟨t, x⟩ hx
    obtain ⟨Z, p⟩ := (File.offers r t (r.time hx)).panel
    exact ((p.offers x (r.space hx)).congr (p.reads _ hx)).mono (by tfast) (r.heights t).2.1
  fee hx hv := r.fee hx (.glass hv)
  joint hx hy hv := r.joint hx hy (.glass hv)

end

section

/-!
## Paying for sunlight

The solar widths use `Era.cap`, a price (so actual width is the inverse).
The early case, potentially asking for more than `Fitting`, uses separate sharper estimates.
-/

wvariable HarmonicTransfer.FarApart GridOK in
/-- A uniform lower bound on this price. -/
lemma sun_cap (t : 𝓡) : vega ^ 2 ≤ Era.cap t := by
  rw [Era.cap]
  split
  · exact le_refl _
  · unfold Era.small
    trop [vega_lo]

wvariable HarmonicTransfer.FarApart GridOK Depth₂ in
lemma suffix_fit (σ) (ht : t ∈ (LaunchDepth.Track.suffixBand t2) t2.m) (hv : v ∈ sunnyShift t) :
    Fitting (.raw σ) t v := by
  refine ⟨hv.1, ?_⟩
  have h := (Ride.raw σ).bounded
  rw [Ride.sight, ite_eq_right (by simp), (Ride.raw σ).roof_height t (after_t2 h ht)]
  apply le_min <;> trop [vega_lo, hv.2, sun_cap t, one_depth h t, after_t2 h ht]

wvariable LightUp in
lemma early_sharp (σ) (ht : t ∉ (LaunchDepth.Track.suffixBand t2) t2.m)
    (hx : (t, x) ∈ Launch.K.domain) :
    Sharpened (rawPose σ) t (Era.cap t) := by
  refine LightUp.path σ t ⟨hx.1, ?_⟩
  exact toGate.mpr (.le (le_of_not_ge (fun h => ht (suffixBand.mpr (.le h)))))

wvariable HarmonicTransfer.Material.Farm LaunchLabels.Address Itinerary

lemma full_time (hx : (t, x) ∈ Launch.K.domain) : t ∈ J ∨ x ∈ front :=
  hx.2.2.imp (fun h => Itinerary.full_back ⟨hx.1.1, h⟩) (fun h => ⟨hx.2.1, h⟩)

wvariable GridOK

lemma early_front (ht : t ∉ (LaunchDepth.Track.suffixBand t2) t2.m)
    (hx : (t, x) ∈ Launch.K.domain) : x ∈ front :=
  (full_time hx).resolve_left (fun h => ht (neck_J h))

wvariable HarmonicTransfer.FarApart

wvariable Depth₂ File in
lemma suffix_write (σ) (ht : t ∈ (LaunchDepth.Track.suffixBand t2) t2.m)
    (hx : (t, x) ∈ Launch.K.domain) :
    Written (rawPose σ) (t, x) fineX (Era.cap t)⁻¹ := by
  have k := after_t2 (Ride.raw σ).bounded ht
  have a := (Ride.raw σ).large hx ((full_time hx).symm.imp And.right (fun h => ⟨by simp, h⟩))
  rw [(Ride.raw σ).roof_height t k] at a
  exact a.mono le_rfl (by trop [vega_lo, sun_cap t])

wvariable LightUp

lemma early_write (σ) (ht : t ∉ (LaunchDepth.Track.suffixBand t2) t2.m)
    (hx : (t, x) ∈ Launch.K.domain) :
    Written (rawPose σ) (t, x) fineX (Era.cap t)⁻¹ := by
  refine write hx.1.1 (by tfast) (by trop [vega_lo, sun_cap t]) ?_
  refine ((early_sharp σ ht hx).jet (early_front ht hx)).mono_set
    (prod_mono ?_ (WindingPlacement.window_mono (by tfast) le_rfl))
  exact fun _ h => le_trans h (show _ ≤ Real.exp (-p.S 209.5) by tfast)

wvariable Depth₂ File WindingPlacement.ArcOK YardLaws Geo.CollarTheory

lemma sunny_raw (σ) : Sunny (rawPose σ) where
  ink := by
    rintro ⟨t, x⟩ hx
    by_cases ht : t ∈ (LaunchDepth.Track.suffixBand t2) t2.m
    · exact suffix_write σ ht hx
    · exact early_write σ ht hx
  joint {t x y v} hx hy hv := by
    by_cases ht : t ∈ (LaunchDepth.Track.suffixBand t2) t2.m
    · exact (Ride.raw σ).joint hx hy (suffix_fit σ ht hv)
    · exact (early_sharp σ ht hx).stable (early_front ht hx) (early_front ht hy) v
        (((norm_hor_le _).trans hv.1).trans_lt (by tfast)) hv.2

end

/-! ## Relaying through a quiet lane -/

namespace Ride

variable (r : Ride)

wvariable HarmonicTransfer.FarApart GridOK Depth₂ Calendar HarmonicTransfer.BufferedCylinder.Dates in
lemma stride (ht : t ∈ r.clock) {w} (hw : w ∈ strip_width t) (z) (hz : z ∈ MovingDomain.slit) :
    t + z * w ∈ r.clock ∧ (deep r.i t → deep r.i (t + z * w)) := by
  have e : ‖(t + z * w) - t‖ ≤ ‖w‖ := by
    rw [add_sub_cancel_left]
    trop [MovingDomain.norm_le_of_slit hz]
  have k := strip_tick ht.1 hw e
  refine ⟨k.screen r.bounded ht, ?_⟩
  rw [deep, deep, k.depth_eq r.bounded]
  exact id

wvariable File in
lemma blade (ht : t ∈ r.clock) (hx : x ∈ red) :
    Face (dipped r.i t) bladePrice (Geo.reel r.y (t, x)) :=
  (File.offers r t ht).redFace x hx

wvariable Manifest

lemma face_reg : RegularOn (Geo.reel r.y) r.dom :=
  (r.move.reg.frame r.op.isOpen).prod (r.move.reg_dot.frame r.op.isOpen)

lemma runs (hx : x ∈ red) : LeadingFrame.Runs r.clock (path r.y x) where
  reg := r.face_reg.comp (RegularOn.id.prod (.const _)) (fun _ ht => r.admitRed ht hx)
  det _ ht := r.vol (r.admitRed ht hx)
  deriv t ht := by
    have h := r.move.regAt (r.admitRed ht hx)
    have g := h.frame.hasDerivAt_dot
    rw [MovingDomain.dot_frame h] at g
    exact g

lemma strain_reg (hx : x ∈ red) :
    RegularOn (fun t => LeadingFrame.A (Geo.reel r.y (t, x))) r.clock :=
  r.move.reg_strainY.comp (RegularOn.id.prod (.const _)) (fun _ ht => r.admitRed ht hx)

wvariable WindingPlacement.ArcOK

lemma quiet (hx : x ∈ red) : r.b x = 0 := by
  by_contra bad
  exact Set.disjoint_left.mp WindingPlacement.ArcOK.disjoint hx.2 (Manifest.wick _ _ bad)

/-- Here we can use the actual strain, which is vacuum. -/
lemma poise (ht : t ∈ r.clock) (hx : x ∈ red) : Poise (Geo.reel r.y (t, x)) := by
  have h := r.admitRed ht hx
  refine ⟨r.vol h, ⟨?_, r.trace h⟩, by rw [LeadingFrame.A_frame]; exact r.vol h⟩
  let A := LeadingFrame.A (Geo.reel r.y (t, x))
  have k : axial A = 0 :=
    (Manifest.cauchy r _ h).trans (by rw [r.quiet hx, Matrix.mulVec_zero])
  exact (axial_eq_zero _).mp k

wvariable HarmonicTransfer.FarApart GridOK Depth₂ File

lemma notice (ht : t ∈ r.clock) (hx : x ∈ red) :
    Notice (dipped r.i t) (big 351) (Geo.reel r.y (t, x)) :=
  (r.blade ht hx).notice (r.poise ht hx)
    (zero_lt_one.trans_le (one_dipped r.bounded t)) (by tfast) (by tfast)

wvariable YardLaws Geo.CollarTheory in
lemma low_frame (ht : t ∈ r.clock) (hx : x ∈ red) (d : deep r.i t) :
    JetBound {s | ‖s‖ ≤ (small 208)⁻¹} (fun s => MovingDomain.frame r.y (s, x)) t sketch := by
  have h := r.admitRed ht hx
  have j := (File.dawn r).low t ht d
  exact (j.frame h (r.vol h)).mono (r.glazed.size _ h).coarse

wvariable Calendar HarmonicTransfer.BufferedCylinder.Dates

/-- Nondeep: cover the costs with `Cover.air`. -/
lemma covered (ht : t ∈ r.clock) (hx : x ∈ red) (d : ¬ deep r.i t)
    {w} (hw : w ∈ strip_width t) :
    LeadingFrame.Air (LeadingFrame.ray (path r.y x) t w) (big 351) := by
  have c := (File.offers r t ht).arc d x hx w hw
  have cost : LeadingFrame.Air (LeadingFrame.ray (path r.y x) t w) (bladePrice ^ 3) := by
    refine c.air (w := w) (zero_lt_one.trans_le (one_dipped r.bounded t)) (by tfast) ?_
      (fun z hz => r.poise (r.stride ht hw z hz).1 hx) ?_
      (by trop [strip_rate ht.1 hw])
    · rw [LeadingFrame.ray, zero_mul, add_zero]
      exact (r.blade ht hx).toLoom
    intro z hz
    exact ((r.runs hx).deriv _ (r.stride ht hw z hz).1).scomp z (dc_affine t w z)
  exact cost.mono (by tfast)

wvariable YardLaws Geo.CollarTheory

/-- Deep: use the good jets of the entire strain provided in that regime. -/
lemma daylight (ht : t ∈ r.clock) (hx : x ∈ red) (d : deep r.i t)
    {w} (hw : w ∈ strip_width t) :
    LeadingFrame.Air (LeadingFrame.ray (path r.y x) t w) (big 351) := by
  have op := (LaunchDepth.Track.open_screen t2 r.i).isOpen
  have g := r.stride ht hw
  have n := Geo.norm_rod (show 0 < big 350 by tfast)
  have wide : (Geo.rod (big 350)) • w ∈ {s | ‖s‖ ≤ (small 208)⁻¹} := by
    rw [mem_ofPred_eq, norm_smul, n]
    trop [strip_rate ht.1 hw]
  constructor
  · refine ⟨sketch, MovingDomain.fare_of_cjet (x := t) (v := w) (r.runs hx).reg.fst op
      (fun z hz => (g z hz).1) ?_ (by trop [n]) wide⟩
    exact fun z hz => r.low_frame (g z hz).1 hx ((g z hz).2 d)
  · refine MovingDomain.fare_of_cjet (x := t) (v := w) (r.strain_reg hx) op
      (fun z hz => (g z hz).1) ?_ (by trop [n]) wide
    intro z hz
    obtain ⟨h, k⟩ := g z hz
    exact (((File.dawn r).low _ h (k d)).grad x (r.admitRed h hx)).mono (by tfast)

lemma signal (hx : x ∈ red) : Signal r.i (path r.y x) where
  quiet _ ht := (r.spin (r.admitRed ht hx)).trans (r.quiet hx)
  faster t ht d :=
    (((File.offers r t ht).low d x hx).notice (r.poise ht hx)
      (zero_lt_one.trans_le (one_dipped r.bounded t)) (by tfast) (by tfast)).toPoint
  receipt := {
    toRuns := r.runs hx
    shape := fun _ ht => (r.notice ht hx).toShape
    day := fun t ht _ hw => by
      exact if d : deep r.i t then r.daylight ht hx d hw else r.covered ht hx d hw
  }

end Ride

wvariable HarmonicTransfer.FarApart GridOK Depth₂ File Manifest WindingPlacement.ArcOK in
/-- Comparison of two raw rides uses the quiet-column reader on each. -/
lemma parallaxis : Lateral where
  turn {t x y σ τ} ht hx hy hxy h := by
    have b := (Ride.raw σ).blade ht hx
    have u := (Ride.raw σ).poise ht hx
    have c := (Ride.raw τ).blade ht hy
    have k := (Ride.raw τ).poise ht hy
    have d := zero_lt_one.trans_le (one_dipped nodeV_le t)
    have p : 1 ≤ bladePrice := by tfast
    have q : 0 ≤ turnFee := by tfast
    have s := File.sidereal t ht x hx y hy hxy σ τ h
    exact ⟨(s.weaken d (by tfast)).bill, (b.toLoom.diff u c.toLoom k d p q s.toHeads).trans
      (by tfast)⟩

/-!
## Small horizontal comparisons
-/

wvariable HarmonicTransfer.BufferedCylinder.Day Act
  HarmonicTransfer.Material.Farm LaunchLabels.Address
variable {w : ℝ}

/-- Coarse price in a particular axial window; need not be the
price ultimately used to estimate movement. -/
def Rail (p : AsymptoticVector3 → LeadingFrame.Pose) (w c : ℝ) : Prop :=
  ∀ x ∈ red, JetBound (WindingPlacement.window fineX w) p x c

wvariable YardLaws WindingPlacement.ArcOK in
lemma red_open : IsOpen red :=
  room_open.isOpen.inter (WindingPlacement.ArcOK.lanes_open false).isOpen

wvariable YardLaws WindingPlacement.ArcOK HarmonicTransfer.FarApart GridOK in
lemma window_red (gw : w < boost (-1)) (hx : x ∈ red) (hv : v ∈ WindingPlacement.window fineX w) :
    x + v ∈ red := (remit_window hv (by tfast) gw).add.red hx

abbrev retreat := boost (-0.9759)

wvariable HarmonicTransfer.BufferedCylinder.Hall Encore Cleared Rough

namespace Ride

variable (r : Ride)

abbrev row (r : Ride) (t : 𝓡) := MovingDomain.freeze (Geo.reel r.y) t

wvariable Manifest in
lemma regular (ht : t ∈ r.clock) : RegularOn (r.row t) red :=
  (r.face_reg.freeze t).mono fun _ hx => r.admitRed ht hx

wvariable HarmonicTransfer.FarApart

lemma rail (pw : 0 < w) (gw : w ≤ fineX)
    (h : ∀ x ∈ red, Written r.y (t, x) fineX w) :
    Rail (r.row t) w (big 356 / w) :=
  fun x hx => grid_freeze ((h x hx).look pw gw le_rfl)

wvariable GridOK Depth₂ File

lemma permit (ht : t ∈ r.clock) :
    Rail (r.row t) (r.height t) (big 356 / r.height t) :=
  r.rail (by trop [r.heights t]) (by trop [r.heights t])
    fun _ hx => r.large (r.admitRed ht hx) (.inl (.inl hx.2))

wvariable YardLaws WindingPlacement.ArcOK Manifest

/-- Use coarse jet control but actual column bounds for the price; `retreat` as shrink factor
from the available window buys closeness. -/
lemma neighbor (ht : t ∈ r.clock) (hx : x ∈ red)
    (shift : y - x ∈ WindingPlacement.window priceX (retreat * (r.height t)))
    {a b} (ha : Atlas.fee ≤ a) (hb : boost 0.75 ≤ b) :
    LeadingFrame.Close (dipped r.i t) (LeadingFrame.rise b (dipped r.i t)) a
      (Geo.reel r.y (t, x)) (Geo.reel r.y (t, y)) := by
  let d := dipped r.i t
  have one : 1 ≤ d := one_dipped r.bounded t
  have gw : r.height t < boost (-1) := by trop [r.heights t]
  have bill {p : AsymptoticVector3 → AsymptoticMatrix3} (reg : RegularOn p red) {c}
      (jet : ∀ z ∈ red, JetBound (WindingPlacement.window fineX (r.height t)) p z c)
      (size : ∀ z ∈ red, LeadingFrame.Bill d (tall d) (big 351) (big 351) (p z)) :
      LeadingFrame.Bill d (LeadingFrame.rise b d) a a (p y - p x) := by
    have col (i : Fin 3) {k} (s : ∀ z ∈ red, ‖p z *ᵥ asymptoticUnitVec i‖ ≤ k) :
        ‖(p y - p x) *ᵥ asymptoticUnitVec i‖ ≤ retreat * k := by
      rw [Matrix.sub_mulVec]
      refine window_segment (reg.mulVec (.const (asymptoticUnitVec i))) red_open
        (fun z hz => (jet z hz).mulVec (.const (asymptoticUnitVec i))) ?_ (by tfast) (by tfast)
        (WindingPlacement.window_mono (by tfast) le_rfl shift)
      intro u hu z hz
      have h := window_red gw hx (WindingPlacement.window_unit hu hz.le)
      exact ⟨h, s _ h⟩
    exact ⟨fun i hi => (col i (fun z hz => (size z hz).hor i hi)).trans (by trop [one, ha]),
      (col 2 (fun z hz => (size z hz).ver)).trans (by trop [one, ha, hb])⟩
  have u := r.permit ht
  have g := r.regular ht
  exact ⟨bill g.fst (fun z hz => (u z hz).fst) (fun _ hz => (r.notice ht hz).toBill),
    bill g.snd (fun z hz => (u z hz).snd) (fun _ hz => (r.notice ht hz).rate)⟩

wvariable Calendar HarmonicTransfer.BufferedCylinder.Dates Geo.CollarTheory in
lemma flag : Flag r.i r.y where
  lane _ := r.signal
  horizontal {t _ _} ht hx _ shift :=
    r.neighbor ht hx (WindingPlacement.window_mono le_rfl
      (by change (vega ^ (3.3 : ℝ))⁻¹ ≤ _; trop [vega_lo, r.heights t]) shift)
      (by tfast) (by tfast)

end Ride

wvariable HarmonicTransfer.FarApart GridOK Depth₂ File YardLaws WindingPlacement.ArcOK Manifest

lemma strong_short : Strong shortPose where
  reg := (Ride.park 0).face_reg.mono fun _ h => (Ride.park 0).admitRed h.1 h.2
  bill t ht x hx := by
    have a := (Ride.park 0).permit ht x hx
    rw [Ride.park_height] at a
    exact (a.mono_set (WindingPlacement.window_mono (by tfast) (by tfast))).mono (by tfast)
  like _ ht _ hx _ _ shift :=
    (Ride.park 0).neighbor ht hx
      (by rw [Ride.park_height]; exact WindingPlacement.window_mono le_rfl (by tfast) shift) le_rfl le_rfl
  vertical {t x} ht e hx := by
    have d := one_dipped le_rfl t
    have c : ‖Geo.bar (dipped t2.m t) (MovingDomain.frame shortPose (t, x))‖ ≤ big 500 :=
      ((File.offers (Ride.park 0) t ht).prior e x hx).1
    rw [norm_bar (zero_lt_one.trans_le d), norm_column_V] at c
    trop [d, c]

wvariable LightUp Itinerary Geo.CollarTheory

/-- Through the solar width at t, track the frame (relative change of
norm < 1). Indeed along complete open lines at that width the frame
ratio has norm ≤ 1 by the pair estimate; use Gauss again on this
ratio. -/
lemma track (σ) (ht : t ∈ (LaunchDepth.Track.screen t2) nodeV) (hx : x ∈ red)
    (a : ‖hor (y - x)‖ < toll) (b : ‖(y - x) 2‖ < (Era.cap t)⁻¹) :
    LeadingFrame.Tracks (Geo.reel (rawPose σ) (t, x)) (Geo.reel (rawPose σ) (t, y)) := by
  let r := Ride.raw σ
  let F := MovingDomain.freeze r.y t
  let M := MovingDomain.frame r.y (t, x)
  have det : IsUnit M.det := by rw [r.vol (r.admitRed ht hx)]; exact isUnit_one
  let w := (Era.cap t)⁻¹
  let c := toll
  have g : 0 < w ∧ w < boost (-1) := by constructor <;> trop [vega_lo, sun_cap t]
  have h := r.rail g.1 (by trop [g]) fun _ hx => (sunny_raw σ).ink _ (r.admitRed ht hx)
  -- Expand the shift to a disc still at solar width.
  obtain ⟨s, lo, hi⟩ := exists_between
    (show max (‖hor (y - x)‖ / c) (‖(y - x) 2‖ / w) < 1 by trop [g, a, b])
  have v : y - x ∈ WindingPlacement.window (s * c) (s * w) := by constructor <;> trop [lo, g]
  have m := WindingPlacement.window_mono (show c ≤ fineX by tfast) (le_refl w)
  change ‖MovingDomain.frame r.y (t, y) * M⁻¹ - 1‖ < 1
  rw [← Matrix.mul_nonsing_inv M det]
  refine (window_segment ((r.regular ht).fst.matMul (.const M⁻¹)) red_open
    (fun _ hy => ((h _ hy).mono_set m).fst.matMul (.const M⁻¹)) (d := 1)
    ?_ (by trop [lo, g]) hi v).trans_lt (by simpa)
  -- On any such disc the ratio has norm ≤ 1.
  intro u hu z hz
  have hv := WindingPlacement.window_unit hu hz.le
  have p := window_red g.2 hx (m hv)
  refine ⟨p, ?_⟩
  have span : z • u ∈ sunnyShift t :=
    ⟨(norm_asymptoticVector3 _).trans_le (max_le hv.1 (hv.2.trans (by trop [g]))),
      by rw [Pi.smul_apply, norm_smul]; trop [hu.2, hz, g]⟩
  have diff {x} (hx : x ∈ red) : DifferentiableAt 𝓡 F x :=
    (r.move.regAt (r.admitRed ht hx)).freeze.diff
  -- See this by taking the limit on pairs.
  change ‖jacobianWithin univ F (x + z • u) * M⁻¹‖ ≤ 1
  rw [← jacobianWithin_comp_add_right]
  refine secant_jacobian ((diff p).comp (f := (· + _)) x (by fun_prop)) (diff hx) det ?_
  filter_upwards [red_open.mem_nhds hx] with y hy
  have k : ‖(F (y + _) - F (x + _)) - (F y - F x)‖ ≤ ‖F y - F x‖ :=
    (sunny_raw σ).joint (r.admitRed ht hy) (r.admitRed ht hx) span
  trop [k]

wvariable DipOrder in
/-- Tracking at the solar width; and if sufficiently shallow at some other time, column comparison there for
that same spatial pair. -/
lemma wide (σ) : Wide (rawPose σ) := by
  intro t ht x hx y h k
  refine ⟨track σ ht hx (h.trans_lt (by tfast)) k, fun u hu d => ?_⟩
  let r := Ride.raw σ
  have z : (Era.cap t)⁻¹ ≤ retreat * r.height u := by
    have low : depth nodeV u ≤ big 806 := by
      rcases dock nodeV_le u with e | ⟨e, _⟩
      · change dipped nodeV u ≤ boost 0.41 ^ 100 at d
        exact e.symm.trans_le (d.trans (by tfast))
      · rw [e]; tfast
    change depth r.i u ≤ _ at low
    unfold Ride.height
    trop [low, one_depth r.bounded u, vega_lo, sun_cap t]
  exact r.neighbor hu hx ⟨h.trans (by tfast), k.le.trans z⟩ (by tfast) (by tfast)

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
